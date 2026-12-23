#!/usr/bin/env python3
"""
Predict.fun 大额成交 Telegram 监控机器人。

Railway 部署：
  startCommand = "python -u predict_whale_bot.py"

轮询 /v1/orders/matches，成交额超过阈值就推到主告警频道 + 各私聊订阅者。一张单拆成很多笔成交、
没有哪一笔单独过阈值，合起来过了的，等整张单成交完也推一条。
"""

from __future__ import annotations

import asyncio
import bisect
import contextlib
import contextvars
import dataclasses
import functools
import gzip
import hashlib
import html
import json
import logging
import os
import re
import signal
import sys
import threading
import time
import traceback
from collections import OrderedDict, deque
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from decimal import Decimal, InvalidOperation, ROUND_DOWN
from email.utils import parsedate_to_datetime
from itertools import chain
from typing import Any, Awaitable, Callable, Deque, Dict, Iterable, List, Optional, Tuple
from urllib.parse import quote, urlsplit
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

import httpx
from dotenv import load_dotenv

try:
    import leaderboard  # 网页盈亏看板
    _LEADERBOARD_IMPORT_ERROR = ""
except Exception as _exc:  # 看板是附加功能：模块出了问题只关掉看板，告警照常
    leaderboard = None  # type: ignore[assignment]
    _LEADERBOARD_IMPORT_ERROR = f"{type(_exc).__name__}: {_exc}"


LOG = logging.getLogger("predict_whale_bot")

# /v1/orders/matches 的 first 参数上限（接口文档：1–150）。翻页补单时一页就拉这么多。
MATCHES_PAGE_MAX = 150
# 停机 / 断流之后往回补单，最多翻多少页。MATCHES_MAX_PAGES 页以内照旧一直翻到见过的成交为止；再往后，
# 只有手里最旧的一笔还在告警时效（MAX_ALERT_AGE_SEC）以内才接着翻，最多到这里。以前翻满 5 页（630 条）
# 就停，而实测平均每秒 12 笔成交：停机超过 50 秒左右，中间的大单就再也没人看了。
# 40 页约 5900 条：24 小时真实成交里最忙的一分钟是 3043 笔，够补满两分钟。
CATCH_UP_MAX_PAGES = 40
# 补单翻到一半，某一页失败时原地再试几次（第一页不重试：下一拍的轮询就是重试）。
CATCH_UP_PAGE_RETRIES = 2
# 同时只让一轮往回翻：别的轮次最多等它这么久（秒，翻满 40 页约 8 秒），等不到就自己翻。
CATCH_UP_WAIT_SEC = 10.0


def env_bool(name: str, default: bool = False) -> bool:
    raw = os.getenv(name)
    if raw is None:
        return default
    return raw.strip().lower() in {"1", "true", "yes", "y", "on"}


def env_decimal(name: str, default: str) -> Decimal:
    raw = os.getenv(name, default).strip()
    try:
        return Decimal(raw)
    except InvalidOperation as exc:
        raise RuntimeError(f"环境变量 {name} 不是合法数字: {raw}") from exc


def env_int(name: str, default: int) -> int:
    """读整数型环境变量。写错时报错里带上变量名：以前直接 int(...) 抛的 ValueError 只有一句
    invalid literal，配合 Railway 的自动重启会无限崩溃重启，还看不出是哪个变量。"""
    raw = (os.getenv(name) or "").strip()
    if not raw:
        return default
    try:
        return int(raw)
    except ValueError as exc:
        raise RuntimeError(f"环境变量 {name} 不是合法整数: {raw[:40]!r}") from exc


def env_float(name: str, default: float) -> float:
    """读小数型环境变量；写错时报错带变量名（同 env_int）。"""
    raw = (os.getenv(name) or "").strip()
    if not raw:
        return default
    try:
        value = float(raw)
    except ValueError as exc:
        raise RuntimeError(f"环境变量 {name} 不是合法数字: {raw[:40]!r}") from exc
    if value != value or value in (float("inf"), float("-inf")):  # NaN / inf
        raise RuntimeError(f"环境变量 {name} 不是合法数字: {raw[:40]!r}")
    return value


def parse_user_id_list(raw: str) -> "Tuple[frozenset[int], Tuple[str, ...]]":
    """解析管理员的 Telegram 数字 ID，返回 (认出来的 ID, 认不出来的项)。

    逗号、分号、空格、换行、中文标点隔开都行，两边的引号 / 括号去掉。认不出来的（@用户名、群的负数 ID…）
    单独交出去，由 main() 大声报错：以前只是跳过，写成 "111;222" 就一个都认不出来，名单成了空的，
    而空名单又等于所有人都是管理员。
    """
    ids: "set[int]" = set()
    bad: List[str] = []
    for token in re.split(r"[\s,;，；、|]+", raw or ""):
        token = token.strip("\"'“”‘’「」[](){}<>")
        if token.isdecimal() and int(token) > 0:
            ids.add(int(token))
        elif token:
            bad.append(token)
    return frozenset(ids), tuple(bad)


def admin_ids_of(cfg: "Config") -> "frozenset[int]":
    """bot 命令的管理员（能改主频道的阈值 / 暂停 / 屏蔽、摘要间隔、地址别名的人）。

    就是 ALLOWED_USER_IDS；一个能用的 ID 都没有时，告警发到私聊（TG_CHAT_ID 是正数，就是那个人的
    user_id）的，这个人是唯一的管理员；发到群 / 频道的，谁都不是。绝不会因为没写、写错就人人都是。
    """
    if cfg.allowed_user_ids:
        return cfg.allowed_user_ids
    return frozenset({int(cfg.tg_chat_id)}) if cfg.tg_chat_id.isdecimal() else frozenset()


def is_http_url(url: str) -> bool:
    try:
        parts = urlsplit(url)
        return parts.scheme in {"http", "https"} and bool(parts.hostname)
    except ValueError:
        return False


def parse_heartbeat_url(raw: str) -> str:
    """校验 HEARTBEAT_URL。写错了只告警、当作没填；值不打出来（谁拿到它都能冒充 bot 报平安）。"""
    url = (raw or "").strip()
    if url and not is_http_url(url):
        LOG.warning("HEARTBEAT_URL 不是合法的 http(s) 地址，外部心跳没有开启")
        return ""
    return url


def parse_rpc_url(raw: str) -> str:
    """校验 BSC_RPC_URL。写错了只告警、当作没填：一个可选功能配错，不该让整个 bot 起不来。"""
    url = (raw or "").strip()
    if not url:
        return ""
    if not is_http_url(url):
        # 不把值打出来：里面可能带着节点服务商的 key
        LOG.warning("BSC_RPC_URL 不是合法的 http(s) 地址，链上直连没有开启")
        return ""
    if urlsplit(url).scheme == "http":
        LOG.warning("BSC_RPC_URL 用的是 http（明文）：节点地址里带 key 的话会被路上的人看到，建议换 https")
    return url


def parse_board_port(raw: str) -> int:
    """看板网页的端口。没填或写错就用 8080（写错只告警：看板是附加功能，不该拦住 bot 启动）。"""
    raw = (raw or "").strip()
    if not raw:
        return 8080
    try:
        port = int(raw)
    except ValueError:
        port = 0
    if not 1 <= port <= 65535:
        LOG.warning("看板端口 %r 不是合法端口号，改用 8080", raw[:20])
        return 8080
    return port


def board_public_url_from_env() -> str:
    """/board 消息里给的看板地址：BOARD_PUBLIC_URL 优先，没填就用 Railway 生成的公网域名。"""
    url = (os.getenv("BOARD_PUBLIC_URL") or "").strip()
    if not url:
        domain = (os.getenv("RAILWAY_PUBLIC_DOMAIN") or "").strip()
        url = f"https://{domain}" if domain else ""
    if url and "://" not in url:
        url = "https://" + url
    if url:
        try:
            parts = urlsplit(url)
            ok = parts.scheme in {"http", "https"} and bool(parts.hostname)
        except ValueError:
            ok = False
        if not ok:
            LOG.warning("BOARD_PUBLIC_URL 不是合法的网址，/board 里先不给链接")
            return ""
    return url.rstrip("/")


def board_secret_of(cfg: "Config") -> bytes:
    """网页看板登录链接和会话的签名密钥：BOARD_KEY 优先（改它能让所有已登录的网页失效），
    没设就从 bot token 派生（重启、重新部署后登录照样有效）。"""
    return leaderboard.board_secret(cfg.board_key or cfg.tg_bot_token)


# SUMMARY_INTERVAL_SEC 的合法范围，和 /set_summary 的护栏（_parse_duration）一致：0 = 关，否则 1 分钟 ~ 24 小时。
SUMMARY_INTERVAL_MIN_SEC = 60
SUMMARY_INTERVAL_MAX_SEC = 86400


def _summary_interval_from_env() -> int:
    """读 SUMMARY_INTERVAL_SEC 并做范围检查。不是整数直接报错（带变量名）；超出范围只告警、
    夹到边界——老部署里写过 30 之类的值，不该因为升级就起不来。负数当成 0（关闭）。"""
    secs = env_int("SUMMARY_INTERVAL_SEC", 3600)
    if secs <= 0:
        if secs < 0:
            LOG.warning("SUMMARY_INTERVAL_SEC=%d 是负数，按 0（关闭自动摘要）处理", secs)
        return 0
    clamped = min(max(secs, SUMMARY_INTERVAL_MIN_SEC), SUMMARY_INTERVAL_MAX_SEC)
    if clamped != secs:
        LOG.warning(
            "SUMMARY_INTERVAL_SEC=%d 超出范围（0 或 %d~%d 秒），改用 %d",
            secs, SUMMARY_INTERVAL_MIN_SEC, SUMMARY_INTERVAL_MAX_SEC, clamped,
        )
    return clamped


@dataclass(frozen=True)
class Config:
    predict_api_base: str
    predict_api_key: str

    tg_bot_token: str
    tg_chat_id: str

    threshold_usdt: Decimal
    usdt_wei_decimals: int
    shares_wei_decimals: int

    poll_interval_sec: float
    username_wait_sec: float
    matches_page_size: int
    matches_max_pages: int
    alert_on_startup: bool
    max_seen_ids: int
    seen_state_path: str
    runtime_state_path: str

    request_timeout_sec: float

    market_url_template: str
    tx_url_template: str

    # ALLOWED_USER_IDS 里认出来的 user_id。bot 命令的管理员看 admin_ids_of，网页看板只认这里的人。
    allowed_user_ids: frozenset

    # 默认语言：zh / en。运行期可用 /lang 切换。
    default_lang: str
    user_url_template: str

    # 每小时摘要：默认 3600s（1 小时），运行期可用 /set_summary 改并持久化。
    # 设成 0 = 关掉自动摘要（仍可 /summary 手动查）
    summary_interval_sec: int

    # 告警里时间字段渲染用的时区（IANA 名，比如 Asia/Shanghai / UTC）。
    # 没设或解析失败默认 UTC。Telegram 自带消息时间戳，这里只显示 HH:MM:SS。
    display_tz: str

    # 实时性保护：成交 executedAt 距 now 超过这个秒数就不推（视为"过时"，比如 bot
    # 重启回放、API 滞后、用户切阈值导致的补发）。0 = 关闭过滤（推所有 fresh）。
    max_alert_age_sec: int

    # 链上直连（可选）：BNB Chain 节点的 HTTP JSON-RPC 地址。空 = 不开，只走 Predict 接口。
    # 付费节点的地址里往往带着 key，所以这个值本身绝不进日志 / 消息，要显示只显示主机名。
    bsc_rpc_url: str = ""
    chain_poll_interval_sec: float = 0.1

    # 网页盈亏看板（见 leaderboard.py）。从环境变量读时默认开，BOARD_ENABLED=false 关掉；
    # 这里的 False 只是代码里直接构造 Config（测试）时的默认值。
    board_enabled: bool = False
    # 看板网页监听的端口。Railway 给服务生成公网域名时会注入 PORT，默认跟着它走。
    board_port: int = 8080
    # 网页只对管理员开放，两种登录办法：BOARD_PASSWORD 设了就能直接打开网页输密码；ALLOWED_USER_IDS
    # 里的人私聊 bot 发 /board 拿登录链接。登录一次长期有效（见 leaderboard.py 的"管理员登录"）。
    # BOARD_KEY 是签名密钥（可选，不设就从 bot token 派生）；改掉它，所有已登录的网页立刻失效。
    board_key: str = ""
    board_password: str = ""
    # 看板的公网地址，/board 消息里给链接用。不填就用 Railway 的 RAILWAY_PUBLIC_DOMAIN。
    board_public_url: str = ""
    # 钱包显示名缓存的存盘位置（重启后告警卡片和看板马上有名字，不用再一个个查）。
    # 默认跟 SEEN_STATE_PATH 放同一个目录；空 = 不存盘。
    username_state_path: str = ""
    # ALLOWED_USER_IDS 里认不出来的项（写错了），启动时报错用。
    bad_user_ids: Tuple[str, ...] = ()
    # 告警停了多久（秒）私聊通知管理员，恢复后再通知一次；0 = 不通知。见 HealthWatch。
    health_alert_sec: float = 600.0
    # 外部监控给的心跳地址（可选）：告警正常时每分钟访问一次。地址本身绝不进日志 / 消息。
    heartbeat_url: str = ""
    # 一张单拆成很多笔成交时，最后一笔之后安静这么久（秒）才按整单合计推送；0 = 不看整单。
    split_order_wait_sec: float = 1.5

    @property
    def threshold_usdt_wei(self) -> int:
        scale = Decimal(10) ** self.usdt_wei_decimals
        return int((self.threshold_usdt * scale).to_integral_value(rounding=ROUND_DOWN))

    @classmethod
    def from_env(cls) -> "Config":
        load_dotenv()

        token = os.getenv("TG_BOT_TOKEN", "").strip()
        chat_id = os.getenv("TG_CHAT_ID", "").strip()

        if not token:
            raise RuntimeError("缺少 TG_BOT_TOKEN。请在 Railway Variables 里填写。")
        if not chat_id:
            raise RuntimeError("缺少 TG_CHAT_ID。请在 Railway Variables 里填写。")

        admins, bad_admins = parse_user_id_list(os.getenv("ALLOWED_USER_IDS", ""))
        return cls(
            predict_api_base=os.getenv("PREDICT_API_BASE", "https://api.predict.fun").rstrip("/"),
            predict_api_key=os.getenv("PREDICT_API_KEY", "").strip(),

            tg_bot_token=token,
            tg_chat_id=chat_id,

            threshold_usdt=env_decimal("THRESHOLD_USDT", "1000"),
            usdt_wei_decimals=env_int("USDT_WEI_DECIMALS", 18),
            # Predict 的 amountFilled / fee.amount / taker.amount 等"份额量"字段
            # 实测是 18 位小数（份额 × 1e18），跟 USDT 一样。
            shares_wei_decimals=env_int("SHARES_WEI_DECIMALS", 18),

            # 每隔多久发一次轮询请求（固定节拍，不等上一个请求回来）。一笔成交在接口里
            # 出现之后，平均要再等"半个间隔"才被拉到：0.1s → 平均 50ms。
            # 0.1s = 600 次/分钟。这把 key 实际能用多少看应答里的 RateLimit-Limit
            # （实测 2000/分钟）：轮询最多只用其中六成，间隔设得比额度允许的还小时
            # 自动放慢（见 Predict.poll_interval_floor），不会自己把自己打到 429。
            # 再往下压收益很小（0.05s 也只比 0.1s 平均快 25ms），大头是 Predict 自己的
            # 出数延迟：成交后 1 秒多才出现在接口里，轮询多快都绕不过去。
            poll_interval_sec=max(0.02, env_float("POLL_INTERVAL_SEC", 0.1)),
            # 新钱包第一次出现时，告警最多为"查它的显示名"等这么久（秒）；到点还没查到
            # 就先按短地址发，名字留在后台查完，这个钱包下一单就有了。只有查名字的那几笔
            # 会等，同一批里名字已在缓存的照常立刻发。0 = 完全不等。
            username_wait_sec=max(0.0, env_float("USERNAME_WAIT_SEC", 0.5)),
            # 每轮先拉 30 条：正常一轮只有个位数新成交（实测单轮最多二十几条），再大
            # 就是在重复传已 seen 的旧数据。这一页全是新成交（突发 / 刚停过机）时才往后翻，
            # 翻页直接用接口上限 150 条一页。matches_max_pages 页以内一直翻到见过的成交为止；
            # 再往后只补还在告警时效以内的，最多 CATCH_UP_MAX_PAGES 页。入库晚、排到第一页后面的
            # 成交由每秒一次的深拉补（见 REST_SWEEP_EVERY_SEC），不用为它把每一拍都拉大。
            matches_page_size=min(MATCHES_PAGE_MAX, max(1, env_int("MATCHES_PAGE_SIZE", 30))),
            matches_max_pages=max(1, env_int("MATCHES_MAX_PAGES", 5)),
            # 只影响"首次部署 / seen 文件丢失"这一种启动：默认 false = 只 seed 不补推
            # 历史，bot 一打开只推"打开之后"的真实新单，不会一上来就刷一屏旧单。
            # 有 seen 文件的重启续跑不看这个开关，停机期间的新单照常补推。
            alert_on_startup=env_bool("ALERT_ON_STARTUP", False),
            max_seen_ids=env_int("MAX_SEEN_IDS", 10000),
            # 默认指向 /data，配合 Railway Volume 才能真正跨重启持久化。
            # /data 没挂载时仍能跑，只是状态文件读写会失败（只 log 警告，不 crash）。
            seen_state_path=os.getenv("SEEN_STATE_PATH", "/data/predict_seen.json").strip(),
            # 用户用 /menu 调过的阈值、Telegram update offset 等运行期状态。
            runtime_state_path=os.getenv("RUNTIME_STATE_PATH", "/data/runtime_state.json").strip(),

            request_timeout_sec=env_float("REQUEST_TIMEOUT_SEC", 12.0),

            # 默认指向 predict.fun 前端 + BNB Chain 浏览器；末尾带推荐 ref 参数。
            # 自定义请保留 {slug} / {address} 占位符；ref 参数可改也可去掉。
            market_url_template=os.getenv(
                "MARKET_URL_TEMPLATE", "https://predict.fun/zh-cn/market/{slug}?ref=B00EA"
            ).strip(),
            tx_url_template=os.getenv(
                "TX_URL_TEMPLATE", "https://bscscan.com/tx/{hash}"
            ).strip(),

            allowed_user_ids=admins,

            default_lang=(os.getenv("LANG_BOT") or os.getenv("LANG", "zh")).strip().lower() or "zh",
            # 用户链接：默认指向 predict.fun 自家的 portfolio 页（带 ref）。
            # 想换 BscScan 钱包页就覆盖成 https://bscscan.com/address/{address}
            user_url_template=os.getenv(
                "USER_URL_TEMPLATE",
                "https://predict.fun/zh-cn/portfolio/{address}?ref=B00EA",
            ).strip(),

            summary_interval_sec=_summary_interval_from_env(),

            # 默认走上海时区（用户在国内）。海外用户可设 DISPLAY_TZ=America/New_York
            # 等任意 IANA 名；解析失败 get_display_tz 会 fallback 到 UTC + 写 warning。
            display_tz=(os.getenv("DISPLAY_TZ") or "Asia/Shanghai").strip() or "Asia/Shanghai",

            # 默认 120s = 2 分钟。正常延迟中位 ~2s，p95 < 30s，120s 给足宽容；
            # 但 7+ 分钟的事件几乎肯定是回放/补发，过滤掉。设 0 关闭。
            max_alert_age_sec=env_int("MAX_ALERT_AGE_SEC", 120),

            # 链上直连：Predict 的成交在 BNB Chain 上结算，接口要在出块后一秒多才出数；
            # 填一个节点地址，bot 就直接读官方交易所合约的成交日志，告警能早一秒左右。
            # 不填 = 不开，告警只走 Predict 接口。细节见 ChainFeed。
            bsc_rpc_url=parse_rpc_url(os.getenv("BSC_RPC_URL", "")),
            # 多久问一次节点（秒）。BNB Chain 约 0.45s 出一个块，0.1s → 平均多等 50ms。
            chain_poll_interval_sec=max(0.05, env_float("CHAIN_POLL_INTERVAL_SEC", 0.1)),

            board_enabled=env_bool("BOARD_ENABLED", True),
            board_port=parse_board_port(os.getenv("BOARD_PORT") or os.getenv("PORT") or ""),
            board_key=os.getenv("BOARD_KEY", "").strip(),
            board_password=os.getenv("BOARD_PASSWORD", "").strip(),
            board_public_url=board_public_url_from_env(),
            username_state_path=username_state_path_from_env(),
            bad_user_ids=bad_admins,
            health_alert_sec=max(0.0, env_float("HEALTH_ALERT_MINUTES", 10.0)) * 60,
            heartbeat_url=parse_heartbeat_url(os.getenv("HEARTBEAT_URL", "")),
            # 接口把一张单的各笔成交分几次给出来，太早推金额不全。实测 270 张不止一笔的单，
            # 相邻两笔到达最多隔 0.94 秒。再长没有用：最多等 SPLIT_MAX_WAIT_SEC。
            split_order_wait_sec=min(SPLIT_MAX_WAIT_SEC, max(0.0, env_float("SPLIT_ORDER_WAIT_SEC", 1.5))),
        )


# 单笔成交没有"下限"：over < 门槛 对任何门槛都成立。
NOT_SPLIT = Decimal("-Infinity")


@dataclass(frozen=True)
class SplitInfo:
    """一张单拆成很多笔成交、按整单推送时，随事件带着的附加信息（见 _MatchMonitor._note_fill）。"""
    fills: int         # 拆成了几笔
    largest: Decimal   # 最大的一笔
    # 门槛不高于它的接收方不推：这张单里已经有单笔成交、或者上一次按整单推的那条，单独过了他们的门槛
    over: Decimal

    @staticmethod
    def of(event: Dict[str, Any]) -> "Optional[SplitInfo]":
        info = event.get("splitOrder")
        return info if isinstance(info, SplitInfo) else None


@dataclass
class RecentValues:
    """近 1 小时里相关的成交额，升序。count(门槛) = 这个门槛的接收方收到过其中几条。

    按整单推的那条只有 over < 门槛 <= 整单合计 的接收方收到过（over 恒 <= 合计）：
    合计放进 values、over 放进 overs，两边"≥ 门槛"的个数一减，正好就是它们。"""
    values: List[Decimal] = field(default_factory=list)
    overs: List[Decimal] = field(default_factory=list)

    def add(self, entry: Dict[str, Any]) -> None:
        self.values.append(entry["value"])
        if entry["over"] is not NOT_SPLIT:
            self.overs.append(entry["over"])

    def count(self, threshold: Optional[Decimal]) -> int:
        if threshold is None:
            return len(self.values) - len(self.overs)
        return (
            len(self.values) - bisect.bisect_left(self.values, threshold)
            - len(self.overs) + bisect.bisect_left(self.overs, threshold)
        )


@dataclass
class RuntimeState:
    """
    运行期可变状态。Telegram 菜单可以改这里的阈值，监控任务每轮读取最新值。
    通过 persist() 写入 RUNTIME_STATE_PATH，重启续跑会自动加载。
    """
    threshold_usdt: Decimal
    usdt_wei_decimals: int
    telegram_offset: int = 0
    lang: str = "zh"
    # 主告警频道是否暂停。True 时全局停推（fanout 仍按订阅 paused 字段为各 DM 独立判断）。
    # 持久化在 runtime_state.json，重启续跑自动恢复。
    paused: bool = False
    # 主告警频道的"交易者展示模式": "name" = Predict 显示名优先（查不到才退回短地址），
    # "addr" = 直接显示短地址 0xabc…123。DM 各自在 subscribers[cid]["name_display"]。
    name_display: str = "name"
    # 摘要轮播间隔（秒），可以 /set_summary 动态改并写盘
    summary_interval_sec: int = 3600
    # "汇总基线" — 用户最近一次激活/重置自动摘要的时间。auto summary_runner 会
    # 把它当下界，确保"打开"汇总后只统计之后的大单，不回放历史。
    # 用 ISO 字符串存（持久化方便），运行时按需 parse。
    summary_baseline_iso: str = ""
    # 主告警 chat（持久化里不存；from_config 时从 cfg 注入），用来区分"主频道 vs DM"
    main_chat_id: str = ""
    # 私聊订阅者：chat_id → {"threshold_usdt": str, "lang": "zh"|"en", "created_at", "last_seen"}
    # 每个私聊用户保存自己的阈值/语言，告警时按各自门槛分发。持久化在 runtime_state.json。
    # 另有可选的 "unreachable": True —— Telegram 明确回了 403（用户拉黑 bot / 注销 /
    # bot 被踢出群）时打上，fanout 跳过；对方再发任何命令 / 点任何按钮时自动清掉。
    subscribers: Dict[str, Dict[str, Any]] = field(default_factory=dict)
    # 地址 → 用户起的别名。匹配 signer 后在告警里显示成 "<别名> · 0xabc…123"。
    # 持久化在 runtime_state.json。Key 全部小写。
    address_labels: Dict[str, str] = field(default_factory=dict)
    # 滚动窗口：最近进入分发的成交（≥ 所有 chat 里最低的那个门槛），给摘要和卡片上的
    # "近 1H 次数"用。读的时候再按各 chat 自己的门槛过滤，所以分两档存：
    #   recent_matches — 入库时 ≥ 主频道阈值的大单（主频道摘要的数据源，保 1 天）
    #   recent_minor   — 低于主频道阈值、只有门槛更低的私聊订阅者关心的小单
    # 分开存是为了某个订阅者把门槛调到 $10 之后，海量小单不会把真正的大单挤出窗口。
    # 重启清零（短窗口数据，不需持久化）。
    recent_matches: "Deque[Dict[str, Any]]" = field(default_factory=deque)
    recent_minor: "Deque[Dict[str, Any]]" = field(default_factory=deque)
    # 监控心跳：monitor_matches 每轮把最新一轮统计放这里，方便日后再加诊断命令
    # 直接读取。重启清零，不持久化。
    last_iter_stats: Dict[str, Any] = field(default_factory=dict)
    # 主告警频道屏蔽的市场：token → 展示标题。token 由 market_block_token() 算出。
    # 命中后该市场的大单不再推到主频道。DM 各自存在 subscribers[cid]["blocked_markets"]。
    # 持久化在 runtime_state.json。
    blocked_markets: Dict[str, str] = field(default_factory=dict)
    # token → 市场标题 的内存缓存（格式化卡片时写入），给"屏蔽"回调取标题用。
    # 重启清零、不持久化；屏蔽列表本身在 blocked_markets 里已存了标题快照。
    market_meta: "OrderedDict[str, str]" = field(default_factory=OrderedDict)
    _path: str = ""  # 仅内部用，不参与持久化
    # persist() 的防抖落盘簿记（见 persist / flush_now）。init=False：dataclass_replace_lang
    # 造的 view 副本拿到的是全新的默认值，不会和原 state 共用计数器 / 后台任务。
    _dirty_seq: int = field(default=0, init=False, repr=False, compare=False)
    _written_seq: int = field(default=0, init=False, repr=False, compare=False)
    _last_save_at: float = field(default=0.0, init=False, repr=False, compare=False)
    _save_task: "Optional[asyncio.Task[None]]" = field(default=None, init=False, repr=False, compare=False)

    _RECENT_MATCHES_CAP = 5000  # ~ 容纳极端情况下的 1 天大单（实际远超够用）
    _RECENT_MINOR_CAP = 5000    # 低于主频道阈值的小单，只服务门槛更低的订阅者

    def add_match_for_summary(
        self,
        *,
        market_title: str,
        market_slug: str,
        market_id: str,
        value: Decimal,
        signer: str,
        timestamp: datetime,
        over: Decimal = NOT_SPLIT,
    ) -> None:
        """每笔进入分发的成交都记进滚动窗口；摘要 / 卡片计数读它，读时再按门槛过滤：
        over < 门槛 <= value 的接收方才收到过这一条（over 见 SplitInfo，单笔成交没有下限）。"""
        slug = market_slug or ""
        mid = market_id or ""
        entry = {
            "title": sys.intern(market_title or "?"),   # 同一个盘口一天能出现几百次，名字共用一份
            "slug": slug,
            "mid": mid,
            "value": value,
            "over": over,
            "signer": (signer or "").lower(),
            "ts": timestamp,
            # 预先算好的比对键：之后扫窗口时不用每条再 lower() / 再算屏蔽 token
            "slug_l": slug.lower(),
            "tok": market_block_token(mid, slug),
        }
        if value >= self.threshold_usdt:
            window, cap = self.recent_matches, self._RECENT_MATCHES_CAP
        else:
            window, cap = self.recent_minor, self._RECENT_MINOR_CAP
        window.append(entry)
        while len(window) > cap:
            window.popleft()
        self.prune_recent()

    def prune_recent(self) -> None:
        """丢掉 1 天前的记录。两个窗口都是按时间追加的，从左边弹到不过期为止即可。"""
        cutoff = datetime.now(timezone.utc) - timedelta(days=1)
        for window in (self.recent_matches, self.recent_minor):
            while window and window[0]["ts"] < cutoff:
                window.popleft()

    def get_summary_baseline(self) -> Optional[datetime]:
        """解析 summary_baseline_iso（None / 解析失败都返回 None）。"""
        return parse_iso_ts(self.summary_baseline_iso)

    def reset_summary_baseline(self) -> None:
        """把汇总基线推到"现在"。下次自动汇总只统计这之后的大单。"""
        self.summary_baseline_iso = datetime.now(timezone.utc).isoformat()

    def summarize_window(
        self,
        window_seconds: int,
        *,
        respect_baseline: bool = False,
        min_value: Optional[Decimal] = None,
        blocked: Optional[Dict[str, str]] = None,
    ) -> Optional[Dict[str, Any]]:
        """聚合最近 window 秒内的成交。无数据返回 None。

        respect_baseline=True 时（自动 summary_runner 用），下界 = max(now-window,
        summary_baseline_ts)。这样用户"打开"汇总后第一次推送只算激活后产生的大单，
        不会带历史回放。手动 /summary 按钮不传，给用户看真正的过去 N 秒。

        min_value / blocked：只统计 ≥ 该门槛、且不在屏蔽表里的成交。滚动窗口里存的是
        "过了所有 chat 里最低门槛"的成交，不按接收方过滤的话，只要有一个订阅者把
        门槛调低，主频道的摘要就会混进一堆它根本没推过的小单。
        """
        if window_seconds <= 0:
            return None
        cutoff = datetime.now(timezone.utc) - timedelta(seconds=window_seconds)
        if respect_baseline:
            baseline = self.get_summary_baseline()
            if baseline and baseline > cutoff:
                cutoff = baseline
        floor = min_value if min_value is not None else Decimal("0")
        within = [
            m for m in chain(self.recent_matches, self.recent_minor)
            if m["ts"] >= cutoff
            and m["over"] < floor <= m["value"]
            and not (blocked and m["tok"] in blocked)
        ]
        if not within:
            return None

        total_value = sum((m["value"] for m in within), Decimal("0"))
        max_match = max(within, key=lambda m: m["value"])

        # 按盘口聚合。slug 是整场比赛的（胜负、让分、大小球共用），不能当盘口的身份：
        # 以前这么合并，再配上第一笔的名字，会把全场的成交额写到某一个盘口头上
        bucket: Dict[str, Dict[str, Any]] = {}
        for m in within:
            key = m["mid"] or m["slug"] or m["title"]
            if key not in bucket:
                bucket[key] = {
                    "title": m["title"],
                    "slug": m["slug"],
                    "mid": m["mid"],
                    "value": Decimal("0"),
                    "count": 0,
                }
            bucket[key]["value"] += m["value"]
            bucket[key]["count"] += 1

        top = sorted(bucket.values(), key=lambda x: x["value"], reverse=True)[:3]
        return {
            "count": len(within),
            "total_value": total_value,
            "max_value": max_match["value"],
            "max_title": max_match["title"],
            "top_markets": top,
            "window_seconds": window_seconds,
        }

    def summarize_for(
        self, chat_id: Any, window_seconds: int, *, respect_baseline: bool = False,
    ) -> Optional[Dict[str, Any]]:
        """按某个 chat 自己的门槛 + 屏蔽表聚合：摘要 = 这个 chat 实际会收到的那些告警。"""
        return self.summarize_window(
            window_seconds,
            respect_baseline=respect_baseline,
            min_value=self.get_threshold_for(chat_id),
            blocked=self.get_blocked_markets_for(chat_id),
        )

    def recent_values_for(
        self, signer: str, slug: str = "", market_id: str = "", hours: int = 1,
    ) -> "Tuple[RecentValues, RecentValues]":
        """扫一遍滚动窗口，返回近 N 小时内 (同一 signer 的成交额, 同一盘口的成交额)。

        卡片上的"近 1H 次数"要按每个接收方自己的门槛数。这里不直接给次数，而是给
        排好序的金额列表：每个接收方 bisect 一下就知道自己收到过几条（RecentValues.count），
        fanout 时不用每人再扫一遍窗口。盘口按 market_id 比对，没有 id 才按 slug（整场比赛共用一个）。
        """
        cutoff = datetime.now(timezone.utc) - timedelta(hours=hours)
        sig = (signer or "").lower()
        slug_l = (slug or "").lower()
        mid = str(market_id or "")
        by_signer = RecentValues()
        by_market = RecentValues()
        for m in chain(self.recent_matches, self.recent_minor):
            if m["ts"] < cutoff:
                continue
            if sig and m["signer"] == sig:
                by_signer.add(m)
            if mid:
                if m["mid"] == mid:
                    by_market.add(m)
            elif slug_l and m["slug_l"] == slug_l:
                by_market.add(m)
        for found in (by_signer, by_market):
            found.values.sort()
            found.overs.sort()
        return by_signer, by_market

    @property
    def threshold_usdt_wei(self) -> int:
        scale = Decimal(10) ** self.usdt_wei_decimals
        return int((self.threshold_usdt * scale).to_integral_value(rounding=ROUND_DOWN))

    @classmethod
    def from_config(cls, cfg: Config) -> "RuntimeState":
        # 先按 env 默认值初始化，再用磁盘上的快照覆盖（如果有）。
        lang = cfg.default_lang if cfg.default_lang in {"zh", "en"} else "zh"
        state = cls(
            threshold_usdt=cfg.threshold_usdt,
            usdt_wei_decimals=cfg.usdt_wei_decimals,
            lang=lang,
            summary_interval_sec=cfg.summary_interval_sec,
            main_chat_id=str(cfg.tg_chat_id),
            _path=cfg.runtime_state_path,
        )

        saved = load_runtime_state(cfg.runtime_state_path)
        if saved:
            try:
                if "threshold_usdt" in saved:
                    state.threshold_usdt = Decimal(str(saved["threshold_usdt"]))
                if "telegram_offset" in saved:
                    state.telegram_offset = int(saved["telegram_offset"])
                if "lang" in saved and saved["lang"] in {"zh", "en"}:
                    state.lang = saved["lang"]
                if "summary_interval_sec" in saved:
                    state.summary_interval_sec = int(saved["summary_interval_sec"])
                if "summary_baseline_iso" in saved:
                    state.summary_baseline_iso = str(saved["summary_baseline_iso"])
                if "paused" in saved:
                    state.paused = bool(saved["paused"])
                if saved.get("name_display") in {"name", "addr"}:
                    state.name_display = saved["name_display"]
                if "subscribers" in saved and isinstance(saved["subscribers"], dict):
                    # 校验+裁掉异常项；threshold 留 str 形态在 dict 里，用时再转 Decimal
                    valid: Dict[str, Dict[str, Any]] = {}
                    for cid, info in saved["subscribers"].items():
                        if not isinstance(info, dict):
                            continue
                        try:
                            Decimal(str(info.get("threshold_usdt", "0")))
                        except (InvalidOperation, ValueError, TypeError):
                            continue
                        valid[str(cid)] = {
                            "threshold_usdt": str(info.get("threshold_usdt", "0")),
                            "lang": info.get("lang", "zh") if info.get("lang") in {"zh", "en"} else "zh",
                            "created_at": str(info.get("created_at", "")),
                            "last_seen": str(info.get("last_seen", "")),
                            "paused": bool(info.get("paused", False)),
                            "name_display": info.get("name_display") if info.get("name_display") in {"name", "addr"} else "name",
                            "blocked_markets": {
                                str(k): str(v)[:120]
                                for k, v in info["blocked_markets"].items()
                            } if isinstance(info.get("blocked_markets"), dict) else {},
                        }
                        if info.get("unreachable"):
                            valid[str(cid)]["unreachable"] = True
                    state.subscribers = valid
                if "blocked_markets" in saved and isinstance(saved["blocked_markets"], dict):
                    state.blocked_markets = {
                        str(k): str(v)[:120] for k, v in saved["blocked_markets"].items()
                    }
                if "address_labels" in saved and isinstance(saved["address_labels"], dict):
                    state.address_labels = {
                        str(k).lower(): str(v)[:30]
                        for k, v in saved["address_labels"].items()
                        if v
                    }
                LOG.info(
                    "已从 %s 恢复 runtime state: threshold=%s offset=%s lang=%s summary=%ss subscribers=%d labels=%d",
                    cfg.runtime_state_path,
                    state.threshold_usdt, state.telegram_offset, state.lang,
                    state.summary_interval_sec, len(state.subscribers),
                    len(state.address_labels),
                )
                # 启动基线：把每个订阅者的阈值打到日志里，方便对比 redeploy 前后是否被改
                if state.subscribers:
                    detail = ", ".join(
                        f"{cid}=${info.get('threshold_usdt', '?')}"
                        for cid, info in sorted(state.subscribers.items())
                    )
                    LOG.info("[persist] loaded subs: %s", detail)
                    state._persist_snap = {
                        cid: info.get("threshold_usdt", "?")
                        for cid, info in state.subscribers.items()
                    }
            except (InvalidOperation, ValueError, TypeError) as exc:
                LOG.warning("runtime state 字段格式异常 (%s): %s — 用 env 默认", saved, exc)

        return state

    def persist(self) -> None:
        """标记"有改动"，安排把阈值 + offset + lang + summary_interval + subscribers + paused 等写盘。

        以前每条命令都在事件循环上同步写 1~2 次整个状态文件，订阅者一多就卡循环。现在仿照
        seen 文件的做法（_request_seen_save）：序列化在事件循环上做（拿一份一致的快照），
        真正的写文件放到线程池里；一段时间内的多次调用合并，最多每 RUNTIME_SAVE_DEBOUNCE_SEC
        落一次盘（第一次立刻写，之后的合并成一次补写）。
        需要"马上落盘"的地方（退出前）用 flush_now()。没有运行中的事件循环时（同步上下文、
        测试）直接同步写，保证调用返回时已经在盘上。失败只 log。
        """
        if not self._path:
            return
        self._log_subs_snapshot()
        self._dirty_seq += 1
        try:
            loop = asyncio.get_running_loop()
        except RuntimeError:
            self.flush_now()
            return
        task = self._save_task
        if task is None or task.done():
            self._save_task = loop.create_task(self._save_loop())

    def _log_subs_snapshot(self) -> None:
        # 订阅者阈值快照对比上次：变化时打日志，方便回溯哪个 chat 何时改的阈值
        # （只在变化时打，避免 pollers 高频触发 persist 时刷屏）
        snap = {
            cid: info.get("threshold_usdt", "?")
            for cid, info in self.subscribers.items()
        }
        prev = getattr(self, "_persist_snap", None)
        if snap != prev:
            if snap:
                detail = ", ".join(f"{cid}=${v}" for cid, v in sorted(snap.items()))
            else:
                detail = "(无)"
            LOG.info(
                "[persist] subs snapshot: %s (global=$%s)",
                detail, self.threshold_usdt,
            )
            self._persist_snap = snap

    def _snapshot_payload(self) -> str:
        """在事件循环线程里把状态编码成 JSON 字符串：线程那头只管写文件，不会碰到
        正被命令处理改着的 dict（"遍历途中被修改"）。"""
        return json.dumps({
            "threshold_usdt": str(self.threshold_usdt),
            "telegram_offset": self.telegram_offset,
            "lang": self.lang,
            "summary_interval_sec": self.summary_interval_sec,
            "summary_baseline_iso": self.summary_baseline_iso,
            "paused": self.paused,
            "name_display": self.name_display,
            "subscribers": self.subscribers,
            "address_labels": self.address_labels,
            "blocked_markets": self.blocked_markets,
        }, ensure_ascii=False)

    def _write_payload(self, seq: int, payload: str) -> None:
        """写盘（线程池里或主线程都可能调）。按序号丢弃过时的写：后台线程拿着旧快照
        排在锁后面时，不能把退出前 flush_now 刚写下的新状态盖回去。"""
        with _RUNTIME_SAVE_LOCK:
            if seq <= self._written_seq:
                return
            if _write_runtime_state_payload(self._path, payload):
                self._written_seq = seq

    async def _save_loop(self) -> None:
        while self._dirty_seq > self._written_seq:
            wait = self._last_save_at + RUNTIME_SAVE_DEBOUNCE_SEC - time.monotonic()
            if wait > 0:
                await asyncio.sleep(wait)
            seq, payload = self._dirty_seq, self._snapshot_payload()
            self._last_save_at = time.monotonic()
            await asyncio.to_thread(self._write_payload, seq, payload)
            if self._written_seq < seq:
                return  # 写失败（已 log）：不原地死循环重试，下次 persist() 再试

    def flush_now(self) -> None:
        """立刻同步落盘当前状态（不管有没有标记改动）。退出前调用：telegram_offset 这类
        只改内存、没走 persist() 的字段也一并写下。"""
        if not self._path:
            return
        self._dirty_seq += 1
        self._last_save_at = time.monotonic()
        self._write_payload(self._dirty_seq, self._snapshot_payload())

    def has_unsaved_changes(self) -> bool:
        return bool(self._path) and self._dirty_seq > self._written_seq

    # ---------- 私聊订阅者（每个 chat 自己的阈值 / 语言） ----------

    def is_main_chat(self, chat_id: Any) -> bool:
        return str(chat_id) == self.main_chat_id

    def get_threshold_for(self, chat_id: Any) -> Decimal:
        """主告警频道用全局阈值；其它 chat 用各自订阅记录里的阈值。"""
        key = str(chat_id)
        if key == self.main_chat_id:
            return self.threshold_usdt
        info = self.subscribers.get(key)
        if not info:
            return self.threshold_usdt  # 还没订阅，回退全局
        try:
            return Decimal(str(info.get("threshold_usdt", "0")))
        except (InvalidOperation, ValueError, TypeError):
            return self.threshold_usdt

    def get_lang_for(self, chat_id: Any) -> str:
        key = str(chat_id)
        if key == self.main_chat_id:
            return self.lang
        info = self.subscribers.get(key)
        if info and info.get("lang") in {"zh", "en"}:
            return info["lang"]
        return self.lang

    def is_paused_for(self, chat_id: Any) -> bool:
        """主告警频道看 state.paused；DM 看 subscribers[cid]['paused']。"""
        key = str(chat_id)
        if key == self.main_chat_id:
            return self.paused
        info = self.subscribers.get(key)
        return bool(info.get("paused")) if info else False

    def get_name_display_for(self, chat_id: Any) -> str:
        """主告警频道用 state.name_display；DM 用 subscribers[cid]['name_display']。
        返回 'name' 或 'addr'，未识别值兜底成 'name'。"""
        key = str(chat_id) if chat_id is not None else ""
        if not key or key == self.main_chat_id:
            return self.name_display if self.name_display in {"name", "addr"} else "name"
        info = self.subscribers.get(key)
        if info and info.get("name_display") in {"name", "addr"}:
            return info["name_display"]
        return "name"

    def set_name_display_for(self, chat_id: Any, mode: str) -> None:
        """主频道改全局 state.name_display；DM 改自己的。"""
        if mode not in {"name", "addr"}:
            return
        key = str(chat_id)
        if key == self.main_chat_id:
            self.name_display = mode
            return
        self.upsert_subscriber(chat_id)
        self.subscribers[key]["name_display"] = mode

    def set_paused_for(self, chat_id: Any, paused: bool) -> None:
        """主频道改全局 state.paused；DM 改自己 subscribers[cid]['paused']。"""
        key = str(chat_id)
        if key == self.main_chat_id:
            self.paused = paused
            return
        # 用 upsert_subscriber 兜底创建条目，再设 paused
        self.upsert_subscriber(chat_id)
        self.subscribers[key]["paused"] = paused

    def upsert_subscriber(
        self,
        chat_id: Any,
        *,
        threshold_usdt: Optional[Decimal] = None,
        lang: Optional[str] = None,
    ) -> Dict[str, Any]:
        """私聊用户首次发命令就注册；之后调阈值/切语言走这里。主告警频道不入表。"""
        key = str(chat_id)
        if key == self.main_chat_id:
            return {}
        now = datetime.now(timezone.utc).isoformat()
        existing = self.subscribers.get(key)
        if not existing:
            existing = {
                # 默认从 env 全局阈值起步
                "threshold_usdt": str(self.threshold_usdt),
                "lang": self.lang,
                "created_at": now,
                "last_seen": now,
                "paused": False,
                "name_display": "name",
                "blocked_markets": {},
            }
            self.subscribers[key] = existing
            LOG.info("[subscribers] 新订阅 chat_id=%s 默认阈值=%s", key, existing["threshold_usdt"])
        existing["last_seen"] = now
        # 对方主动发了命令 / 点了按钮，说明 bot 又能给它发消息了 → 恢复推送
        if existing.pop("unreachable", None):
            LOG.info("[subscribers] chat_id=%s 重新可达，恢复推送", key)
        if threshold_usdt is not None:
            existing["threshold_usdt"] = str(threshold_usdt)
        if lang in {"zh", "en"}:
            existing["lang"] = lang
        return existing

    def remove_subscriber(self, chat_id: Any) -> bool:
        key = str(chat_id)
        if key in self.subscribers:
            del self.subscribers[key]
            return True
        return False

    def mark_unreachable(self, chat_id: Any) -> bool:
        """Telegram 明确拒收（拉黑 / 注销 / 被踢）的订阅者打上标记，fanout 之后跳过它。

        不删订阅：阈值、语言、屏蔽表都留着，对方回来发任何命令就自动恢复（见
        upsert_subscriber）。返回 True 表示这次是新打的标记（调用方据此决定要不要写盘）。
        主告警频道不在订阅表里，永远不会被标记。
        """
        info = self.subscribers.get(str(chat_id))
        if not info or info.get("unreachable"):
            return False
        info["unreachable"] = True
        return True

    # ---------- 地址别名 ----------

    def address_labels_full_for(self, address: str) -> bool:
        """再给 address 新起一个别名会不会超过 ADDRESS_LABELS_MAX（改已有地址的别名不算新增）。"""
        key = (address or "").strip().lower()
        return key not in self.address_labels and len(self.address_labels) >= ADDRESS_LABELS_MAX

    def set_address_label(self, address: str, label: str) -> str:
        """给一个地址起别名。label 会被裁到 30 字符。返回最终落库的别名。
        表满了（ADDRESS_LABELS_MAX）时不再新增，返回空串；调用方先用 address_labels_full_for 判断、给出提示。"""
        key = (address or "").strip().lower()
        clean = (label or "").strip()[:30]
        if not key or not clean:
            return ""
        if self.address_labels_full_for(key):
            return ""
        self.address_labels[key] = clean
        return clean

    def remove_address_label(self, address: str) -> bool:
        key = (address or "").strip().lower()
        if key in self.address_labels:
            del self.address_labels[key]
            return True
        return False

    def get_address_label(self, address: str) -> str:
        key = (address or "").strip().lower()
        return self.address_labels.get(key, "")

    # ---------- 市场屏蔽（主频道全局 / DM 各自） ----------

    def remember_market(self, token: str, title: str) -> None:
        """格式化卡片时把 token → 标题 记进内存缓存，供"屏蔽"回调取展示名。"""
        if not token:
            return
        self.market_meta[token] = (title or token)[:120]
        while len(self.market_meta) > 2000:
            self.market_meta.popitem(last=False)

    def get_blocked_markets_for(self, chat_id: Any) -> Dict[str, str]:
        """返回该 chat 的 token→标题 屏蔽表。主频道用全局，DM 用各自的。"""
        key = str(chat_id) if chat_id is not None else ""
        if not key or key == self.main_chat_id:
            return self.blocked_markets
        info = self.subscribers.get(key)
        if info and isinstance(info.get("blocked_markets"), dict):
            return info["blocked_markets"]
        return {}

    def is_token_blocked_for(self, chat_id: Any, token: str) -> bool:
        if not token:
            return False
        return token in self.get_blocked_markets_for(chat_id)

    def block_token_for(self, chat_id: Any, token: str, title: str = "") -> None:
        """把市场加入该 chat 的屏蔽表。主频道改全局，DM 改自己（兜底创建订阅条目）。"""
        if not token:
            return
        display = (title or token)[:120]
        key = str(chat_id)
        if key == self.main_chat_id:
            self.blocked_markets[token] = display
            return
        self.upsert_subscriber(chat_id)
        self.subscribers[key].setdefault("blocked_markets", {})[token] = display

    def unblock_token_for(self, chat_id: Any, token: str) -> bool:
        key = str(chat_id)
        if key == self.main_chat_id:
            if token in self.blocked_markets:
                del self.blocked_markets[token]
                return True
            return False
        info = self.subscribers.get(key)
        if info and isinstance(info.get("blocked_markets"), dict) and token in info["blocked_markets"]:
            del info["blocked_markets"][token]
            return True
        return False

    def clear_blocked_for(self, chat_id: Any) -> int:
        """清空该 chat 的屏蔽表，返回清掉的条数。"""
        bm = self.get_blocked_markets_for(chat_id)
        n = len(bm)
        bm.clear()
        return n


def load_runtime_state(path: str) -> Optional[Dict[str, Any]]:
    if not path or not os.path.exists(path):
        return None
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data
        LOG.warning("runtime state 文件格式异常 (%s)，期望 object，得到 %s", path, type(data))
    except Exception as exc:
        LOG.warning("加载 runtime state 失败 (%s): %s", path, exc)
    return None


# persist() 合并写盘的最短间隔（秒）：一阵密集的命令 / 按钮只落 1~2 次盘。
RUNTIME_SAVE_DEBOUNCE_SEC = 1.5
# 全局地址别名表的条数上限，防止状态文件被撑大（每条 ≈ 80 字节，2000 条 ≈ 160KB）。
ADDRESS_LABELS_MAX = 2000
# runtime state 平时在线程池里写，退出时还会在主线程同步写一次；共用同一个 tmp 文件名，
# 用锁串起来（同 _SEEN_SAVE_LOCK）。
_RUNTIME_SAVE_LOCK = threading.Lock()


def _write_runtime_state_payload(path: str, payload: str) -> bool:
    """原子写一份已经编码好的 runtime state。成功返回 True；失败只 log、返回 False。
    调用方负责持有 _RUNTIME_SAVE_LOCK。"""
    if not path:
        return False
    tmp = f"{path}.tmp"
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(payload)
        os.replace(tmp, path)
        return True
    except Exception as exc:
        LOG.warning("保存 runtime state 失败 (%s): %s", path, exc)
        return False


def save_runtime_state(path: str, data: Dict[str, Any]) -> None:
    if not path:
        return
    try:
        payload = json.dumps(data, ensure_ascii=False)
    except Exception as exc:
        LOG.warning("保存 runtime state 失败 (%s): %s", path, exc)
        return
    with _RUNTIME_SAVE_LOCK:
        _write_runtime_state_payload(path, payload)


def check_persistence_writable(cfg: "Config") -> bool:
    """启动时探测一次 RUNTIME_STATE_PATH 是否真的可写。Railway 没挂 volume
    时这里会失败，让 main() 决定是否打告警。"""
    path = cfg.runtime_state_path
    if not path:
        return True  # 用户主动关了持久化
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        probe = f"{path}.probe"
        with open(probe, "w", encoding="utf-8") as f:
            f.write("ok")
        os.remove(probe)
        return True
    except Exception as exc:
        LOG.warning("[persistence] %s 不可写: %s", path, exc)
        return False


# 每份价格的上限是 1 USDT，所以不带小数点、且 ≥ 2 的"价格"只可能是 wei 编码。
PRICE_WEI_FLOOR = Decimal(2)
# 份额（amountFilled）同理要给一个比默认更准的下限。默认是 1e16（0.01 份）：不到 0.01 份的碎单会被当成
# "没编码的大整数"，乘出 1e15 量级的金额，被"超过 10 亿"的护栏拦下，每笔打两行让人去贴字段名的警告。
# 实测 24 小时 106 万笔成交，amountFilled 全是整数 wei、没有一条带小数点，其中 151 笔不到 0.01 份
# （金额都不到 1 分钱）。整数 ≥ 1e9 就按 wei 算：当 wei 是不到十亿分之一份，当没编码的份数是十亿份以上，
# 后者不可能。更小的整数还是按没编码处理，留给接口万一直接给份数的情况。
SHARES_WEI_FLOOR = Decimal(10) ** 9
# 算出来的成交额 / 单价抹到这一位（十亿分之一 USDT）。链上的金额是整数除法的结果，接口给的
# priceExecuted 又是"总额 ÷ 份额"舍掉尾数后的值，乘回去、除回去都会差最后几位：链上正好付了
# 5 USDT 的单，按 份额 × 价格 算出来是 4.99999999999999999980。卡片上的金额和单价是向下取整
# 显示的，不抹掉这点零头就会显示成 $4.99 / 24.9¢；更要紧的是，金额正好等于阈值的单
# （比如正好 $1,000）会被判成"没过阈值"而漏掉。
USDT_DUST = Decimal("0.000000001")


def to_decimal(
    value: Any,
    decimals: int = 18,
    *,
    wei_hint: bool = True,
    wei_floor: Optional[Decimal] = None,
) -> Decimal:
    """
    把 API 里的数字转成 Decimal。

    - "123.45" 直接作为 Decimal
    - 很大的整数字符串按 wei / 1e18 处理
    - 空值或异常值（含 NaN / Infinity）返回 0

    wei_floor：整数字符串 ≥ 这个值才按 wei 缩放，默认 10^(decimals-2)（即 0.01 个单位）。
    这个默认值是给"不确定是不是 wei"的金额字段留的余地；对值域已知的字段应该传
    更准的下限 —— 比如价格传 PRICE_WEI_FLOOR，否则 1¢ 以下的价格（wei 值 < 1e16）
    会被当成"没编码的大整数"，算出 1e15 量级的离谱单价。
    """
    if value is None:
        return Decimal("0")

    if isinstance(value, Decimal):
        return value

    s = str(value).strip().replace(",", "")

    if not s or s.lower() in {"none", "null", "nan"}:
        return Decimal("0")

    if s.startswith("$"):
        s = s[1:]

    try:
        out = Decimal(s)
    except InvalidOperation:
        return Decimal("0")

    # "sNaN" / "Infinity" 这类 Decimal 认、但一比较或 quantize 就抛异常的值，统一当 0。
    if not out.is_finite():
        return Decimal("0")

    # Predict 的金额参数叫 minValueUsdtWei，通常是整数 wei。
    # 对没有小数点且数量级很大的值做自动缩放。
    if wei_hint and "." not in s:
        floor = wei_floor if wei_floor is not None else Decimal(10) ** max(decimals - 2, 1)
        if abs(out) >= floor:
            out = out / (Decimal(10) ** decimals)

    return out


def fmt_decimal(x: Decimal, places: int = 2) -> str:
    q = Decimal(10) ** -places
    x = x.quantize(q, rounding=ROUND_DOWN)
    return f"{x:,.{places}f}"


def fmt_money_full(x: Decimal) -> str:
    """钱的精确格式（带千分位 + 固定 2 位小数）：$1,948.00 / $480.97。
    巨鲸卡片用，跟 flamy.gg 风格一致。"""
    if x <= 0:
        return "-"
    q = x.quantize(Decimal("0.01"), rounding=ROUND_DOWN)
    return f"${q:,.2f}"


def fmt_qty(x: Decimal) -> str:
    """份额数量自适应：整数则无小数（2,000），有小数则保留 2 位（484.36）。
    带千分位。"""
    if x <= 0:
        return "0"
    integer_part = x.to_integral_value(rounding=ROUND_DOWN)
    if x == integer_part:
        return f"{int(integer_part):,}"
    return f"{x.quantize(Decimal('0.01'), rounding=ROUND_DOWN):,.2f}"


@functools.lru_cache(maxsize=8)
def get_display_tz(name: str) -> Tuple[Any, str]:
    """根据 IANA 名解析时区。失败回退 UTC。返回 (tzinfo, label)。
    带缓存：每张卡片都会调，配置写错时"无法解析"的 warning 只打一次而不是每单一次。"""
    if name and name.upper() != "UTC":
        try:
            return ZoneInfo(name), name
        except (ZoneInfoNotFoundError, ValueError):
            LOG.warning("DISPLAY_TZ=%r 无法解析，回退 UTC", name)
    return timezone.utc, "UTC"


def parse_iso_ts(raw: Any) -> Optional[datetime]:
    """把 'YYYY-MM-DDTHH:MM:SS[.fff]Z' 解析成带 tz 的 datetime。失败返回 None。"""
    if not raw:
        return None
    try:
        s = str(raw).strip().replace("Z", "+00:00")
        ts = datetime.fromisoformat(s)
        if ts.tzinfo is None:
            ts = ts.replace(tzinfo=timezone.utc)
        return ts
    except Exception:
        return None


def _executed_epoch(ev: Any) -> Optional[float]:
    """一行成交的成交时间（epoch 秒）；不是成交对象、没有时间或解析不了的返回 None。"""
    if not isinstance(ev, dict):
        return None
    ts = parse_iso_ts(ev.get("executedAt") or ev.get("createdAt"))
    return ts.timestamp() if ts is not None else None


def short_addr(addr: Any) -> str:
    s = str(addr or "")
    if len(s) <= 14:
        return s or "-"
    return f"{s[:6]}…{s[-6:]}"


# 钱包地址（EVM）：0x + 40 位十六进制
_WALLET_ADDRESS_RE = re.compile(r"0x[0-9a-fA-F]{40}")


def _header_int(headers: Any, name: str) -> Optional[int]:
    """读一个非负整数的响应头（如 RateLimit-Remaining），没有或不是数字返回 None。"""
    raw = headers.get(name)
    if raw is None:
        return None
    try:
        value = int(str(raw).strip())
    except ValueError:
        return None
    return value if value >= 0 else None


def _percentile(sorted_values: List[float], q: float) -> float:
    """已排好序的样本取分位数（最近秩）。调用方保证列表非空。"""
    idx = int(round(q * (len(sorted_values) - 1)))
    return sorted_values[min(len(sorted_values) - 1, max(0, idx))]


@dataclass
class AlertTrace:
    """一笔过阈值的成交从"拉到"到"发出去"的时间点（time.monotonic 秒），/speed 拿来算分段耗时。"""
    # executedAt → 拉到它的那次轮询应答，秒。executedAt 只精确到秒，所以平均虚高约 0.5s。
    executed_lag: Optional[float]
    seen_at: float                 # 拉到它的时刻
    source: str = "api"            # api = Predict 接口，chain = 链上直连先看到，split = 按整单推的
    late: bool = False             # 接口里入库晚、排到第一页后面，是深拉补到的（以前会漏）
    name_wait: float = 0.0         # 为等钱包显示名停了多久
    enqueued_at: float = 0.0       # 渲染完、进出站队列的时刻；0 = 没有接收方，没发
    first_sent_at: float = 0.0     # 第一个接收方的 sendMessage 得到 Telegram 确认的时刻；0 = 还没发出去
    last_sent_at: float = 0.0      # 最后一个接收方确认的时刻（订阅者多的时候看 fanout 拖了多久）
    recipients: int = 0
    delivered: int = 0
    failed: int = 0                # 发送失败 / 积压被丢弃

    def note_result(self, ok: bool) -> None:
        if not ok:
            self.failed += 1
            return
        now = time.monotonic()
        self.delivered += 1
        if not self.first_sent_at:
            self.first_sent_at = now
        self.last_sent_at = now


# 告警这条路上每一环多久没动静算"不通"（秒）。拉成交正常每秒好几次；被限速（429）时最多停一分钟，
# 那不算故障。Telegram 的长轮询最多 25 秒回来一次，单次最多等 35 秒。
HEALTH_PULL_STALE_SEC = 75.0
HEALTH_TG_STALE_SEC = 90.0
# "拉得到、但一直没有新成交 / 金额都解不出来"的时限（秒）：通知关掉时也按它判断 /readyz。
HEALTH_LIMIT_SEC = 600.0
# 连着这么多条告警出同样的事才算故障：被 Telegram 拒收（被踢 / 被拉黑这种一次就算）、发不出去、拼不出来。
HEALTH_CHAT_REJECTS = 3


class Health:
    """告警这条路通不通：拉成交、解金额、发 Telegram 每成功 / 失败一次就记一笔。都在热路径上，
    只做赋值；/status 和 HealthWatch 来读。时刻都是 time.monotonic()，原因是 (中文, 英文)。"""

    def __init__(self) -> None:
        now = time.monotonic()
        self.started_at = now
        self.pulled = False            # 这次启动以来有没有成功拉到过
        self.pull_ok_at = now          # 最近一次拉到并处理完一轮成交
        self.pull_error = ("", "")
        self.trade_at = now            # 最近一次拉到新成交
        self.valued_at = now           # 最近一次有新成交算得出金额
        self.tg_ok_at = now            # Telegram 最近一次正常应答
        self.tg_error = ("", "")
        self.chat_rejected_at = 0.0    # 主频道从什么时候起一直被 Telegram 拒收；0 = 没有
        self.chat_rejects = 0
        self.chat_error = ""
        self.unsent = 0                # 主频道的告警接连没发出去的条数；主频道收到一条消息就清零
        self.unsent_since = 0.0
        self.send_error = ("", "")
        self.crashes = 0               # 过了阈值的成交接连拼不出告警的次数；拼成一条就清零
        self.crashed_at = 0.0
        self.lost = 0                  # 启动以来主频道没发出去的告警
        self.lost_at: Deque[float] = deque(maxlen=5000)

    def note_tg_ok(self, to_main: bool = False) -> None:
        now = time.monotonic()
        # 刚才是 Telegram 整个不通（另算 "telegram"）、现在通了：那期间没发出去的不说明主频道有问题
        if to_main or now - self.tg_ok_at > HEALTH_TG_STALE_SEC:
            self.unsent = 0
        self.tg_ok_at = now
        if to_main and self.chat_rejects:
            self.chat_rejects = 0
            self.chat_rejected_at = 0.0

    def note_chat_rejected(self, reason: str, permanent: bool) -> None:
        """主频道拒收了一条。permanent = 被踢 / 被拉黑 / 找不到这个 chat，再发也一样。"""
        if not self.chat_rejects:
            self.chat_rejected_at = time.monotonic()
        self.chat_rejects += HEALTH_CHAT_REJECTS if permanent else 1
        self.chat_error = reason

    def note_lost(self) -> None:
        self.lost += 1
        self.lost_at.append(time.monotonic())

    def note_unsent(self, since: float) -> None:
        """一条告警试到最后也没发进主频道（限速、5xx、连不上）。since = 从什么时候开始发它的。
        不能只看 tg_ok_at：收命令的长轮询一直正常、只有发消息失败时，那个时刻照样在刷新。"""
        if not self.unsent:
            self.unsent_since = since
        self.unsent += 1
        self.note_lost()

    def note_crash(self) -> None:
        """一笔过了阈值的成交，拼告警的时候出错了。"""
        if not self.crashes:
            self.crashed_at = time.monotonic()
        self.crashes += 1
        self.note_lost()

    def note_built(self) -> None:
        self.crashes = 0

    def issues(self, now: float, limit: float = HEALTH_LIMIT_SEC) -> List[Tuple[str, float]]:
        """现在哪些环节不通：[(代号, 从什么时候起)]。代号的说明文字见 health_issue_text。"""
        found: List[Tuple[str, float]] = []
        if now - self.pull_ok_at > HEALTH_PULL_STALE_SEC:
            found.append(("pull", self.pull_ok_at))
        elif now - self.trade_at >= limit:
            found.append(("quiet", self.trade_at))
        elif now - self.valued_at >= limit:
            found.append(("value", self.valued_at))
        if self.crashes >= HEALTH_CHAT_REJECTS:
            found.append(("build", self.crashed_at))
        if now - self.tg_ok_at > HEALTH_TG_STALE_SEC:
            found.append(("telegram", self.tg_ok_at))
        elif self.chat_rejects >= HEALTH_CHAT_REJECTS:
            found.append(("chat", self.chat_rejected_at))
        elif self.unsent >= HEALTH_CHAT_REJECTS:
            found.append(("send", self.unsent_since))
        return found


def health_issue_text(code: str, health: Health, lang: str = "zh") -> str:
    """一个不通的环节用一句话说清楚（纯文本，进消息前要 escape）。"""
    zh = lang == "zh"
    if code == "pull":
        reason = health.pull_error[0 if zh else 1]
        text = "拉不到 Predict 的成交" if zh else "can't fetch trades from Predict"
    elif code == "quiet":
        reason = "平时几秒就有一笔；可能是 Predict 停了，也可能是接口卡在旧数据上" if zh else (
            "normally there is one every few seconds; Predict may be down or its API stuck on old data")
        text = "接口连得上，但一直没有新成交" if zh else "the API answers but shows no new trades"
    elif code == "value":
        reason = "多半是 Predict 改了接口格式，要改代码" if zh else (
            "Predict probably changed its API format; the code needs an update")
        text = "拉到的成交算不出金额" if zh else "trades arrive but their value can't be decoded"
    elif code == "build":
        reason = "多半是 Predict 改了接口格式，看日志里的报错" if zh else (
            "Predict probably changed its API format; see the errors in the log")
        text = "告警内容拼不出来" if zh else "alert messages can't be built"
    elif code == "telegram":
        reason = health.tg_error[0 if zh else 1]
        text = "连不上 Telegram" if zh else "can't reach Telegram"
    elif code == "send":
        reason = health.send_error[0 if zh else 1]
        text = "告警接连发不出去" if zh else "alerts keep failing to send"
    else:
        reason = health.chat_error[:160]
        text = "告警发不进主频道" if zh else "Telegram rejects alerts to the main chat"
    if not reason:
        return text
    return f"{text}（{reason}）" if zh else f"{text} ({reason})"


def span_text(seconds: float, lang: str = "zh") -> str:
    """大概多久：42 秒 / 12 分钟 / 3 小时 5 分钟 / 2 天 4 小时。"""
    total = max(0, int(seconds))
    units = (("天", "d", 86400), ("小时", "h", 3600), ("分钟", "m", 60), ("秒", "s", 1))
    for i, (zh, en, size) in enumerate(units):
        if total >= size or size == 1:
            parts = [(total // size, zh, en)]
            if size > 60:  # 天带小时、小时带分钟；再细就没必要了
                nxt = units[i + 1]
                parts.append((total % size // nxt[2], nxt[0], nxt[1]))
            return " ".join(
                f"{n} {name}" if lang == "zh" else f"{n}{short}" for n, name, short in parts if n or len(parts) == 1
            )
    return ""


def health_status_text(health: Health, lang: str = "zh") -> str:
    """/status 里的运行状况：正常时一行，不通时每个环节一行。"""
    zh = lang == "zh"
    now = time.monotonic()
    lines = [
        f"🔴 {html.escape(health_issue_text(code, health, lang))}"
        + (f"，已经 {span_text(now - since)}" if zh else f", for {span_text(now - since, lang)}")
        for code, since in health.issues(now, limit=120.0)
    ]
    up = span_text(now - health.started_at, lang)
    if not lines and not health.pulled:
        lines.append(f"🟡 刚启动 {up}，还没拉到成交" if zh else f"🟡 Started {up} ago, no trades fetched yet")
    elif not lines:
        ago = span_text(max(1.0, now - health.trade_at), lang)
        lines.append(
            f"🟢 运行正常，已运行 {up}，最近一笔成交在 {ago}前" if zh
            else f"🟢 Running fine for {up}, last trade {ago} ago"
        )
    if health.lost:
        lines.append(
            f"📭 这次启动以来有 {health.lost} 条告警没发出去" if zh
            else f"📭 {health.lost} alerts were not delivered since start"
        )
    return "\n".join(lines)


class SpeedStats:
    """各环节耗时的滚动样本：只在内存里、重启清零，/speed 和监控心跳日志读它。

    样本都是 (记录时刻 time.monotonic, 值)；定长 deque，新的挤掉旧的，读的时候再按时间窗筛。
    写入都在热路径上（每次轮询、每笔新成交），所以只做一次 append，统计留到读的时候算。
    """

    def __init__(self) -> None:
        self.poll_rtt: Deque[Tuple[float, float]] = deque(maxlen=3000)   # 成交轮询请求的往返，秒
        self.poll_sent: Deque[float] = deque(maxlen=3000)                # 每个轮询请求发出的时刻
        self.feed_lag: Deque[Tuple[float, float]] = deque(maxlen=8000)   # executedAt → 拉到，秒
        # 接口里入库晚、排到第一页后面，普通轮询看不到、靠深拉补到的成交：拉到的时刻
        self.late_rows: Deque[float] = deque(maxlen=3000)
        self.name_rtt: Deque[Tuple[float, float]] = deque(maxlen=600)    # 查显示名请求的往返
        self.name_wait: Deque[Tuple[float, float]] = deque(maxlen=600)   # 一批告警为等显示名停了多久
        self.tg_rtt: Deque[Tuple[float, float]] = deque(maxlen=600)      # sendMessage 请求的往返
        self.alerts: Deque[AlertTrace] = deque(maxlen=500)
        self.health = Health()                    # 告警这条路通不通，见 HealthWatch
        self.tg_http = ""                         # 到 Telegram 的连接最近一次应答的协议版本（"HTTP/2"）
        self.cf_colo = ""                         # 最近一次 Predict 应答经过的 Cloudflare 机房（cf-ray 后缀）
        # ---- 链上直连（没开的时候这几个一直是空的）----
        self.chain_rtt: Deque[Tuple[float, float]] = deque(maxlen=3000)   # 问一次节点的往返，秒
        self.chain_lag: Deque[Tuple[float, float]] = deque(maxlen=8000)   # 出块时间 → 从节点读到，秒
        # 同一笔成交：接口拉到的时刻 − 链上读到的时刻，秒。正数 = 链上先到
        self.chain_lead: Deque[Tuple[float, float]] = deque(maxlen=8000)
        # 过了阈值、但链上通道没法发（市场还没在接口里见过），留给接口发的；值是成交额
        self.chain_miss: Deque[Tuple[float, float]] = deque(maxlen=600)
        # 链上已经发了告警、之后却一直没在接口里出现的；值是等了多久才放弃核对
        self.chain_orphans: Deque[Tuple[float, float]] = deque(maxlen=100)

    @staticmethod
    def summarize(
        samples: Iterable[Tuple[float, float]], window: float, now: Optional[float] = None,
    ) -> Optional[Dict[str, float]]:
        """最近 window 秒内样本的 n / min / p50 / p90 / max；一个样本都没有返回 None。"""
        if now is None:
            now = time.monotonic()
        values = sorted(v for ts, v in list(samples) if now - ts <= window)
        if not values:
            return None
        return {
            "n": float(len(values)),
            "min": values[0],
            "p50": _percentile(values, 0.5),
            "p90": _percentile(values, 0.9),
            "max": values[-1],
        }


def market_block_token(market_id: Any = "", slug: Any = "") -> str:
    """为"屏蔽某市场"算一个稳定且短的 token（优先 market_id，回退 slug）。

    token 会进 Telegram callback_data（上限 64 字节），所以过长的 base 用
    sha256 前 16 位压短。同一市场每次都得到相同 token，保证屏蔽/取消屏蔽匹配。
    """
    base = str(market_id or "").strip() or str(slug or "").strip().lower()
    if not base:
        return ""
    if len(base) <= 48:
        return base
    return hashlib.sha256(base.encode("utf-8")).hexdigest()[:16]


def load_seen(path: str, max_size: int) -> "OrderedDict[str, None]":
    """从磁盘加载 seen ID 列表，重启后用来过滤已推送过的事件。"""
    seen: "OrderedDict[str, None]" = OrderedDict()
    if not path or not os.path.exists(path):
        return seen
    try:
        with open(path, "r", encoding="utf-8") as f:
            ids = json.load(f)
        if not isinstance(ids, list):
            LOG.warning("seen 状态文件格式异常 (%s)，忽略", path)
            return seen
        for eid in ids[-max_size:]:
            seen[str(eid)] = None
        LOG.info("已从 %s 加载 %d 条 seen", path, len(seen))
    except Exception as exc:
        LOG.warning("加载 seen 状态失败 (%s): %s", path, exc)
    return seen


# save_seen 平时跑在线程池里；收尾时还会在主线程同步调一次。两边共用同一个 tmp 文件名，
# 用锁串起来，免得前后脚的两次写互相踩。
_SEEN_SAVE_LOCK = threading.Lock()


def save_seen(path: str, seen: Iterable[str]) -> None:
    """原子写 seen 列表。失败只 log，不影响监控。

    放到线程池里跑的时候，要传一份快照（list(seen)）：事件循环那头还在往 seen 里加东西，
    这边直接遍历原对象会撞上"遍历途中被修改"。
    """
    if not path:
        return
    tmp = f"{path}.tmp"
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        # 先在内存里编码好再一次 write（json.dump(obj, f) 是逐元素调 f.write，略慢）。
        payload = json.dumps(list(seen), separators=(",", ":"))
        with _SEEN_SAVE_LOCK:
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(payload)
            os.replace(tmp, path)
    except Exception as exc:
        LOG.warning("保存 seen 状态失败 (%s): %s", path, exc)


def username_state_path_from_env() -> str:
    """钱包显示名缓存存哪儿：USERNAME_STATE_PATH 优先；没填就放 SEEN_STATE_PATH 同一个目录
    （SEEN_STATE_PATH 设成空 = 不存盘的话，这个也不存）。"""
    raw = os.getenv("USERNAME_STATE_PATH")
    if raw is not None:
        return raw.strip()
    seen = os.getenv("SEEN_STATE_PATH", "/data/predict_seen.json").strip()
    return os.path.join(os.path.dirname(seen) or ".", "usernames.json.gz") if seen else ""


def load_usernames_file(path: str) -> List[Tuple[str, str, float]]:
    """读存盘的显示名：[(小写地址, 名字, 查到时的墙上时间)]。文件没有 / 坏了返回空表，只记日志。"""
    if not path:
        return []
    try:
        with gzip.open(path, "rt", encoding="utf-8") as f:
            data = json.load(f)
    except FileNotFoundError:
        return []
    except Exception as exc:
        LOG.warning("[username] 读显示名存盘 %s 失败，从头查: %s", path, exc)
        return []
    out: List[Tuple[str, str, float]] = []
    rows = data.get("names") if isinstance(data, dict) and data.get("v") == 1 else None
    for row in rows if isinstance(rows, list) else []:
        if (isinstance(row, list) and len(row) == 3 and isinstance(row[0], str) and isinstance(row[1], str)
                and isinstance(row[2], (int, float)) and not isinstance(row[2], bool)):
            out.append((row[0], row[1], float(row[2])))
    return out


_USERNAMES_SAVE_LOCK = threading.Lock()


def save_usernames_file(path: str, items: List[Tuple[str, str, float]]) -> None:
    """原子写显示名缓存（gzip JSON）。在线程池里跑，传进来的是快照。失败只记日志。"""
    if not path:
        return
    tmp = f"{path}.tmp"
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        payload = json.dumps({"v": 1, "saved_at": time.time(), "names": items},
                             ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        with _USERNAMES_SAVE_LOCK:
            with open(tmp, "wb") as f:
                f.write(gzip.compress(payload, 6))
            os.replace(tmp, path)
    except Exception as exc:
        LOG.warning("[username] 保存显示名缓存失败 (%s): %s", path, exc)


_SLUG_ACRONYMS: frozenset = frozenset({
    "ET", "PT", "CT", "MT", "PM", "AM", "UTC", "EST", "PST", "GMT",
    "BTC", "ETH", "SOL", "USD", "USDT", "USDC", "NFT", "FDV",
    "IPO", "CEO", "CFO", "CTO",
    "NFL", "NBA", "MLB", "NHL", "UFC", "F1", "MLS",
    "AI", "ML", "US", "UK", "EU", "UN", "GDP", "FED", "SEC", "ETF",
    "API", "CPI", "DAO", "DEX",
})


def slug_to_label(slug: str) -> str:
    """把 'polymarket-fdv-one-day-after-launch' 转成 'Polymarket FDV One Day After Launch'。

    用作市场告警里"父问题"的近似显示，让标题不再光秃秃只有一个 "$4B"。
    常见缩写（ET/PM/UTC/BTC...）整词大写，避免被 capitalize() 弄成 Et/Pm。
    """
    if not slug:
        return ""
    text = slug.replace("-", " ").replace("_", " ").strip()
    if not text:
        return ""
    out: List[str] = []
    for w in text.split():
        if not w:
            continue
        if w.upper() in _SLUG_ACRONYMS:
            out.append(w.upper())
        else:
            out.append(w.capitalize())
    return " ".join(out)


def extract_signer(event: Dict[str, Any]) -> str:
    taker = event.get("taker") if isinstance(event.get("taker"), dict) else {}
    return str(taker.get("signer") or event.get("signer") or "").strip()


def extract_tx_hash(event: Dict[str, Any]) -> str:
    """
    从可能的字段里取出"链上 settlement 交易哈希"，找不到返回空串。

    注意：Predict 把"撮合事件 ID"和"链上结算 tx 哈希"是分开的。一些字段
    （比如 hash / id）只是撮合层面的内部 ID，bscscan 上根本查不到。
    所以候选顺序按"越像 on-chain settlement 的越靠前"排，并显式去重内部 id。
    """
    transaction = event.get("transaction") if isinstance(event.get("transaction"), dict) else None
    settlement = event.get("settlement") if isinstance(event.get("settlement"), dict) else None
    onchain = event.get("onchain") if isinstance(event.get("onchain"), dict) else None

    # 越往前越优先：明确表明是链上结算 / 区块链交易的字段
    candidates = (
        event.get("settlementTxHash"),
        event.get("settlementTransactionHash"),
        (settlement or {}).get("transactionHash"),
        (settlement or {}).get("txHash"),
        (settlement or {}).get("hash"),
        event.get("onchainTxHash"),
        event.get("onchainHash"),
        (onchain or {}).get("transactionHash"),
        (onchain or {}).get("hash"),
        event.get("transactionHash"),
        (transaction or {}).get("transactionHash"),
        (transaction or {}).get("hash"),
        event.get("txHash"),
        event.get("txnHash"),
        event.get("transaction_hash"),
        event.get("hash"),  # 最后兜底；这个常常是撮合层面的内部 ID
    )
    for c in candidates:
        if c:
            s = str(c).strip()
            if s:
                return s
    return ""


def stable_event_id(event: Dict[str, Any]) -> str:
    """
    用稳定的业务字段构造去重 ID。

    旧实现的 fallback 是对整条 event JSON 做 hash，遇到 API 加新字段、字段顺序
    变化、嵌套 market 对象的 title/slug 改名时，就会把同一笔成交当成新成交
    导致重复推送。这里改成只取已知 stable 的字段，按固定顺序拼接后 hash。
    """
    # 每轮轮询会对整页（默认 30 条）各算一次，字段各只查一次。
    market = event.get("market")
    if not isinstance(market, dict):
        market = {}
    taker = event.get("taker")
    if not isinstance(taker, dict):
        taker = {}
    outcome = taker.get("outcome")
    if not isinstance(outcome, dict):
        outcome = {}
    makers = event.get("makers")
    if not isinstance(makers, list):
        makers = []

    maker_sigs = "|".join(sorted(
        str(m.get("signer") or "")
        for m in makers
        if isinstance(m, dict)
    ))

    parts = [
        extract_tx_hash(event),
        str(event.get("executedAt") or event.get("createdAt") or ""),
        str(market.get("id") or event.get("marketId") or ""),
        str(taker.get("signer") or event.get("signer") or ""),
        str(taker.get("quoteType") or event.get("quoteType") or ""),
        str(outcome.get("indexSet") or outcome.get("name") or ""),
        str(event.get("amountFilled") or taker.get("amount") or ""),
        str(event.get("priceExecuted") or taker.get("price") or ""),
        maker_sigs,
    ]

    raw = "\x1f".join(parts)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def normalize_text(s: Any, limit: int = 180) -> str:
    text = str(s or "").strip()
    if len(text) > limit:
        text = text[: limit - 1] + "…"
    return html.escape(text)


TRANSLATIONS: Dict[str, Dict[str, str]] = {
    "zh": {
        "whale_title": "🐳 <b>巨鲸提醒</b>",
        "made_trade": "进行了一笔交易：",
        "buy": "买入",
        "sell": "卖出",
        "trade": "成交",
        "shares": "份额",
        "view_market": "📊 查看市场",
        "view_wallet": "👤 查看钱包",
        "view_tx": "🔗 交易哈希",
        "btn_block_market": "🚫 屏蔽该市场",
        "btn_unblock_market": "✅ 取消屏蔽",
        "btn_blocked_list": "🚫 屏蔽列表",
        "blocked_title": "🚫 <b>已屏蔽的市场</b>",
        "blocked_empty": "（暂无屏蔽的市场，可在大单卡片上点「🚫 屏蔽该市场」）",
        "blocked_hint": "这些市场的大单不会再推给你。点下方按钮取消屏蔽：",
        "btn_blocked_clear": "🗑 清空全部",
        "blocked_ack_on": "🚫 已屏蔽，不再推送该市场",
        "blocked_ack_off": "✅ 已取消屏蔽该市场",
        "blocked_cleared": "✅ 已清空屏蔽列表",
        "anon_wallet": "匿名钱包",
        "match_started": "✅ <b>Predict 成交大单监控已启动</b>",
        "threshold": "阈值",
        "interval": "检查间隔",
        "open_menu_hint": "点底部「菜单」或发 /menu 调阈值",
        "menu_title": "🐋 <b>Predict 监控</b>",
        "match_short": "成交阈值",
        "lang_zh": "中文",
        "lang_en": "EN",
        "lang_switched": "已切换到中文",
        "btn_lang_switch": "🌐 EN",
        "btn_refresh": "🔄",
        "btn_summary": "📊 摘要",
        "btn_pause": "⏸ 暂停",
        "btn_resume": "▶️ 恢复",
        "btn_dfreq": "⏱ 汇总频率",
        "btn_dfreq_back": "◀️ 返回",
        "btn_dfreq_off": "关闭",
        "btn_dfreq_30m": "30 分钟",
        "btn_dfreq_1h": "1 小时",
        "btn_dfreq_3h": "3 小时",
        "btn_dfreq_6h": "6 小时",
        "btn_dfreq_12h": "12 小时",
        "btn_dfreq_24h": "24 小时",
        "dfreq_title": "⏱ <b>汇总推送频率</b>",
        "dfreq_hint": "每隔多久把这段时间内的大单聚合成一条摘要推给你？",
        "dfreq_current_fmt": "当前：<b>{label}</b>",
        "dfreq_off_label": "已关闭",
        "dfreq_set_ok_fmt": "✅ 已设为每 <b>{label}</b> 推一次摘要",
        "dfreq_set_off_ok": "✅ 已关闭自动汇总（仍可点 📊 摘要 手动看）",
        "dfreq_short": "汇总频率",
        "btn_test": "🧪 测试推送",  # 保留键以备 _send_test_alert 调用，按钮已不挂菜单
        "btn_order_alerts": "🔔 订单成交提醒 → @predictfun007_bot",
        "btn_name_display_name": "👤 用户名",
        "btn_name_display_addr": "🆔 地址",
        "btn_custom": "✏️ 自定义",
        "btn_speed": "⚡ 测速",
        "speed_running": "⏱ 测速中，稍等几秒…",
        "speed_busy": "⏳ 刚测过，过几秒再点",
        "btn_board": "🏆 盈亏榜",
        "board_off": "网页盈亏看板没有开（BOARD_ENABLED=false）。",
        "board_no_url": "（看板网页还没有公网地址：Railway → 服务 → Settings → Networking → Generate Domain；或者设 BOARD_PUBLIC_URL）",
        "board_login": "🔐 <a href=\"{url}\">登录网页看板</a>（盈亏榜、胜率、异常地址、市场分析）\n<i>链接 15 分钟内有效，只给你自己用，别转发。登录一次长期有效，以后直接打开 {home} 就行。</i>",
        "board_password": "🔐 网页看板：{home}\n<i>用 Railway 变量 BOARD_PASSWORD 里设的密码登录，登录一次长期有效。</i>",
        "board_login_dm": "<i>网页看板只对管理员开放，登录链接只在私聊里发：私聊我发 /board。</i>",
        # 地址别名会显示在主频道的告警卡片上，只让管理员改（见 _handle_label）
        "label_admin_only_fmt": "⛔ 地址别名会显示在所有人的告警卡片上，仅管理员可改。当前 user_id=<code>{user_id}</code>。",
        "label_full_fmt": "❌ 别名表已满（上限 {max} 条）。先用 <code>/unlabel 0x地址</code> 删掉不用的再加。",
        "board_need_admins": "<i>网页看板只对管理员开放，两种开法任选：在 Railway 变量里设 BOARD_PASSWORD（至少 8 位），直接打开看板网址输密码；或者设 ALLOWED_USER_IDS（管理员的 Telegram 数字 ID，逗号分隔），再私聊我发 /board 拿登录链接。</i>",
        "test_caption": "🧪 <b>测试推送</b>（不是真实成交）",
        "card_delay_fmt": "延迟 {n}s",
        "card_anon_wallet": "匿名钱包",
        "split_order_fmt": "🧩 整单拆成 {n} 笔成交，最大一笔 {largest}",
        "count_signer_fmt": "👤 钱包出现次数：近 {window} {n} 次",
        "count_market_fmt": "📊 市场大额次数：近 {window} {n} 笔",
        "window_1h": "1H",
        "summary_title": "📊 <b>Predict Whale 摘要</b>",
        "summary_period_fmt": "过去 {label}：",
        "summary_total_count": "总大单",
        "summary_total_value": "总成交额",
        "summary_max_trade": "最大单",
        "summary_top_markets": "最活跃市场",
        "summary_none_fmt": "过去 {label}没有大单",
        "summary_off": "自动摘要已关闭（间隔 = 0），仍可 /summary 手动查",
        "summary_set_ok_fmt": "摘要间隔已设为 <b>{label}</b>",
        "summary_set_off": "已关闭自动摘要（仍可 /summary 手动查）",
        "summary_set_help": (
            "用法：<code>/set_summary 60</code>（分钟）或 <code>/set_summary 0</code> 关闭。\n"
            "支持 <code>/set_summary 30s</code> / <code>/set_summary 2h</code>。"
        ),
        "summary_set_invalid": "❌ 无效时长。1m–24h，或 0 关闭。",
        "shares_unit": "笔",
        "stopped": "🛑 <b>Predict 大额监控已停止</b>",
        "help_text": (
            "🐋 <b>Predict Whale Bot</b>\n"
            "盯 predict.fun 大单成交，超过你设的阈值就推给你；拆成很多笔成交的单，合起来过了也推。\n\n"
            "👉 <b>直接点 /menu 就够了</b>，里面能改阈值、汇总频率、语言、暂停。\n\n"
            "<b>常用</b>\n"
            "<code>/menu</code>  打开主菜单\n"
            "<code>/summary</code>  立刻看一次摘要\n"
            "<code>/speed</code>  测速：成交到推送各环节花多久\n"
            "<code>/board</code>  今日盈亏榜（胜率、市场类型；附网页看板链接）\n"
            "<code>/pause</code> · <code>/resume</code>  暂停 / 恢复推送\n"
            "<code>/lang zh|en</code>  中英切换\n"
            "<code>/unsubscribe</code>  退订私聊\n\n"
            "<b>进阶</b>\n"
            "<code>/set_match 100</code>  直接改阈值（USDT；私聊只改你自己）\n"
            "<code>/blocked</code>  屏蔽的市场列表（卡片上点「🚫 屏蔽该市场」加入）\n"
            "<code>/label 0x… 别名</code> · <code>/labels</code> · <code>/unlabel 0x…</code>  地址别名（改动仅 admin）\n"
            "<code>/whoami</code>  看自己的 user_id 与当前设置\n"
            "<code>/subscribers</code>  订阅者列表（admin）\n\n"
            "<i>私聊里改的都是你自己的，互不影响；主告警频道仅管理员可改全局设置。</i>\n\n"
            "🔔 想要每个订单都提醒？→ <a href=\"https://t.me/predictfun007_bot\">@predictfun007_bot</a>"
        ),
    },
    "en": {
        "whale_title": "🐳 <b>Whale Alert</b>",
        "made_trade": "made a trade:",
        "buy": "BUY",
        "sell": "SELL",
        "trade": "TRADE",
        "shares": "shares",
        "view_market": "📊 Market",
        "view_wallet": "👤 Wallet",
        "view_tx": "🔗 Tx Hash",
        "btn_block_market": "🚫 Mute market",
        "btn_unblock_market": "✅ Unmute",
        "btn_blocked_list": "🚫 Muted",
        "blocked_title": "🚫 <b>Muted markets</b>",
        "blocked_empty": "(No muted markets — tap “🚫 Mute market” on any whale card)",
        "blocked_hint": "Big trades from these markets won't be sent to you. Tap to unmute:",
        "btn_blocked_clear": "🗑 Clear all",
        "blocked_ack_on": "🚫 Muted — no more alerts for this market",
        "blocked_ack_off": "✅ Unmuted this market",
        "blocked_cleared": "✅ Muted list cleared",
        "anon_wallet": "Anon wallet",
        "match_started": "✅ <b>Predict match monitor started</b>",
        "threshold": "Threshold",
        "interval": "Check interval",
        "open_menu_hint": "Tap “Menu” or send /menu to change thresholds",
        "menu_title": "🐋 <b>Predict Whale Bot</b>",
        "match_short": "Match threshold",
        "lang_zh": "中文",
        "lang_en": "EN",
        "lang_switched": "Switched to English",
        "btn_lang_switch": "🌐 中",
        "btn_refresh": "🔄",
        "btn_summary": "📊 Summary",
        "btn_pause": "⏸ Pause",
        "btn_resume": "▶️ Resume",
        "btn_dfreq": "⏱ Digest freq",
        "btn_dfreq_back": "◀️ Back",
        "btn_dfreq_off": "Off",
        "btn_dfreq_30m": "30 min",
        "btn_dfreq_1h": "1 hour",
        "btn_dfreq_3h": "3 hours",
        "btn_dfreq_6h": "6 hours",
        "btn_dfreq_12h": "12 hours",
        "btn_dfreq_24h": "24 hours",
        "dfreq_title": "⏱ <b>Digest frequency</b>",
        "dfreq_hint": "How often should I roll up the big trades in that window into one digest?",
        "dfreq_current_fmt": "Current: <b>{label}</b>",
        "dfreq_off_label": "Off",
        "dfreq_set_ok_fmt": "✅ Digest will arrive every <b>{label}</b>",
        "dfreq_set_off_ok": "✅ Auto-digest off (you can still tap 📊 Summary anytime)",
        "dfreq_short": "Digest freq",
        "btn_test": "🧪 Test",
        "btn_order_alerts": "🔔 Per-trade alerts → @predictfun007_bot",
        "btn_name_display_name": "👤 Name",
        "btn_name_display_addr": "🆔 Address",
        "btn_custom": "✏️ Custom",
        "btn_speed": "⚡ Speed",
        "speed_running": "⏱ Measuring, give it a few seconds…",
        "speed_busy": "⏳ Just measured — try again in a few seconds",
        "btn_board": "🏆 PnL board",
        "board_off": "The web PnL board is turned off (BOARD_ENABLED=false).",
        "board_no_url": "(The board has no public address yet: Railway → service → Settings → Networking → Generate Domain, or set BOARD_PUBLIC_URL)",
        "board_login": "🔐 <a href=\"{url}\">Log in to the web board</a> (PnL, win rate, unusual wallets, market analysis)\n<i>The link works for 15 minutes and is for you only — don't forward it. You stay logged in; afterwards just open {home}.</i>",
        "board_password": "🔐 Web board: {home}\n<i>Log in with the password set in the BOARD_PASSWORD variable on Railway; you stay logged in.</i>",
        "board_login_dm": "<i>The web board is admin-only and login links are sent in private chat only: DM me /board.</i>",
        "label_admin_only_fmt": "⛔ Wallet labels show up on everyone's alert cards, so only admins can change them. Your user_id=<code>{user_id}</code>.",
        "label_full_fmt": "❌ The label table is full ({max} max). Remove unused ones with <code>/unlabel 0x…</code> first.",
        "board_need_admins": "<i>The web board is admin-only. Either set BOARD_PASSWORD in Railway (8+ characters) and open the board's address to log in with it, or set ALLOWED_USER_IDS (admins' numeric Telegram IDs, comma-separated) and DM me /board for a login link.</i>",
        "test_caption": "🧪 <b>Test alert</b> (not a real trade)",
        "card_delay_fmt": "delay {n}s",
        "card_anon_wallet": "Anon wallet",
        "split_order_fmt": "🧩 One order filled in {n} trades, largest {largest}",
        "count_signer_fmt": "👤 Wallet hits last {window}: {n}",
        "count_market_fmt": "📊 Market hits last {window}: {n}",
        "window_1h": "1H",
        "summary_title": "📊 <b>Predict Whale Summary</b>",
        "summary_period_fmt": "Past {label}:",
        "summary_total_count": "Total trades",
        "summary_total_value": "Total volume",
        "summary_max_trade": "Largest",
        "summary_top_markets": "Top markets",
        "summary_none_fmt": "No large trades in the past {label}",
        "summary_off": "Auto-summary off (interval=0), use /summary on demand",
        "summary_set_ok_fmt": "Summary interval set to <b>{label}</b>",
        "summary_set_off": "Auto-summary off (use /summary on demand)",
        "summary_set_help": (
            "Usage: <code>/set_summary 60</code> (minutes) or <code>/set_summary 0</code> to disable.\n"
            "Also accepts <code>/set_summary 30s</code> / <code>/set_summary 2h</code>."
        ),
        "summary_set_invalid": "❌ Invalid duration. Range 1m–24h, or 0 to disable.",
        "shares_unit": "trades",
        "stopped": "🛑 <b>Predict whale-bot stopped</b>",
        "help_text": (
            "🐋 <b>Predict Whale Bot</b>\n"
            "Watches large trades on predict.fun and pings you when they cross your threshold;"
            " an order filled in many small trades is added up.\n\n"
            "👉 <b>Just tap /menu</b> — it covers threshold, digest freq, language, pause.\n\n"
            "<b>Common</b>\n"
            "<code>/menu</code>  open main menu\n"
            "<code>/summary</code>  one-shot summary right now\n"
            "<code>/speed</code>  speed test: where the delay goes\n"
            "<code>/board</code>  today's PnL leaderboard (win rate, market types; links the web board)\n"
            "<code>/pause</code> · <code>/resume</code>  stop / start alerts\n"
            "<code>/lang zh|en</code>  switch language\n"
            "<code>/unsubscribe</code>  stop DM alerts\n\n"
            "<b>Advanced</b>\n"
            "<code>/set_match 100</code>  set threshold directly (USDT; DM = your own)\n"
            "<code>/blocked</code>  muted markets (tap “🚫 Mute market” on a card to add)\n"
            "<code>/label 0x… name</code> · <code>/labels</code> · <code>/unlabel 0x…</code>  wallet labels (changes: admin)\n"
            "<code>/whoami</code>  show your user_id and current settings\n"
            "<code>/subscribers</code>  subscriber list (admin)\n\n"
            "<i>DMs only touch your own subscription; the main alert chat is admin-only for global controls.</i>\n\n"
            "🔔 Want a ping on every trade? → <a href=\"https://t.me/predictfun007_bot\">@predictfun007_bot</a>"
        ),
    },
}


def tr(lang: str, key: str) -> str:
    """按语言代码查翻译。lang 不在表里则回退中文。"""
    table = TRANSLATIONS.get(lang) or TRANSLATIONS["zh"]
    return table.get(key) or TRANSLATIONS["zh"].get(key) or key


def t(state: "RuntimeState", key: str) -> str:
    """运行期翻译查找，用 state.lang（主频道 / 全局语言）。"""
    return tr(state.lang, key)


def chunk_html_safely(text: str, limit: int = 3900) -> List[str]:
    """
    按行切块，不会随便切断 HTML 标签或多字节字符。
    极端情况下单行超过 limit，才会硬切；正常的告警每行都很短，不会触发。
    """
    if not text:
        return []
    if len(text) <= limit:
        return [text]

    chunks: List[str] = []
    current: List[str] = []
    size = 0

    for line in text.splitlines(keepends=True):
        # 超长单行：硬切（罕见；正常 alert 行都 < 200 字符）
        while len(line) > limit:
            if current:
                chunks.append("".join(current))
                current = []
                size = 0
            chunks.append(line[:limit])
            line = line[limit:]

        if size + len(line) > limit and current:
            chunks.append("".join(current))
            current = []
            size = 0

        current.append(line)
        size += len(line)

    if current:
        chunks.append("".join(current))

    return chunks


# ---------- Telegram 限速 ----------
# Telegram 对一个 bot 的全局上限约 30 条/秒（官方 FAQ），超了就整批 429。留点余量取 25 条/秒，
# 允许攒 5 个令牌的小突发（一单大单扇出给几个订阅者时不用排队）。sendMessage / edit / answer 都过这个桶。
TG_GLOBAL_RATE_PER_SEC = 25.0
TG_GLOBAL_BURST = 5
# 单个 chat 的节奏（官方 FAQ）：群 / 频道每分钟不超过 20 条；私聊别超过约 1 条/秒（短突发可以）。
# 用滑动窗口计数（条数, 窗口秒数）：窗口内发满了就等最早那条滑出去，而不是等 Telegram 回 429
# 再被罚几十秒。
TG_GROUP_WINDOW = (20, 60.0)
TG_PRIVATE_WINDOW = (5, 5.0)
# 群 / 频道那 20 条里给命令应答留几条：有人在这个群里操作 bot 的那一阵，告警最多用到 20 - 这个数。
# 不留的话，告警把窗口占满以后，群里发 /menu、/pause 的应答要等窗口滑出去（最长 60 秒），超过交互应答
# 肯等的 8 秒就直接放弃——正好是告警刷屏、最需要调阈值的时候，bot 像死了一样。
# 只在最近 TG_REPLY_RESERVE_HOLD_SEC 秒内给这个群回过命令 / 按钮时才留：没人操作的群和只发不收的频道，
# 告警照旧用满 20 条（按 24 小时真实成交模拟，一直留 2 条的话 $1000 阈值下告警 p99 要从 2 秒变成 10 秒）。
# 私聊的窗口只有 5 秒，等得起，不用留。
TG_GROUP_REPLY_RESERVE = 2
TG_REPLY_RESERVE_HOLD_SEC = 600.0
# 告警遇到 429 / 限速排队时，最多累计等这么久（秒）才丢弃。429 不再算进重试次数里——
# 以前 429 也占 5 次重试，订阅者一多、一次大单扇出就会把部分告警永久丢掉。
TG_ALERT_MAX_WAIT_SEC = 120.0
# 命令应答 / 按钮回调最多等这么久（秒）：再久用户早就不等了，接着等还会把这个 chat
# 后面的命令一起拖住。超过就直接放弃这条回复（快速失败）。
TG_INTERACTIVE_MAX_WAIT_SEC = 8.0
# 请求确定没发出去（连接失败）/ Telegram 回 5xx 时，隔多久再试：1、2、4 秒，之后每次最多隔这么久。
# 不限次数，只看这条消息肯等多久（告警 TG_ALERT_MAX_WAIT_SEC，命令应答 TG_INTERACTIVE_MAX_WAIT_SEC）。
# 以前最多试 5 次，约 15 秒就放弃：Telegram 断 60 秒，这期间的告警就永久丢了一大半。
TG_RETRY_MAX_DELAY_SEC = 5.0
# 命令处理（每条 update 一个后台任务）最多同时在途多少个；超了长轮询先缓一缓再拉新的。
UPDATE_MAX_IN_FLIGHT = 200
# 退出时给正在处理的命令留多久做完（秒），之后取消。
UPDATE_SHUTDOWN_GRACE_SEC = 2.0

# 当前这次发送最多肯等多久（秒）。默认按告警算；TelegramBot 处理每条 update 的任务里会设成
# TG_INTERACTIVE_MAX_WAIT_SEC —— 这样几十处命令应答的 tg.send(...) 不用逐个传参。上下文变量
# 只在那个任务（及它派生的任务）里生效；告警出站队列 _drain_chat 显式传 max_wait，不受影响。
_TG_MAX_WAIT: "contextvars.ContextVar[float]" = contextvars.ContextVar(
    "tg_max_wait", default=TG_ALERT_MAX_WAIT_SEC,
)
# 现在是不是在处理某个人发来的命令 / 按钮（同样由 TelegramBot 处理 update 的任务设）。在这种上下文里
# 往群里回消息，说明有人正在这个群里操作 bot：之后一阵告警给应答留出名额，见 TG_GROUP_REPLY_RESERVE。
_TG_REPLYING: "contextvars.ContextVar[bool]" = contextvars.ContextVar("tg_replying", default=False)

# 这些异常说明请求肯定没送到 Telegram（连接没建起来 / 连接池排队超时 / 请求体没写完），
# 重发不会造成重复消息。
_TG_NOT_SENT_ERRORS: Tuple[type, ...] = (
    httpx.ConnectError, httpx.ConnectTimeout, httpx.PoolTimeout,
    httpx.WriteError, httpx.WriteTimeout,
)


def _tg_retry_after(resp: httpx.Response) -> float:
    """从 429 应答里取 retry_after（秒）；取不到按 1 秒。"""
    try:
        return max(0.0, float(resp.json().get("parameters", {}).get("retry_after", 1)))
    except Exception:
        return 1.0


def _tg_error_text(resp: httpx.Response) -> str:
    """Telegram 错误应答里的那句说明（"Forbidden: bot was kicked from the group chat"）；取不到就给状态码。"""
    try:
        return str(resp.json().get("description") or "") or f"HTTP {resp.status_code}"
    except Exception:
        return f"HTTP {resp.status_code}"


async def _acquire_within(lock: asyncio.Lock, timeout: float) -> bool:
    """在 timeout 秒内拿到锁返回 True，否则 False。锁空闲时直接拿（不经过 wait_for）。"""
    if not lock.locked():
        await lock.acquire()
        return True
    if timeout <= 0:
        return False
    try:
        await asyncio.wait_for(lock.acquire(), timeout=timeout)
    except asyncio.TimeoutError:
        return False
    return True


class _TokenBucket:
    """令牌桶（只在事件循环线程里用，不需要锁）。reserve 预占一个令牌并返回要等多久；
    令牌可以透支成负数，后来的排在后面等，先到先得。"""

    def __init__(self, rate: float, burst: float) -> None:
        self.rate = float(rate)
        self.burst = float(burst)
        self.tokens = float(burst)
        self.updated = time.monotonic()

    def reserve(self, max_wait: Optional[float] = None) -> Optional[float]:
        """预占一个令牌，返回要等的秒数；要等的超过 max_wait 就不占、返回 None。"""
        now = time.monotonic()
        self.tokens = min(self.burst, self.tokens + (now - self.updated) * self.rate)
        self.updated = now
        wait = 0.0 if self.tokens >= 1 else (1 - self.tokens) / self.rate
        if max_wait is not None and wait > max_wait:
            return None
        self.tokens -= 1
        return wait

    async def acquire(self, max_wait: Optional[float] = None) -> bool:
        wait = self.reserve(max_wait)
        if wait is None:
            return False
        if wait > 0:
            await asyncio.sleep(wait)
        return True


class _ChatPacer:
    """单个 chat 的发送节奏：window 秒内最多 limit 条，外加 429 要求的冷却时刻。
    reserve_until 之前，告警只能用到 limit - reserve 条，剩下的留给命令应答（见 TG_GROUP_REPLY_RESERVE）。
    都在事件循环线程里读写，方法里没有 await，不需要自己的锁。"""

    __slots__ = ("limit", "window", "reserve", "reserve_until", "sent", "retry_until")

    def __init__(self, limit: int, window: float, reserve: int = 0) -> None:
        self.limit = limit
        self.window = window
        self.reserve = max(0, min(reserve, limit - 1))
        self.reserve_until = 0.0
        self.sent: Deque[float] = deque()
        self.retry_until = 0.0

    def wait_needed(self, now: float, alert: bool = False) -> float:
        while self.sent and now - self.sent[0] >= self.window:
            self.sent.popleft()
        wait = max(0.0, self.retry_until - now)
        limit = self.limit - self.reserve if alert and now < self.reserve_until else self.limit
        if len(self.sent) >= limit:
            # 等到窗口里只剩 limit - 1 条：从旧到新第 len - limit 条（从 0 数）滑出去的那一刻
            wait = max(wait, self.sent[len(self.sent) - limit] + self.window - now)
        return wait

    def note_sent(self, now: float) -> None:
        self.sent.append(now)


class Telegram:
    # 每个 chat 最多积压多少条待发告警。超了丢最旧的：告警讲究实时，一个 chat 被
    # Telegram 限流（群/频道 20 条/分钟）堵住时，与其把几分钟前的旧单排队发完，
    # 不如保证轮到它时发出去的是最新的。30 条 ≈ 群聊限速下 90 秒的量；私聊每秒能发 1 条，
    # 同样按 90 秒算（只给 30 条的话，停机补单 / Telegram 断线恢复时攒下的一批会被挤掉）。
    OUTBOX_MAX_PENDING = 30
    OUTBOX_MAX_PENDING_PRIVATE = 90

    def __init__(
        self, cfg: Config, client: httpx.AsyncClient, perf: Optional[SpeedStats] = None,
    ) -> None:
        self.cfg = cfg
        self.client = client
        self.perf = perf if perf is not None else SpeedStats()
        self.base = f"https://api.telegram.org/bot{cfg.tg_bot_token}"
        # 按 chat 一把锁：同一 chat 内串行（保消息顺序、共享限流退避），
        # 不同 chat 之间可以真正并行。
        self._chat_locks: Dict[str, asyncio.Lock] = {}
        # 全局令牌桶（所有 chat 共用）+ 每个 chat 自己的节奏（见 _ChatPacer）。
        self._global_bucket = _TokenBucket(TG_GLOBAL_RATE_PER_SEC, TG_GLOBAL_BURST)
        self._pacers: Dict[str, _ChatPacer] = {}
        # 告警出站队列（见 enqueue）：chat → 待发的 (text, reply_markup, silent, trace)，
        # 每个有积压的 chat 一个后台 worker 按顺序发。
        self._outbox: Dict[
            str, Deque[Tuple[str, Optional[Dict[str, Any]], bool, Optional[AlertTrace]]]
        ] = {}
        self._outbox_workers: Dict[str, "asyncio.Task[None]"] = {}
        self._outbox_dropped: Dict[str, int] = {}
        # Telegram 明确表示"这个 chat 再也发不进去"（403 / chat not found）时回调，
        # 参数 (chat_id, 错误描述)。main() 里接到 RuntimeState.mark_unreachable。
        self.on_chat_unreachable: Optional[Callable[[str, str], None]] = None

    def _lock_for(self, chat_id: str) -> asyncio.Lock:
        lock = self._chat_locks.get(chat_id)
        if lock is None:
            lock = self._chat_locks[chat_id] = asyncio.Lock()
        return lock

    def _pacer_for(self, chat_id: str) -> _ChatPacer:
        pacer = self._pacers.get(chat_id)
        if pacer is None:
            # 正数 id = 和用户的私聊；负数（群 / 超级群 / 频道）和 @频道名 按群的限速走
            private = chat_id.isdigit()
            limit, window = TG_PRIVATE_WINDOW if private else TG_GROUP_WINDOW
            pacer = self._pacers[chat_id] = _ChatPacer(limit, window, 0 if private else TG_GROUP_REPLY_RESERVE)
        return pacer

    # ---------- 告警出站队列 ----------

    def enqueue(
        self,
        text: str,
        *,
        silent: bool = False,
        reply_markup: Optional[Dict[str, Any]] = None,
        chat_id: Optional[Any] = None,
        trace: Optional[AlertTrace] = None,
    ) -> None:
        """告警专用的"发了就走"：入队立即返回，由该 chat 自己的后台 worker 顺序发送。

        监控循环不再等 Telegram 的应答，所以：
        - 一个 chat 被限流（429 要等几十秒）或网络慢，只堵它自己的队列，
          不会拖住主频道、其它订阅者和下一轮轮询；
        - 同一 chat 内仍然严格按入队顺序发（worker 串行，且和 send() 共用 chat 锁）。
        命令应答这类需要 message_id / 需要"发完再继续"的场景继续用 send()。
        trace：这条告警的计时记录，发完（或被丢弃）时回填结果，给 /speed 用。
        """
        target = str(chat_id) if chat_id is not None else self.cfg.tg_chat_id
        queue = self._outbox.get(target)
        if queue is None:
            queue = self._outbox[target] = deque()
        queue.append((text, reply_markup, silent, trace))
        cap = self.OUTBOX_MAX_PENDING_PRIVATE if target.isdigit() else self.OUTBOX_MAX_PENDING
        if len(queue) > cap:
            dropped_trace = queue.popleft()[3]
            if dropped_trace is not None:
                dropped_trace.note_result(False)
                if target == self.cfg.tg_chat_id:
                    self.perf.health.note_lost()
            dropped = self._outbox_dropped.get(target, 0) + 1
            self._outbox_dropped[target] = dropped
            # 1、2、4、8… 次时各提醒一次，持续拥堵也不会刷屏
            if dropped & (dropped - 1) == 0:
                LOG.warning(
                    "[outbox] chat %s 积压超过 %d 条（多半被 Telegram 限流，或者连不上 Telegram），"
                    "已丢弃最旧的告警，累计丢弃 %d 条",
                    target, cap, dropped,
                )
        if target not in self._outbox_workers:
            self._outbox_workers[target] = asyncio.create_task(self._drain_chat(target))

    async def _drain_chat(self, target: str) -> None:
        """把某个 chat 的出站队列按顺序发完就退出；之后再有新告警会重新起一个。"""
        queue = self._outbox[target]
        try:
            while queue:
                text, reply_markup, silent, trace = queue.popleft()
                began = time.monotonic()
                message_id: Optional[int] = None
                try:
                    # 显式按告警的等待上限发：worker 可能是在命令处理的上下文里被拉起来的，
                    # 不能继承那边"交互应答 8 秒就放弃"的设定。alert=True：等限速节奏时不占 chat 锁，
                    # 群里有人操作 bot 时给应答留名额（见 send）
                    message_id = await self.send(
                        text, silent=silent, reply_markup=reply_markup, chat_id=target,
                        max_wait=TG_ALERT_MAX_WAIT_SEC, alert=True,
                    )
                except Exception:
                    LOG.exception("[outbox] 发给 chat %s 异常（已跳过这条）", target)
                else:
                    if message_id is None:
                        LOG.warning("[outbox] 发给 chat %s 失败（原因见上一条日志）", target)
                if trace is not None:
                    trace.note_result(message_id is not None)
                    if message_id is None and target == self.cfg.tg_chat_id:
                        self.perf.health.note_unsent(began)
        finally:
            # 从"队列空了"到这里之间没有 await，enqueue 不会插进来，不会漏起 worker
            self._outbox_workers.pop(target, None)
            if not queue:
                self._outbox.pop(target, None)

    def pending_alerts(self) -> int:
        """还没发出去的告警条数（排队中的，不含正在发的那条）。"""
        return sum(len(q) for q in self._outbox.values())

    async def flush(self, timeout: float) -> None:
        """退出前把出站队列尽量发完；超时就放弃剩下的（只记日志）。"""
        workers = list(self._outbox_workers.values())
        if not workers:
            return
        _, still_running = await asyncio.wait(workers, timeout=timeout)
        if still_running:
            left = self.pending_alerts()
            for task in still_running:
                task.cancel()
            await asyncio.gather(*still_running, return_exceptions=True)
            LOG.warning(
                "[outbox] 退出时 %d 个 chat 的告警没发完（约 %d 条排队中），已放弃",
                len(still_running), left,
            )

    async def send(
        self,
        text: str,
        *,
        silent: bool = False,
        reply_markup: Optional[Dict[str, Any]] = None,
        chat_id: Optional[Any] = None,
        max_wait: Optional[float] = None,
        alert: bool = False,
    ) -> Optional[int]:
        """
        发消息。chat_id 可选；不传 → 默认主告警频道（cfg.tg_chat_id）。
        命令应答场景里传入消息源 chat_id，让 bot 在私聊/群里就地回复。
        alert=True（告警出站队列）：这个群里刚有人操作过 bot 的话，要给命令应答留出名额，
        见 TG_GROUP_REPLY_RESERVE。
        max_wait：这次发送最多肯等多久（秒）——排队拿 chat 锁、限速节奏、429 冷却、网络重试的
        退避都算在里面。不传 → 取上下文默认值（告警 TG_ALERT_MAX_WAIT_SEC；命令应答
        TG_INTERACTIVE_MAX_WAIT_SEC，见 _TG_MAX_WAIT）。等不起就放弃这条、返回 None。
        """
        chunks = chunk_html_safely(text, 3900) or [text]
        last_message_id: Optional[int] = None
        target_chat = str(chat_id) if chat_id is not None else self.cfg.tg_chat_id
        budget = _TG_MAX_WAIT.get() if max_wait is None else max_wait
        deadline = time.monotonic() + max(0.0, budget)
        if not alert and _TG_REPLYING.get():
            # 有人在这个 chat 里操作 bot：从现在起一阵，告警给后面的应答留名额（排在锁前面就记，
            # 正在等节奏的告警醒来时就会让开）
            self._pacer_for(target_chat).reserve_until = time.monotonic() + TG_REPLY_RESERVE_HOLD_SEC

        # 同一 chat 串行发送（保顺序 + 避免对单 chat 并发触发 Telegram 限流）。
        # 锁只按 chat 分，等它只会拖住同一个 chat 的消息；拿锁也受 deadline 约束。
        lock = self._lock_for(target_chat)
        pacer = self._pacer_for(target_chat)
        while True:
            if alert:
                # 告警：这个 chat 的限速节奏 / 429 冷却在锁外面等。_send_one 是拿着锁等的，告警一等
                # 几十秒，同一个 chat 里的命令应答连锁都排不到（8 秒就放弃），留的名额也用不上。
                # 等不起的（超出这条告警肯等的时间）不在这儿等，交给 _send_one 按原样记日志、放弃。
                while True:
                    now = time.monotonic()
                    wait = pacer.wait_needed(now, True)
                    if wait <= 0 or now + wait > deadline:
                        break
                    await asyncio.sleep(wait)
            if not await _acquire_within(lock, deadline - time.monotonic()):
                LOG.warning(
                    "Telegram chat %s 前面的消息还在排队 / 限流冷却，等了 %.0fs 仍没轮到，放弃这条",
                    target_chat, budget,
                )
                return None
            if alert:
                # 等锁的工夫名额可能被别的消息用掉了，或者有人开始操作 bot（要留名额了）：
                # 放开锁回去等，别拿着锁睡
                now = time.monotonic()
                wait = pacer.wait_needed(now, True)
                if wait > 0 and now + wait <= deadline:
                    lock.release()
                    continue
            break
        try:
            for idx, chunk in enumerate(chunks):
                # 只在同一条消息的分片之间稍等，保证分片顺序；单片消息（绝大多数告警）
                # 发完立刻返回，不再白等 50ms。
                if idx:
                    await asyncio.sleep(0.05)
                # markup 只附在最后一片，否则按钮会被前面的分片覆盖。
                markup = reply_markup if idx == len(chunks) - 1 else None
                last_message_id = await self._send_one(
                    chunk, silent=silent, reply_markup=markup, chat_id=target_chat,
                    deadline=deadline, alert=alert,
                )
        finally:
            lock.release()

        return last_message_id

    async def _send_one(
        self,
        text: str,
        *,
        silent: bool,
        reply_markup: Optional[Dict[str, Any]] = None,
        chat_id: Optional[str] = None,
        deadline: Optional[float] = None,
        alert: bool = False,
    ) -> Optional[int]:
        """发一片消息（调用方已持有该 chat 的锁）。

        重试规则：
        - 429：按 retry_after 冷却后重发，不计入重试次数；只看总等待有没有超出 deadline。
        - 确定没送出去的网络错误（_TG_NOT_SENT_ERRORS）和 5xx：隔几秒重试，同样只看 deadline。
        - 请求已经发出、但应答没回来（读超时 / 外层总时限到点）：Telegram 很可能已经收到，
          只记日志、不重发，免得同一条告警推两遍。
        - 连接被对端直接断掉、一个字节应答都没有（RemoteProtocolError / ReadError）：最常见的是
          复用了一条已被服务器关掉的长连接，请求多半没到 Telegram 的业务层 —— 重发一次，
          偶尔重复一条好过把告警弄丢；第二次再这样就放弃。
        """
        if deadline is None:
            deadline = time.monotonic() + _TG_MAX_WAIT.get()
        payload: Dict[str, Any] = {
            "chat_id": chat_id or self.cfg.tg_chat_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
            "disable_notification": silent,
        }
        if reply_markup is not None:
            payload["reply_markup"] = json.dumps(reply_markup)
        target = str(payload["chat_id"])
        pacer = self._pacer_for(target)

        attempts = 0  # 连接失败 / 5xx 的次数；429 和限速排队不计
        first_try = time.monotonic()
        dropped_conn_retried = False

        def failed(zh: str, en: str) -> None:
            if target == self.cfg.tg_chat_id:
                self.perf.health.send_error = (zh, en)

        while True:
            # 1) 这个 chat 自己的节奏 + 上一次 429 要求的冷却
            wait = pacer.wait_needed(time.monotonic(), alert)
            if wait > 0:
                if time.monotonic() + wait > deadline:
                    LOG.warning(
                        "Telegram chat %s 还要冷却 %.1fs（限速 / 429），超出这条消息肯等的时间，放弃",
                        target, wait,
                    )
                    return None
                await asyncio.sleep(wait)
            # 2) 全局令牌桶
            if not await self._global_bucket.acquire(max(0.0, deadline - time.monotonic())):
                LOG.warning("Telegram 全局限速排队太久，放弃发给 chat %s 的这条消息", target)
                return None

            started = time.monotonic()
            pacer.note_sent(started)
            try:
                # 外面再套一层总时限：HTTP/2 下这个请求和 getUpdates 长轮询共用一条连接，
                # 读超时按"当时正在读连接的那个请求"的算（长轮询是 35s），光靠这个请求
                # 自己的超时，卡住时能挂上半分钟。
                resp = await asyncio.wait_for(
                    self.client.post(f"{self.base}/sendMessage", json=payload),
                    timeout=self.cfg.request_timeout_sec + 3,
                )
            except _TG_NOT_SENT_ERRORS as exc:
                failed(f"网络异常 {type(exc).__name__}", f"network error {type(exc).__name__}")
                attempts += 1
                if attempts & (attempts - 1) == 0:  # 1、2、4、8… 次时各记一行，断得久也不刷屏
                    LOG.warning("Telegram sendMessage 连接失败（请求没发出去，第 %d 次）: %r", attempts, exc)
                if not await self._backoff(attempts, deadline):
                    break
                continue
            except (httpx.RemoteProtocolError, httpx.ReadError) as exc:
                failed(f"网络异常 {type(exc).__name__}", f"network error {type(exc).__name__}")
                if dropped_conn_retried:
                    LOG.warning("Telegram sendMessage 连接又被断开，放弃这条（避免重复推送）: %r", exc)
                    return None
                dropped_conn_retried = True
                LOG.warning("Telegram sendMessage 连接被断开、没有应答，重发一次: %r", exc)
                continue
            except Exception as exc:
                failed(f"应答超时 {type(exc).__name__}", f"no answer {type(exc).__name__}")
                # ReadTimeout / 外层 wait_for 到点 等：请求可能已经送达，重发会重复推送
                LOG.warning(
                    "Telegram sendMessage 应答超时 / 异常，请求可能已送达，为免重复不重发: %r", exc,
                )
                return None
            if resp.status_code == 200:
                now = time.monotonic()
                self.perf.tg_rtt.append((now, now - started))
                self.perf.tg_http = resp.http_version
                self.perf.health.note_tg_ok(to_main=target == self.cfg.tg_chat_id)

            if resp.status_code == 429:
                retry_after = _tg_retry_after(resp)
                failed(f"被 Telegram 限速 {span_text(retry_after)}", f"rate limited by Telegram for {span_text(retry_after, 'en')}")
                pacer.retry_until = max(pacer.retry_until, time.monotonic() + retry_after + 0.5)
                remaining = deadline - time.monotonic()
                if retry_after + 0.5 > remaining:
                    LOG.warning(
                        "Telegram 429 限流 chat=%s，要等 %.1fs，超出这条消息肯等的时间（还剩 %.1fs），放弃",
                        target, retry_after, max(0.0, remaining),
                    )
                    return None
                LOG.warning("Telegram 429 限流 chat=%s，等待 %.1fs（不计入重试次数）", target, retry_after)
                continue  # 回到循环开头，由 pacer.retry_until 负责等

            if 500 <= resp.status_code < 600:
                failed(f"HTTP {resp.status_code}", f"HTTP {resp.status_code}")
                attempts += 1
                if attempts & (attempts - 1) == 0:
                    LOG.warning("Telegram sendMessage 返回 %s，稍后重试（第 %d 次）", resp.status_code, attempts)
                if not await self._backoff(attempts, deadline):
                    break
                continue

            if resp.status_code >= 400:
                body = resp.text[:500]
                # 400 + "can't parse entities" 通常是消息里 HTML 标签或实体被误切。
                # 退一步用纯文本（去掉所有标签）再发一次，确保信息能落地。
                if (
                    resp.status_code == 400
                    and "parse" in body.lower()
                    and payload.get("parse_mode")
                ):
                    LOG.warning("Telegram HTML 解析失败，回退纯文本: %s", body)
                    return await self._send_plain_fallback(payload, deadline)

                # 403（被拉黑 / 用户注销 / bot 被踢）和 "chat not found" 是对方那边的
                # 永久状态，重试、下一条再发都只会得到同样的结果。告诉上层别再往这发了。
                if resp.status_code == 403 or (
                    resp.status_code == 400 and "chat not found" in body.lower()
                ):
                    LOG.warning(
                        "Telegram 拒收 chat=%s: %s %s", payload["chat_id"], resp.status_code, body,
                    )
                    if target == self.cfg.tg_chat_id:
                        self.perf.health.note_chat_rejected(_tg_error_text(resp), permanent=True)
                    if self.on_chat_unreachable is not None:
                        try:
                            self.on_chat_unreachable(str(payload["chat_id"]), body)
                        except Exception:
                            LOG.exception("on_chat_unreachable 回调异常（忽略）")
                    return None

                # 4xx 一般是请求本身的问题（比如格式错误），重试也修不了。
                failed(_tg_error_text(resp), _tg_error_text(resp))
                LOG.error("Telegram sendMessage 失败: %s %s", resp.status_code, body)
                if target == self.cfg.tg_chat_id and resp.status_code != 401:  # 401 = token 失效，算 Telegram 不通
                    self.perf.health.note_chat_rejected(_tg_error_text(resp), permanent=False)
                return None

            try:
                return int(resp.json().get("result", {}).get("message_id"))
            except Exception:
                return None

        LOG.error(
            "Telegram 一直发不出去（试了 %d 次、%.0f 秒），放弃发给 chat %s 的这条消息",
            attempts, time.monotonic() - first_try, target,
        )
        return None

    @staticmethod
    async def _backoff(attempts: int, deadline: float) -> bool:
        """连接失败 / 5xx 之后等一会儿再试（1、2、4 秒，之后每次 TG_RETRY_MAX_DELAY_SEC 秒）。
        等完会超出 deadline 就返回 False（不再重试）。"""
        delay = min(2.0 ** min(attempts - 1, 6), TG_RETRY_MAX_DELAY_SEC)
        if time.monotonic() + delay > deadline:
            return False
        await asyncio.sleep(delay)
        return True

    async def _send_plain_fallback(self, payload: Dict[str, Any], deadline: float) -> Optional[int]:
        """HTML 解析失败时用纯文本重发一次：去掉标签后再把 &amp; &lt; 这类实体还原，
        否则用户看到的是一串转义符。按钮照常带上（解析错误出在正文实体上，跟按钮无关）。
        这次也套总时限，不会无限挂着。"""
        fallback_payload = dict(payload)
        fallback_payload.pop("parse_mode", None)
        fallback_payload["text"] = html.unescape(re.sub(r"<[^>]*>", "", payload["text"]))
        try:
            if not await self._global_bucket.acquire(max(0.0, deadline - time.monotonic())):
                LOG.error("Telegram 纯文本回退：全局限速排队太久，放弃")
                return None
            resp2 = await asyncio.wait_for(
                self.client.post(f"{self.base}/sendMessage", json=fallback_payload),
                timeout=self.cfg.request_timeout_sec + 3,
            )
            if resp2.status_code < 400:
                self.perf.health.note_tg_ok(to_main=str(payload["chat_id"]) == self.cfg.tg_chat_id)
                try:
                    return int(resp2.json().get("result", {}).get("message_id"))
                except Exception:
                    return None
            LOG.error(
                "Telegram 纯文本回退也失败: %s %s",
                resp2.status_code, resp2.text[:300],
            )
        except Exception as exc:
            LOG.error("Telegram 纯文本回退异常: %r", exc)
        return None

    async def _post_api(self, method: str, payload: Dict[str, Any]) -> Optional[httpx.Response]:
        """editMessageText / editMessageReplyMarkup / answerCallbackQuery 共用：过全局令牌桶、
        套总时限；遇到 429 且 retry_after 不太长（≤ 交互等待上限）就等一次、再试一次。
        排队太久返回 None；网络异常照常抛给调用方（调用方只记日志）。"""
        max_wait = min(_TG_MAX_WAIT.get(), TG_INTERACTIVE_MAX_WAIT_SEC)
        resp: Optional[httpx.Response] = None
        for attempt in range(2):
            if not await self._global_bucket.acquire(max_wait):
                LOG.warning("Telegram %s：全局限速排队太久，跳过", method)
                return None
            resp = await asyncio.wait_for(
                self.client.post(f"{self.base}/{method}", json=payload),
                timeout=self.cfg.request_timeout_sec + 3,
            )
            if resp.status_code != 429 or attempt:
                return resp
            retry_after = _tg_retry_after(resp)
            if retry_after > max_wait:
                LOG.warning("Telegram %s 429 限流，要等 %.1fs，太久了跳过", method, retry_after)
                return resp
            LOG.warning("Telegram %s 429 限流，等 %.1fs 再试一次", method, retry_after)
            await asyncio.sleep(retry_after)
        return resp

    async def edit_message(
        self,
        message_id: int,
        text: str,
        *,
        reply_markup: Optional[Dict[str, Any]] = None,
        chat_id: Optional[Any] = None,
    ) -> None:
        payload: Dict[str, Any] = {
            "chat_id": str(chat_id) if chat_id is not None else self.cfg.tg_chat_id,
            "message_id": message_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
        }
        if reply_markup is not None:
            payload["reply_markup"] = json.dumps(reply_markup)

        try:
            resp = await self._post_api("editMessageText", payload)
            if resp is not None and resp.status_code >= 400:
                # 常见无害报错：消息内容未变（"message is not modified"）— 直接忽略。
                body = resp.text[:300]
                if "message is not modified" not in body:
                    LOG.warning("editMessageText 失败: %s %s", resp.status_code, body)
        except Exception as exc:
            LOG.warning("editMessageText 异常: %r", exc)

    async def edit_message_reply_markup(
        self,
        message_id: int,
        reply_markup: Optional[Dict[str, Any]],
        *,
        chat_id: Optional[Any] = None,
    ) -> None:
        """只改一条消息的内联键盘，不动正文（用于翻转巨鲸卡片上的屏蔽按钮）。"""
        payload: Dict[str, Any] = {
            "chat_id": str(chat_id) if chat_id is not None else self.cfg.tg_chat_id,
            "message_id": message_id,
        }
        if reply_markup is not None:
            payload["reply_markup"] = json.dumps(reply_markup)
        try:
            resp = await self._post_api("editMessageReplyMarkup", payload)
            if resp is not None and resp.status_code >= 400:
                body = resp.text[:300]
                if "message is not modified" not in body:
                    LOG.warning("editMessageReplyMarkup 失败: %s %s", resp.status_code, body)
        except Exception as exc:
            LOG.warning("editMessageReplyMarkup 异常: %r", exc)

    async def answer_callback_query(
        self, callback_query_id: str, text: str = ""
    ) -> None:
        try:
            await self._post_api(
                "answerCallbackQuery",
                {"callback_query_id": callback_query_id, "text": text},
            )
        except Exception as exc:
            LOG.warning("answerCallbackQuery 异常: %r", exc)


class PredictRateLimited(RuntimeError):
    """Predict 回了 429。wait = 这一分钟的限速窗口还要多少秒才翻篇（该等多久再发）。"""

    def __init__(self, wait: float) -> None:
        super().__init__(f"Predict API 限速（429），{wait:.0f}s 后再试")
        self.wait = wait


class PredictBadResponse(RuntimeError):
    """Predict 回了 2xx，但内容不是预期的样子（不是 JSON / success=false / 结构不对）。"""


class Predict:
    # ---- 成交轮询 ----
    # 连接上这么久（秒）一个字节都没来，就当这条连接断了，换一条新的。正常情况下轮询的
    # 应答每 0.1s 就来一个，安静这么久只可能是连接出了问题。和单个请求的总时限
    # （REQUEST_TIMEOUT_SEC）是两回事，为什么要分开见 get()。
    _POLL_SILENCE_SEC = 3.0
    # 轮询最多用掉这把 key 每分钟额度的这么大比例，剩下的留给翻页补单和别的调用
    _POLL_QUOTA_SHARE = 0.6

    # ---- 钱包地址 → Predict 显示名（告警卡片抬头用）----
    # 成交事件里只有地址、没有名字，名字要拿地址另查：官方接口 GET /v1/account/{address}，
    # 跟轮询成交用同一把 API key。不要改去查网站内部的 graphql.predict.fun：它在
    # Cloudflare 防火墙后面，服务器发过去的请求会被 403 拦掉，结果就是卡片上永远只有短地址。
    #
    # 缓存：查到名字的记 24h；没名字的（没设置过资料 / 地址没有钱包）记 1h，
    # 这样对方之后起了名字，1h 内就能跟上。过期的名字照样拿来显示，只是下次用到时会重查。
    # 查到的名字定期存盘（username_state_path），重启后直接读回来，不用再一个个查。
    _USERNAME_TTL_HIT = 24 * 3600
    _USERNAME_TTL_MISS = 3600
    _USERNAME_CACHE_MAX = 50000
    # 存盘的名字最多用多久以前查的：太老的不读，用到时重查（对方可能改过名）
    _USERNAME_LOAD_MAX_AGE = 7 * 86400
    # 单次查询的硬时限、不重试。告警为等名字最多停 username_wait_sec（USERNAME_WAIT_SEC，
    # 默认 0.5s），到点没查完的转后台，这几笔先按短地址发。
    _USERNAME_TIMEOUT_SEC = 1.5
    # 同时在途的查询数：一批里冒出几十个新钱包时，不把请求一口气全砸出去
    _USERNAME_CONCURRENCY = 8
    # 熔断：连续失败这么多次后歇一会儿。接口挂了的时候不熔断的话，
    # 每一批新钱包的告警都要白等满超时。
    _USERNAME_FAIL_LIMIT = 3
    _USERNAME_COOLDOWN_SEC = 60.0

    def __init__(
        self, cfg: Config, client: httpx.AsyncClient, perf: Optional[SpeedStats] = None,
    ) -> None:
        self.cfg = cfg
        self.client = client
        self.perf = perf if perf is not None else SpeedStats()
        self.headers: Dict[str, str] = (
            {"x-api-key": cfg.predict_api_key} if cfg.predict_api_key else {}
        )
        # 滑动窗口：API 请求时间戳，用来周期性报实际 req/min
        self._request_log: "deque[float]" = deque()
        self._rate_log_last = 0.0
        # 成交接口最近一次应答里的限速头：(每分钟上限, 这个窗口还剩几次, 窗口重置的时刻)。
        # 还没收到过应答时是 None。
        self._matches_quota: Optional[Tuple[int, int, float]] = None
        # 往回翻页补单的锁：恢复的那一刻常有好几个轮询在途，各翻各的会把同一段拉上好几遍
        self._catch_up_lock = asyncio.Lock()
        # 单个轮询请求的总时限，和"连接多久没动静算断了"（后者必须明显小于前者，见 get）
        self.poll_deadline_sec = max(2.0, cfg.request_timeout_sec)
        self.poll_silence_sec = min(self._POLL_SILENCE_SEC, self.poll_deadline_sec - 1.0)
        self.username_wait_sec = cfg.username_wait_sec
        # address_lower → (name, fetched_at_monotonic)。按写入顺序淘汰，限 _USERNAME_CACHE_MAX 条
        self._username_cache: Dict[str, Tuple[str, float]] = {}
        # 缓存每变一次加一，存盘任务看它决定要不要存
        self.username_version = 0
        # address_lower → 正在跑的查询。同一个地址不重复发请求；也负责持有后台查询的引用
        self._username_tasks: Dict[str, "asyncio.Task[str]"] = {}
        self._username_sem = asyncio.Semaphore(self._USERNAME_CONCURRENCY)
        self._username_fails = 0
        # 这个时刻之前不发查询（熔断 / 限速额度快用完），期间新钱包的告警显示短地址
        self._username_paused_until = 0.0

    def _pause_usernames(self, seconds: float, reason: str) -> None:
        now = time.monotonic()
        already_paused = now < self._username_paused_until
        self._username_paused_until = max(self._username_paused_until, now + seconds)
        if not already_paused:  # 并发的几个查询会前后脚撞上同一个原因，只报一次
            LOG.warning(
                "[username] %s，暂停用户名查询 %.0fs（期间新钱包的告警显示短地址）",
                reason, seconds,
            )

    def _username_failed(self) -> None:
        self._username_fails += 1
        if self._username_fails >= self._USERNAME_FAIL_LIMIT:
            self._username_fails = 0
            self._pause_usernames(
                self._USERNAME_COOLDOWN_SEC, f"连续 {self._USERNAME_FAIL_LIMIT} 次查询失败",
            )

    def _watch_username_quota(self, resp: httpx.Response) -> None:
        """看响应里的 RateLimit-* 头，额度见底之前先停手，等这一分钟的窗口翻篇。

        Predict 按 app 限速（同一个 app 的所有 key、所有程序共用），固定一分钟一个窗口；
        /v1/account 属于"其它接口"那一档，跟轮询成交的"交易接口"档分开计数。
        超限返回 429 且不带 Retry-After，要等多久看 RateLimit-Reset（距窗口重置的秒数）。
        """
        reset = _header_int(resp.headers, "RateLimit-Reset")
        # +1s：Reset 是取整过的秒数，踩着点重试容易还落在旧窗口里
        wait = float(min(reset, 60) if reset is not None else 60) + 1.0
        if resp.status_code == 429:
            self._pause_usernames(wait, "触发 Predict 限速（429）")
            return
        remaining = _header_int(resp.headers, "RateLimit-Remaining")
        limit = _header_int(resp.headers, "RateLimit-Limit")
        if remaining is None or limit is None:
            return
        # 留一成不用：一是在途的并发请求也在吃额度，二是别把共用同一个 app 的其它程序挤到 429
        reserve = min(max(2 * self._USERNAME_CONCURRENCY, limit // 10), limit // 2)
        if remaining <= reserve:
            self._pause_usernames(wait, f"这一分钟的接口额度只剩 {remaining}/{limit}")

    def _fresh_username(self, key: str, now: float) -> Optional[str]:
        """缓存里还没过期的名字（空串 = 查过、确实没名字）；没查过或已过期返回 None。"""
        cached = self._username_cache.get(key)
        if cached is None:
            return None
        name, ts = cached
        ttl = self._USERNAME_TTL_HIT if name else self._USERNAME_TTL_MISS
        return name if now - ts < ttl else None

    async def resolve_username(self, address: str) -> str:
        """查一个钱包地址在 Predict 上的显示名，没名字 / 查不到返回空串。

        走官方接口 GET /v1/account/{address}：200 的 data.name 就是显示名（没设置过
        资料的钱包是 null），404 = 这个地址在 Predict 上没有钱包。结果进缓存。
        查询失败（超时 / 5xx / key 无效 / 限速）不抛异常：有过期的旧名字就先用旧的，
        没有就返回空串，卡片退回显示短地址。
        """
        if not address:
            return ""
        key = address.lower()
        fresh = self._fresh_username(key, time.monotonic())
        if fresh is not None:
            return fresh
        cached = self._username_cache.get(key)
        stale = cached[0] if cached else ""
        if not _WALLET_ADDRESS_RE.fullmatch(address):
            return stale  # 不是钱包地址，接口查不了；也避免把怪东西拼进 URL
        async with self._username_sem:
            # 暂停中：不发请求。放在拿到并发名额之后才判断，
            # 是因为排队的这会儿，前面的查询可能刚把暂停触发了。
            if time.monotonic() < self._username_paused_until:
                return stale
            started = time.monotonic()
            try:
                # wait_for 是这次查询的总时限，到点一定放手、让出并发名额。httpx 自己的超时
                # 是分阶段算的（连接 / 发送 / 两次收到数据之间），而且在 HTTP/2 的共用连接上，
                # 别的请求的应答一直在来的话它根本不会触发（实测），不能只靠它。
                resp = await asyncio.wait_for(
                    self.client.get(
                        f"{self.cfg.predict_api_base}/v1/account/{address}",
                        headers=self.headers,
                        timeout=httpx.Timeout(self._USERNAME_TIMEOUT_SEC),
                    ),
                    timeout=self._USERNAME_TIMEOUT_SEC,
                )
            except Exception as exc:
                LOG.warning("[username] 查询 %s 网络异常: %r", short_addr(address), exc)
                self._username_failed()
                return stale
            finished = time.monotonic()
            self.perf.name_rtt.append((finished, finished - started))

        self._watch_username_quota(resp)
        status = resp.status_code
        if status == 429:
            return stale
        if status == 200:
            try:
                body = resp.json()
            except Exception:
                body = None
            data = body.get("data") if isinstance(body, dict) else None
            if not isinstance(data, dict):
                LOG.warning(
                    "[username] 查询 %s 返回的不是预期格式: %s",
                    short_addr(address), resp.text[:160],
                )
                self._username_failed()
                return stale
            # 名字是对方自己填的：压成一行；长得像完整地址的不当名字用（卡片上短地址更好认）
            name = " ".join(str(data.get("name") or "").split())
            if _WALLET_ADDRESS_RE.fullmatch(name):
                name = ""
        elif status in (404, 410):
            name = ""
        elif status == 400:
            # 接口不认这个地址：当"没名字"记下来，不然这个钱包每次成交都要白查一次
            LOG.warning(
                "[username] 查询 %s 被接口拒绝 (400): %s", short_addr(address), resp.text[:160],
            )
            name = ""
        else:
            hint = "（检查 PREDICT_API_KEY）" if status in (401, 403) else ""
            LOG.warning(
                "[username] 查询 %s 失败 status=%s%s: %s",
                short_addr(address), status, hint, resp.text[:160],
            )
            self._username_failed()
            return stale

        self._username_fails = 0
        LOG.debug("[username] %s → %r", short_addr(address), name)
        # 先删再写：刷新过的条目排到最后，淘汰时先丢最久没更新的
        self._username_cache.pop(key, None)
        self._username_cache[key] = (name, time.monotonic())
        while len(self._username_cache) > self._USERNAME_CACHE_MAX:
            del self._username_cache[next(iter(self._username_cache))]
        self.username_version += 1
        return name

    def username_snapshot(self) -> List[Tuple[str, str, float]]:
        """存盘用：缓存里查到了名字的条目，(小写地址, 名字, 查到时的墙上时间)，按查到的先后。
        没名字的不存（只记 1h，存了也没多大用）。"""
        now_m, now_w = time.monotonic(), time.time()
        return [(k, n, round(now_w - (now_m - ts), 1)) for k, (n, ts) in self._username_cache.items() if n]

    def load_usernames(self, items: Iterable[Tuple[str, str, float]]) -> int:
        """启动时把存盘的名字读回缓存（已经在缓存里的不覆盖）。超过 _USERNAME_LOAD_MAX_AGE 的不要；
        24h 以内的当新鲜的用，更老的照样显示、用到时重查。返回读回了几个。"""
        now_m, now_w = time.monotonic(), time.time()
        n = 0
        for key, name, wall in sorted(items, key=lambda x: x[2]):
            age = max(0.0, now_w - wall)
            key = str(key).lower()
            name = " ".join(str(name).split())
            if (age > self._USERNAME_LOAD_MAX_AGE or not name or key in self._username_cache
                    or not _WALLET_ADDRESS_RE.fullmatch(key) or _WALLET_ADDRESS_RE.fullmatch(name)):
                continue
            self._username_cache[key] = (name, now_m - age)
            n += 1
        while len(self._username_cache) > self._USERNAME_CACHE_MAX:
            del self._username_cache[next(iter(self._username_cache))]
        if n:
            self.username_version += 1
        return n

    def username_lookups_busy(self, max_inflight: int) -> bool:
        """低优先级的查询（看板补名字）现在起不了：暂停中（熔断 / 额度快用完），或者在途的已经有这么多。"""
        return time.monotonic() < self._username_paused_until or len(self._username_tasks) >= max_inflight

    def _username_task_done(self, key: str, task: "asyncio.Task[str]") -> None:
        self._username_tasks.pop(key, None)
        if not task.cancelled() and task.exception() is not None:
            LOG.warning("[username] 查询 %s 意外出错: %r", key[:10], task.exception())

    def usernames_missing(self, addresses: Iterable[str]) -> "set[str]":
        """这些地址里，哪些的显示名现在不在缓存里、值得等一次查询（原样返回传入的写法）。

        查询暂停期间（熔断 / 额度见底）返回空集：等也白等，直接按缓存里有的发。
        """
        now = time.monotonic()
        if now < self._username_paused_until:
            return set()
        missing: "set[str]" = set()
        for address in addresses:
            key = str(address or "").lower()
            if key and self._fresh_username(key, now) is None:
                missing.add(address)
        return missing

    def start_username_lookups(
        self, addresses: Iterable[str], max_inflight: Optional[int] = None,
    ) -> List["asyncio.Task[str]"]:
        """给还没缓存的地址各起一个后台查询（同一个地址在途的不重复起），返回这些查询任务。
        不等结果：调用方想等就自己 await，不想等就放着，查完自动进缓存。

        max_inflight：低优先级的调用（看板顺带补名字）传一个小数，在途查询到这么多就不再起新的，
        把并发名额留给告警。"""
        now = time.monotonic()
        if now < self._username_paused_until:
            return []
        tasks: List["asyncio.Task[str]"] = []
        for address in addresses:
            key = str(address or "").lower()
            if not key or self._fresh_username(key, now) is not None:
                continue
            task = self._username_tasks.get(key)
            if task is None:
                if max_inflight is not None and len(self._username_tasks) >= max_inflight:
                    break
                task = asyncio.create_task(self.resolve_username(address))
                self._username_tasks[key] = task
                task.add_done_callback(functools.partial(self._username_task_done, key))
            tasks.append(task)
        return tasks

    async def warm_usernames(
        self, addresses: Iterable[str], wait: Optional[float] = None,
    ) -> None:
        """把还没缓存的地址并发查一遍，最多等 wait 秒（默认 username_wait_sec）。

        dispatch 只读缓存（cached_username）、不 await，所以名字要赶在分发前进缓存。
        到点还没查完的不再等：这几笔先按短地址发出去，查询留在后台跑完，
        同一个钱包下次再成交就有名字了。永远不抛异常（取消除外）。
        """
        tasks = self.start_username_lookups(addresses)
        budget = self.username_wait_sec if wait is None else wait
        if tasks and budget > 0:
            await asyncio.wait(tasks, timeout=budget)

    def username_lookups_paused(self) -> bool:
        """显示名查询是不是正在暂停中（熔断 / 额度见底）。"""
        return time.monotonic() < self._username_paused_until

    def cancel_username_lookups(self) -> None:
        """收尾用：不会再有告警要用名字了，还在后台跑的查询直接取消。"""
        for task in list(self._username_tasks.values()):
            task.cancel()

    def cached_username(self, address: str) -> str:
        """同步读显示名缓存，永远不发请求（过期的旧名字也照用，总比短地址强）。
        dispatch 热路径用这个，不会被接口拖慢；缓存由监控在分发前调 warm_usernames 预热。"""
        if not address:
            return ""
        cached = self._username_cache.get(address.lower())
        return cached[0] if cached else ""

    def _record_request(self) -> None:
        """记录一次 API 调用，每 5 分钟把窗口内总数 + 占限速的比例写一条日志。"""
        now = time.monotonic()
        self._request_log.append(now)
        self.perf.poll_sent.append(now)
        # 只保留最近 60 秒
        cutoff = now - 60
        while self._request_log and self._request_log[0] < cutoff:
            self._request_log.popleft()
        # 每 300 秒报一次
        if now - self._rate_log_last >= 300:
            self._rate_log_last = now
            count_60s = len(self._request_log)
            quota = self._matches_quota
            if quota is not None:
                LOG.info(
                    "[predict-api] 最近 60s = %d 次调用（限速 %d/min，占用 %d%%）",
                    count_60s, quota[0], count_60s * 100 // quota[0],
                )
            else:
                LOG.info("[predict-api] 最近 60s = %d 次调用", count_60s)

    def requests_last_minute(self) -> int:
        """最近 60 秒发出去的成交轮询请求数。"""
        cutoff = time.monotonic() - 60
        return sum(1 for ts in self._request_log if ts >= cutoff)

    def matches_quota(self) -> Optional[Tuple[int, int]]:
        """成交接口的 (每分钟限速, 最近一次应答报的剩余次数)；还没收到过应答返回 None。"""
        quota = self._matches_quota
        return (quota[0], quota[1]) if quota is not None else None

    def poll_interval_floor(self) -> float:
        """这把 key 的限速撑得住的最短轮询间隔（秒）；还没见过限速头时返回 0（不设限）。

        Predict 按 app 限速、固定一分钟一个窗口，上限写在每个应答的 RateLimit-Limit 里。
        轮询只用其中 _POLL_QUOTA_SHARE：比如 2000/分钟 → 最快 0.05s 一次，
        500/分钟 → 最快 0.2s 一次。POLL_INTERVAL_SEC 配得比这还小的话，以这里为准。
        """
        quota = self._matches_quota
        if quota is None:
            return 0.0
        limit, remaining, reset_at = quota
        floor = 60.0 / (limit * self._POLL_QUOTA_SHARE)
        # 这个窗口的额度快见底了（正常轮询到不了这里，多半是同一个 app 的额度还有别处在用）：
        # 把剩下的次数摊到窗口结束，慢一点也比撞上 429、整段时间一单都拉不到强。
        if remaining <= limit * 0.1:
            seconds_left = reset_at - time.monotonic()
            if seconds_left > 0:
                floor = max(floor, seconds_left / max(1.0, remaining - limit * 0.02))
        return floor

    async def get(
        self, path: str, params: Optional[Dict[str, Any]] = None, *, patient: bool = False,
    ) -> Dict[str, Any]:
        """Predict API GET：只发一次、不在原地重试，带两层超时。

        重试交给调用方的节拍 —— 轮询本来就是每拍一发，这次失败了下一拍就是重试；
        在这里原地退避重试，反而会把这一轮卡住几秒到几十秒。
        429 抛 PredictRateLimited（带上该等多久）；超时 / 网络错误 / 其它非 2xx 照常抛异常。

        两层超时各管一件事：

        - httpx 的读超时（silence）：连接上这么久一个字节都没来。连接静默断掉（对端不回、
          也不发 RST）或接口卡死时靠它发现，触发后 httpx 把这条连接作废，下次重新握手。
        - asyncio.wait_for：这一个请求的总时限，兜住"数据一点一点来但总也来不完"。

        silence 必须明显短于总时限。main() 给 Predict 配的是 HTTP/1.1 客户端（每个请求独占
        一条连接），两个谁先触发都会废掉连接，这一点无所谓；但如果传进来的是 HTTP/2 客户端
        （多个请求共用一条连接），wait_for 取消请求并不会废掉连接 —— 两个值一样长的话它
        总是抢先一步把正在读的请求取消掉，读超时永远轮不到触发，死连接就一直留在连接池里，
        后面的请求全往它上面发（本地起 HTTP/2 服务器实测如此）。

        patient=True（连续失败后的保守模式，由监控决定）：silence 放宽到接近总时限，
        接口只是慢（几秒才应答）的时候也能等到结果，不至于把好连接反复判死。
        """
        url = f"{self.cfg.predict_api_base}{path}"
        deadline = self.poll_deadline_sec
        silence = self.poll_silence_sec
        if patient:
            silence = max(silence, deadline - 2.0)
        self._record_request()
        started = time.monotonic()
        resp = await asyncio.wait_for(
            self.client.get(url, params=params, headers=self.headers, timeout=httpx.Timeout(silence)),
            timeout=deadline,
        )
        finished = time.monotonic()

        headers = resp.headers
        limit = _header_int(headers, "RateLimit-Limit")
        reset = _header_int(headers, "RateLimit-Reset")
        if limit:
            remaining = _header_int(headers, "RateLimit-Remaining")
            self._matches_quota = (
                limit,
                remaining if remaining is not None else limit,
                finished + float(reset if reset is not None else 60),
            )
        if resp.status_code == 429:
            # Predict 的 429 不带 Retry-After，要等多久看 RateLimit-Reset（距窗口重置的秒数）。
            # +1s：Reset 是取整过的，踩着点重试容易还落在旧窗口里。
            raise PredictRateLimited(float(min(reset, 60) if reset is not None else 5) + 1.0)
        resp.raise_for_status()

        try:
            data = resp.json()
        except ValueError:
            raise PredictBadResponse(f"应答不是 JSON: {resp.text[:200]!r}") from None
        if not isinstance(data, dict):
            raise PredictBadResponse(f"应答不是 JSON 对象而是 {type(data).__name__}")
        if data.get("success") is False:
            raise PredictBadResponse(f"接口返回失败: {str(data)[:300]}")

        # 只拿成功的应答算往返（含下载和解析整个响应体），失败的耗时没有参考意义
        self.perf.poll_rtt.append((finished, time.monotonic() - started))
        ray = headers.get("cf-ray") or ""
        if "-" in ray:
            self.perf.cf_colo = ray.rsplit("-", 1)[1][:8]
        return data

    async def _older_matches_page(self, params: Dict[str, Any], patient: bool) -> Dict[str, Any]:
        """补单时往回翻的一页。失败了原地再试两次：前面已经翻过的那些页不用跟着作废、从头再来。
        429 不重试，照常抛给监控去暂停。"""
        for attempt in range(1, CATCH_UP_PAGE_RETRIES + 1):
            try:
                return await self.get("/v1/orders/matches", params=params, patient=patient)
            except PredictRateLimited:
                raise
            except Exception as exc:
                LOG.info("[matches] 往回翻页失败（第 %d 次），再试一次: %r", attempt, exc)
                await asyncio.sleep(0.2 * attempt)
        return await self.get("/v1/orders/matches", params=params, patient=patient)

    async def fetch_new_matches(
        self,
        seen_ids: "OrderedDict[str, None]",
        page_size: int,
        max_pages: int,
        patient: bool = False,
        scan_back_sec: float = 0.0,
        catch_up: bool = True,
        late_ids: "Optional[set[str]]" = None,
        catch_up_sec: float = 0.0,
    ) -> Tuple[List[Tuple[str, Dict[str, Any]]], bool]:
        """
        从最新往旧翻页拉取成交，遇到已 seen 的事件即停止。

        不传 minValueUsdtWei：实测 Predict 这个参数是按"成交份额数"过滤的，
        会把"低份额 × 高单价"的真大单（如 100 shares × $50 = $5000）一并丢掉。
        因此服务端不过滤，全部交给客户端按 notional value 过滤。
        （实测带不带过滤、一页拉 1 条还是 30 条，请求耗时都一样，过滤省不出时间。）

        "遇到 seen 即停"指的是停止往后翻页，而不是停止看当前这一页：同一页里排在
        已 seen 成交后面的，仍可能是晚一拍才入库的新成交（同一区块的多笔成交分批
        写库、executedAt 并列时排序不稳定等）。整页反正已经拉回来了，全部过一遍
        不花任何额外请求，却能避免这类成交被永久漏掉。

        第一页全是新成交（突发，或者刚重启 / 刚断过要补单）才往后翻；后面的页直接按
        接口上限 MATCHES_PAGE_MAX 条拉，尽量一个来回就补齐。catch_up=False 时不为这个往后翻
        （首次部署 seed：seen 是空的，没有"追上"可言）。

        catch_up_sec > 0：翻满 max_pages 还没追上时，只要手里最旧的一笔离最新一笔不到这么多秒，
        就接着翻（最多 CATCH_UP_MAX_PAGES 页）。监控传的是告警时效加一点余量：时效以内的一笔都
        不能漏，更早的反正不推，不值得再翻。同时只让一轮往回翻（_catch_up_lock），别的轮次等它翻完，
        自己那一页就能接上了。

        scan_back_sec > 0 是"深拉"（见 REST_SWEEP_EVERY_SEC）：每页都按接口上限拉，并且一直翻到
        覆盖了"这次拉到的最新一笔往前 scan_back_sec 秒"为止 —— 晚入库、排到第一页后面去的成交
        都在这个范围里。传了 late_ids 的话，把普通轮询看不到的那些新成交（排在前 page_size 条
        以后，而前 page_size 条里已经有处理过的）的 event_id 记进去，统计用。

        seen_ids 直接以只读方式做成员判断（O(1)），不复制。多个轮询可以重叠着跑：
        这里只读 seen，各自拉到的结果由调用方在标记 seen 时再去一次重。
        任何一页（重试过还是）失败都直接抛异常、什么也不返回：这一轮就当没发生过，下一轮从头再拉，
        不会出现"前半截处理了、后半截永远没人管"。
        返回 (接口原始顺序即时间倒序的 (event_id, event) 列表, 是否翻到头仍未追上)。
        event_id 在这里算好一次，调用方直接复用，避免重复 sha256。
        """
        out: List[Tuple[str, Dict[str, Any]]] = []
        after: Optional[str] = None
        horizon: Optional[float] = None  # 深拉要一直看到的成交时间（epoch 秒）
        due_from: Optional[float] = None  # 补单要一直补到的成交时间（epoch 秒），见 catch_up_sec
        top_seen = False                 # 前 page_size 条里有没有处理过的（有 = 普通轮询到此为止）
        position = 0                     # 跨页累计，这一行排第几
        caught_up = False
        page = 0
        locked = False                   # 这一轮拿着 _catch_up_lock

        try:
            while True:
                page += 1
                deep = scan_back_sec > 0 or after is not None
                size = max(page_size, MATCHES_PAGE_MAX) if deep else page_size
                params: Dict[str, Any] = {"first": size}
                if after:
                    params["after"] = after
                    data = await self._older_matches_page(params, patient)
                else:
                    data = await self.get("/v1/orders/matches", params=params, patient=patient)
                rows = data.get("data") or data.get("matches") or []
                if not rows:
                    return out, False

                caught_up = False
                for ev in rows:
                    position += 1
                    if not isinstance(ev, dict):
                        continue  # 防御：一条畸形记录不该让整轮轮询抛异常、之后每轮都卡在它上面
                    eid = stable_event_id(ev)
                    if eid in seen_ids:
                        caught_up = True
                        if position <= page_size:
                            top_seen = True
                        continue
                    out.append((eid, ev))
                    if late_ids is not None and top_seen and position > page_size:
                        late_ids.add(eid)

                if len(rows) < size:
                    return out, False  # 到尽头了
                need_more = False
                if scan_back_sec > 0:
                    stamps = [t for t in map(_executed_epoch, rows) if t is not None]
                    if stamps:
                        if horizon is None:
                            horizon = max(stamps) - scan_back_sec
                        need_more = min(stamps) > horizon
                # 这一页里已经出现处理过的成交、深拉要看的那段也看全了 → 不用再往后翻
                if not need_more and (caught_up or not catch_up):
                    return out, False

                # 还要往后翻。页数用完了的话，只有补单、而且还没补到时效以外，才接着翻
                due = False
                if catch_up and not caught_up and catch_up_sec > 0:
                    stamps = [t for t in map(_executed_epoch, rows) if t is not None]
                    if stamps:
                        if due_from is None:
                            due_from = min(max(stamps), time.time()) - catch_up_sec
                        due = min(stamps) > due_from
                if page >= max_pages and not (due and page < CATCH_UP_MAX_PAGES):
                    break

                page_info = data.get("pageInfo") or {}
                after = (
                    data.get("cursor")
                    or data.get("nextCursor")
                    or page_info.get("endCursor")
                )
                if not after:
                    return out, False

                if page == 1 and catch_up and not caught_up:
                    waited = self._catch_up_lock.locked()
                    locked = await _acquire_within(self._catch_up_lock, CATCH_UP_WAIT_SEC)
                    # 等的这会儿，前面那一轮多半已经翻完、处理完了（它从这里返回到标记 seen 之间不让出
                    # 事件循环，所以轮到我们时 seen 一定是新的）：我这一页里只要有它处理过的，就接上了
                    if waited and any(eid in seen_ids for eid, _ in out):
                        return [(eid, ev) for eid, ev in out if eid not in seen_ids], False
        finally:
            if locked:
                self._catch_up_lock.release()

        return out, catch_up and not caught_up


# -------------------- 链上直连（可选，设了 BSC_RPC_URL 才启用）--------------------
#
# Predict 的成交在 BNB Chain 上结算：一笔撮合成交 = 官方交易所合约在某个区块里发出的一条
# OrdersMatched 日志，接口里的 executedAt 就是那个区块的时间。但接口要在出块之后一秒多才把
# 这笔成交放出来（实测同一笔成交，公共节点比接口早 0.6 ~ 1.7s，中位 1.2s），这一段靠加快
# 轮询省不掉。设了 BSC_RPC_URL，bot 就直接问节点要这条日志。
#
# 接口轮询照常跑，两条通道按交易哈希去重，谁先看到谁发：
# - 日志里只有 outcome 的 token id，没有市场标题。"token → 市场"这张表是从接口返回的成交里
#   学来的，所以一个市场在 bot 启动后的头一笔成交还是由接口发，之后才走链上。
# - 节点连不上 / 被限流时，链上通道自己退避重试，这段时间的告警由接口照常发（回到原来的速度）。
#
# 代价：链上通道读的是刚出的区块，它要再过几个块（一两秒）才算最终确认，极少数情况下最新
# 的区块会被重组掉。撮合交易一般会被重新打包进别的区块（按交易哈希去重，不会发两遍）；
# 万一没有，就等于推了一笔最后没成交的单，这种情况会写进日志（_MatchMonitor._sweep_unconfirmed）。

# 只认这几个合约发出的日志：Predict 文档 "Deployed Contracts" 里 BNB 主网的四个交易所合约。
# OrdersMatched 这个事件谁都能发，不核对来源的话，随便部署一个合约就能伪造一条"巨鲸成交"。
CHAIN_EXCHANGES = (
    "0x8bc070bedab741406f4b1eb65a72bee27894b689",  # CTFExchange
    "0x365fb81bd4a24d6303cd2f19c349de6894d8d58a",  # NegRiskCtfExchange
    "0x6beb5a40c032afc305961162d8204cda16decfa5",  # CTFExchange（生息版）
    "0x8a289d458f5a134ba40015085a8f50ffb681b41d",  # NegRiskCtfExchange（生息版）
)
_CHAIN_EXCHANGE_SET = frozenset(CHAIN_EXCHANGES)
# keccak256("OrdersMatched(bytes32,address,uint256,uint256,uint256,uint256)")
#   OrdersMatched(bytes32 indexed takerOrderHash, address indexed takerOrderMaker,
#                 uint256 makerAssetId, uint256 takerAssetId,
#                 uint256 makerAmountFilled, uint256 takerAmountFilled)
CHAIN_ORDERS_MATCHED_TOPIC = "0x63bf4d16b7fa898ef4c4b2b6d90fd201e9c56313b65638af6088d149d2ce956c"

# 出块时间比现在早这么多秒的日志不由链上通道发：节点落后 / 还在追块时给的是老区块，
# 这些成交接口早就有了，交给接口（它那边有完整的去重）。
CHAIN_MAX_AGE_SEC = 30.0
# 链上发过告警的成交，这么久还没在接口里出现，就当它没被确认（多半是区块被重组掉了）。
CHAIN_CONFIRM_SEC = 60.0
# 接口轮询隔了这么久才又成功一次，就算它"断过"：上面那个等待时间从它恢复时重新算。
CHAIN_REST_GAP_SEC = 5.0
# 启动时预热"token → 市场"表：把最近的成交翻这么多页（每页 150 笔）过一遍。
CHAIN_WARMUP_PAGES = 4
# "token → 市场"表最多记这么多个 token（一个市场两个起）。
CHAIN_TOKEN_CACHE_MAX = 40000
# 两条通道互相去重用的交易哈希表各记这么多条（每秒几笔成交 → 一个多小时）。
CHAIN_TX_MEMORY = 20000
# 市场对象里卡片和分发用得到的字段。接口给的市场对象有 3KB 多（带长篇规则说明），表里只留这些。
_CHAIN_MARKET_KEYS = ("id", "title", "question", "name", "slug", "urlSlug", "categorySlug", "marketVariant")
# 大小盘市场的选项名（"Over 212.5"），成交方带的写法只有前半截（"Over"）
_TOTALS_OUTCOME_RE = re.compile(r"(Over|Under) [0-9]+(?:\.[0-9]+)?")


def party_outcome_name(outcome: Dict[str, Any]) -> Any:
    """市场 outcomes 列表里的一个选项，按"成交方带的 outcome"那种写法给出名字。

    两处的写法在体育类市场不一样：列表里是队名缩写（BOS）、带盘口的（Over 212.5），成交方
    带的是队名（Celtics）、Over。规律是从 3000 笔真实成交（6640 个成交方 outcome）里归纳的，
    全部对得上：选项带 team（variantData.team 或 team）的用队名；"Over / Under 数字"只留
    前面的 Over / Under；其余原样。
    """
    for holder in (outcome.get("variantData"), outcome):
        team = holder.get("team") if isinstance(holder, dict) else None
        if isinstance(team, dict) and isinstance(team.get("name"), str) and team["name"].strip():
            return team["name"]
    name = outcome.get("name")
    if isinstance(name, str):
        hit = _TOTALS_OUTCOME_RE.fullmatch(name.strip())
        if hit:
            return hit.group(1)
    return name

_KECCAK_RC = (
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
)
_KECCAK_ROT = (  # [x][y]
    (0, 36, 3, 41, 18),
    (1, 44, 10, 45, 2),
    (62, 6, 43, 15, 61),
    (28, 55, 25, 21, 56),
    (27, 20, 39, 8, 14),
)
_M64 = (1 << 64) - 1


def keccak256(data: bytes) -> bytes:
    """Keccak-256，以太坊系用的那个哈希。和 hashlib.sha3_256 是同一套置换、只差一个填充字节，
    但标准库里没有它；只为算地址校验和引一个依赖不值当，这里自己实现（一次约 0.3ms）。"""
    rate = 136
    msg = bytearray(data)
    msg.append(0x01)
    msg.extend(b"\x00" * (-len(msg) % rate))
    msg[-1] |= 0x80
    a = [0] * 25
    for off in range(0, len(msg), rate):
        for i in range(rate // 8):
            a[i] ^= int.from_bytes(msg[off + 8 * i: off + 8 * i + 8], "little")
        for rc in _KECCAK_RC:
            c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
            d = [
                c[(x - 1) % 5] ^ (((c[(x + 1) % 5] << 1) | (c[(x + 1) % 5] >> 63)) & _M64)
                for x in range(5)
            ]
            b = [0] * 25
            for x in range(5):
                for y in range(5):
                    v = a[x + 5 * y] ^ d[x]
                    r = _KECCAK_ROT[x][y]
                    b[y + 5 * ((2 * x + 3 * y) % 5)] = ((v << r) | (v >> (64 - r))) & _M64 if r else v
            a = [
                b[i] ^ (~b[(i % 5 + 1) % 5 + 5 * (i // 5)] & _M64 & b[(i % 5 + 2) % 5 + 5 * (i // 5)])
                for i in range(25)
            ]
            a[0] ^= rc
    return b"".join(a[i].to_bytes(8, "little") for i in range(4))


@functools.lru_cache(maxsize=4096)
def checksum_address(address: str) -> str:
    """把钱包地址写成 EIP-55 的大小写校验和格式（0xAbC…），不是合法地址原样返回。

    链上日志里的地址是全小写的，而 Predict 接口返回的是校验和格式。转成一样的写法，卡片上的
    短地址、钱包链接、查显示名的请求、近 1H 次数的统计，才和接口通道发出来的一模一样。
    """
    if not _WALLET_ADDRESS_RE.fullmatch(address or ""):
        return address
    body = address[2:].lower()
    digest = keccak256(body.encode("ascii")).hex()
    return "0x" + "".join(
        ch.upper() if ch in "abcdef" and int(digest[i], 16) >= 8 else ch
        for i, ch in enumerate(body)
    )


_TX_HASH_RE = re.compile(r"0x[0-9a-f]{64}")


@dataclass(frozen=True)
class ChainTrade:
    """从一条 OrdersMatched 日志里解出来的一笔成交（吃单方视角）。"""
    tx: str                   # 交易哈希，小写
    block: int
    block_ts: Optional[int]   # 出块时间（unix 秒）；节点给的日志不带 blockTimestamp 时是 None
    taker: str                # 吃单方地址，小写
    is_buy: bool
    token_id: str             # outcome 的链上 token id，十进制字符串（= 接口里的 onChainId）
    shares_wei: int
    usdt_wei: int


def parse_orders_matched(log: Any) -> Optional[ChainTrade]:
    """校验并解码一条日志。不是官方交易所合约发的 OrdersMatched、或者哪里对不上，返回 None。

    资产 id 为 0 的那一边是 USDT，另一边是 outcome token。吃单方给出 USDT（makerAssetId = 0）
    就是买入：花了 makerAmountFilled、买到 takerAmountFilled 份；反过来是卖出。
    """
    if not isinstance(log, dict) or log.get("removed"):
        return None
    try:
        if str(log.get("address") or "").lower() not in _CHAIN_EXCHANGE_SET:
            return None
        topics = log.get("topics")
        if not isinstance(topics, list) or len(topics) != 3:
            return None
        if str(topics[0]).lower() != CHAIN_ORDERS_MATCHED_TOPIC:
            return None
        taker_topic = str(topics[2]).lower()
        data = str(log.get("data") or "")
        tx = str(log.get("transactionHash") or "").lower()
        if len(taker_topic) != 66 or len(data) != 2 + 4 * 64 or not _TX_HASH_RE.fullmatch(tx):
            return None
        if not taker_topic.startswith("0x" + "0" * 24) or not data.startswith("0x"):
            return None
        maker_asset, taker_asset, maker_amount, taker_amount = (
            int(data[2 + 64 * i: 66 + 64 * i], 16) for i in range(4)
        )
        block = int(str(log.get("blockNumber")), 16)
        raw_ts = log.get("blockTimestamp")
        block_ts = int(str(raw_ts), 16) if raw_ts else None
        taker = "0x" + taker_topic[-40:]
        int(taker, 16)  # 不是十六进制就在这里抛出去
    except (TypeError, ValueError):
        return None
    if maker_asset == 0 and taker_asset != 0:
        is_buy, usdt_wei, shares_wei, token = True, maker_amount, taker_amount, taker_asset
    elif taker_asset == 0 and maker_asset != 0:
        is_buy, usdt_wei, shares_wei, token = False, taker_amount, maker_amount, maker_asset
    else:
        return None
    if usdt_wei <= 0 or shares_wei <= 0:
        return None
    return ChainTrade(
        tx=tx, block=block, block_ts=block_ts, taker=taker, is_buy=is_buy,
        token_id=str(token), shares_wei=shares_wei, usdt_wei=usdt_wei,
    )


def chain_trade_event(
    trade: ChainTrade,
    market: Dict[str, Any],
    outcome: Dict[str, Any],
    notional: Decimal,
    cfg: Config,
) -> Dict[str, Any]:
    """把链上的一笔成交拼成和 /v1/orders/matches 同样结构的事件，卡片、分发、统计原样复用。

    金额都直接给 Decimal：to_decimal 遇到 Decimal 原样返回，不会再去猜"这个整数是不是 wei"
    （按字符串给的话，不到 0.01 USDT 的小单会被当成没编码的天文数字）。
    """
    shares = Decimal(trade.shares_wei) / (Decimal(10) ** cfg.shares_wei_decimals)
    event: Dict[str, Any] = {
        "transactionHash": trade.tx,
        "market": market,
        "taker": {
            "signer": checksum_address(trade.taker),
            "quoteType": "Bid" if trade.is_buy else "Ask",
            "outcome": outcome,
        },
        "amountFilled": shares,
        "valueUsdt": notional,
    }
    if trade.block_ts is not None:
        event["executedAt"] = datetime.fromtimestamp(trade.block_ts, timezone.utc).strftime(
            "%Y-%m-%dT%H:%M:%S.000Z"
        )
    return event


class ChainRpcError(RuntimeError):
    """节点应答了，但给的不是能用的结果。

    refused=True：节点明确拒绝了这次调用（JSON-RPC error），比如不支持这个方法、过滤器不存在；
    False：HTTP 状态码不对、应答格式不对这类问题。wait：节点要求隔多久再来（秒）。
    """

    def __init__(self, message: str, *, refused: bool = False, wait: float = 0.0) -> None:
        super().__init__(message)
        self.refused = refused
        self.wait = wait


class ChainFeed:
    """从 BNB Chain 节点读官方交易所合约的 OrdersMatched 日志。只负责"拿到新日志"和记录节点的
    健康状况；解码、去重、发不发告警都在 _MatchMonitor 里。

    两种读法，自动选、自动换：

    - filter：eth_newFilter 建一个过滤器，之后每次 eth_getFilterChanges 只返回新出现的日志。
      节点替我们记着"上次给到哪了"，一次一个请求、应答也最小。BNB Chain 官方公共节点支持
      （实测它不让用 eth_getLogs：回 "limit exceeded"）。
    - logs：节点不支持过滤器，或者过滤器老是丢（节点前面是负载均衡，请求落到了不同机器上）时，
      改成每次用 eth_getLogs 从"上次见到的最新区块"查到 latest，重复的日志靠去重表滤掉。

    当前读法还没成功过、又连着被节点拒绝几次，就换另一种试。两种都不行的话就这样低频地来回试，
    节点哪天恢复了自己就接上，不需要重启 bot。
    """

    _SILENCE_SEC = 2.0            # 连接上这么久没动静，就当这条连接断了
    _DEADLINE_SEC = 4.0           # 单个请求的总时限
    _MAX_BACKOFF_SEC = 30.0       # 连续失败时，两次请求之间最长隔多久
    _REFUSALS_TO_SWITCH = 3       # 还没成功过的读法被拒绝这么多次 → 换另一种
    _FILTER_LOSS_WINDOW_SEC = 60.0   # 这么多秒内丢了 3 次过滤器 → 这个节点的过滤器靠不住，换 eth_getLogs
    _RECENT_MAX = 4096            # 去重表记多少条日志

    def __init__(self, url: str, client: httpx.AsyncClient, perf: Optional[SpeedStats] = None) -> None:
        self.url = url
        # 日志和报告里只出现主机名：完整地址里可能带着节点服务商的 key
        self.host = urlsplit(url).hostname or "?"
        self.client = client
        self.perf = perf if perf is not None else SpeedStats()
        self.mode = "filter"
        self.settled = False      # 当前读法有没有真的读成功过
        self.refusals = 0
        self.filter_id: Optional[str] = None
        self.filter_losses: Deque[float] = deque(maxlen=3)
        self.from_block = 0
        self._recent: "OrderedDict[Tuple[str, str, str, bool], None]" = OrderedDict()
        self.fail_streak = 0
        self.pause_until = 0.0    # 这个时刻之前不发请求（失败退避 / 被限流）
        self.last_error = ""
        self.last_ok_at = 0.0
        self._switch_logged = float("-inf")
        # 非空 = 链上通道被 bot 主动停掉了（内容是原因），不再读链。由 _MatchMonitor 设置
        self.disabled = ""

    @property
    def healthy(self) -> bool:
        """最近一次请求是成功的（没在失败退避里）。"""
        return self.fail_streak == 0 and self.last_ok_at > 0

    @staticmethod
    def _criteria() -> Dict[str, Any]:
        return {"address": list(CHAIN_EXCHANGES), "topics": [CHAIN_ORDERS_MATCHED_TOPIC]}

    @staticmethod
    def _req(method: str, params: List[Any], rid: int = 1) -> Dict[str, Any]:
        return {"jsonrpc": "2.0", "id": rid, "method": method, "params": params}

    @staticmethod
    def _refusal(err: Any) -> ChainRpcError:
        if isinstance(err, dict):
            text = f"{err.get('code')} {' '.join(str(err.get('message') or '').split())}"
        else:
            text = " ".join(str(err).split())
        return ChainRpcError(f"节点拒绝：{text[:140]}", refused=True)

    @classmethod
    def _result(cls, item: Any) -> Any:
        if not isinstance(item, dict):
            raise ChainRpcError("应答格式不对")
        if item.get("error") is not None:
            raise cls._refusal(item["error"])
        return item.get("result")

    async def _post(self, payload: Any) -> Any:
        """发一个 JSON-RPC 请求（或一批），返回解析好的应答体。两层超时的道理同 Predict.get。"""
        started = time.monotonic()
        resp = await asyncio.wait_for(
            self.client.post(self.url, json=payload, timeout=httpx.Timeout(self._SILENCE_SEC)),
            timeout=self._DEADLINE_SEC,
        )
        finished = time.monotonic()
        status = resp.status_code
        if status == 429:
            retry_after = _header_int(resp.headers, "Retry-After")
            raise ChainRpcError(
                "节点限流（HTTP 429）", wait=float(min(retry_after, 60)) if retry_after else 5.0,
            )
        try:
            body = resp.json()
        except ValueError:
            body = None
        if status != 200:
            # 有的服务商用 4xx 配一个 JSON-RPC 错误体来表示"不支持这个方法"
            if isinstance(body, dict) and body.get("error") is not None:
                raise self._refusal(body["error"])
            hint = "（检查 BSC_RPC_URL 里的 key）" if status in (401, 403) else ""
            raise ChainRpcError(f"HTTP {status}{hint}")
        if body is None:
            raise ChainRpcError("应答不是 JSON")
        self.perf.chain_rtt.append((finished, finished - started))
        return body

    async def poll(self) -> List[Dict[str, Any]]:
        """问一次节点，返回上次之后新出现的日志（节点给的原样对象，可能含 removed=true 的）。
        失败抛异常：ChainRpcError / 超时 / httpx 的网络异常，由调用方交给 note_failure。"""
        if self.mode == "filter":
            logs = await self._poll_filter()
        else:
            logs = await self._poll_logs()
        return self._only_new(logs)

    async def _poll_filter(self) -> List[Any]:
        if self.filter_id is None:
            fid = self._result(await self._post(self._req("eth_newFilter", [self._criteria()])))
            if not isinstance(fid, str) or not fid:
                raise ChainRpcError("eth_newFilter 没有给出过滤器 id", refused=True)
            self.filter_id = fid
            return []  # 过滤器只管它建好之后的区块，这一拍还没有东西可读
        try:
            logs = self._result(
                await self._post(self._req("eth_getFilterChanges", [self.filter_id]))
            )
        except ChainRpcError as exc:
            if exc.refused:
                # 节点不认这个过滤器了（节点重启 / 过滤器过期 / 请求落到了另一台机器上）：
                # 下一拍重建。中间漏掉的区块由接口轮询兜住。
                self.filter_id = None
                self.filter_losses.append(time.monotonic())
            raise
        if logs is None:
            logs = []
        if not isinstance(logs, list):
            raise ChainRpcError("eth_getFilterChanges 给的不是列表")
        self.settled = True
        self.refusals = 0
        return logs

    async def _poll_logs(self) -> List[Any]:
        criteria = self._criteria()
        # 从上次见到的最新区块查起（含它自己）：那个区块里晚一步才查得到的日志不会漏，
        # 重复的由 _only_new 滤掉。头一次没有起点，只看最新的一个区块。
        criteria["fromBlock"] = hex(self.from_block) if self.from_block else "latest"
        criteria["toBlock"] = "latest"
        body = await self._post([
            self._req("eth_blockNumber", [], 1),
            self._req("eth_getLogs", [criteria], 2),
        ])
        if isinstance(body, dict):
            self._result(body)  # 整批被拒绝时，节点回的是单个错误对象
            raise ChainRpcError("节点不支持批量请求", refused=True)
        if not isinstance(body, list):
            raise ChainRpcError("应答格式不对")
        by_id = {item.get("id"): item for item in body if isinstance(item, dict)}
        head = self._result(by_id.get(1))
        logs = self._result(by_id.get(2))
        try:
            top = int(str(head), 16)
        except ValueError:
            raise ChainRpcError("eth_blockNumber 给的不是区块号") from None
        if logs is None:
            logs = []
        if not isinstance(logs, list):
            raise ChainRpcError("eth_getLogs 给的不是列表")
        for lg in logs:
            try:
                top = max(top, int(str(lg.get("blockNumber")), 16))
            except (AttributeError, ValueError):
                continue
        self.from_block = max(self.from_block, top)
        self.settled = True
        self.refusals = 0
        return logs

    def _only_new(self, logs: List[Any]) -> List[Dict[str, Any]]:
        """滤掉已经交出去过的日志（logs 读法每次都会把最新那个区块重读一遍）。"""
        recent = self._recent
        out: List[Dict[str, Any]] = []
        for lg in logs:
            if not isinstance(lg, dict):
                continue
            key = (
                str(lg.get("blockHash")), str(lg.get("transactionHash")),
                str(lg.get("logIndex")), bool(lg.get("removed")),
            )
            if key in recent:
                continue
            recent[key] = None
            out.append(lg)
        while len(recent) > self._RECENT_MAX:
            recent.popitem(last=False)
        return out

    def forget_position(self) -> None:
        """丢掉"读到哪了"的记录，下一次从最新的区块读起（过滤器重建 / eth_getLogs 只查最新一个区块）。

        监控任务每次启动时调一下。进程刚启动时本来就没有记录；监控任务被原地重启的话，节点上
        那个旧过滤器里还攒着重启前后的日志，其中有些成交接口那边在重启前已经发过了 —— 新的监控
        任务不记得这些（它只记得自己这一辈子里两条通道各见过哪些交易），照单全收就会发重。
        这段空档里的成交交给接口去补：它那边的去重记录是落了盘的。
        """
        self.filter_id = None
        self.from_block = 0

    def _switch_mode(self, reason: str) -> None:
        self.mode = "logs" if self.mode == "filter" else "filter"
        self.settled = False
        self.refusals = 0
        self.filter_id = None
        self.filter_losses.clear()
        self.from_block = 0
        now = time.monotonic()
        if now - self._switch_logged >= 600:  # 两种读法都不行的节点会来回换，别刷屏
            self._switch_logged = now
            LOG.warning(
                "[chain] %s，改用%s读日志",
                reason, " eth_getLogs " if self.mode == "logs" else "过滤器",
            )

    def note_ok(self) -> None:
        if self.fail_streak:
            LOG.info("[chain] 节点恢复正常（之前连续失败 %d 次）", self.fail_streak)
            self.fail_streak = 0
        self.last_ok_at = time.monotonic()

    def note_failure(self, exc: BaseException) -> None:
        """记一次失败并安排退避。第一次失败不退避（下一拍就是重试），连着失败才把间隔拉长到
        0.5s、1s、2s … 最多 _MAX_BACKOFF_SEC。链上通道停摆不影响告警：接口那条通道照常发。"""
        now = time.monotonic()
        self.fail_streak += 1
        streak = self.fail_streak
        backoff = 0.0 if streak == 1 else min(self._MAX_BACKOFF_SEC, 0.5 * 2 ** min(streak - 2, 8))
        unexpected = False
        if isinstance(exc, ChainRpcError):
            reason = str(exc)
            backoff = max(backoff, exc.wait)
        elif isinstance(exc, (asyncio.TimeoutError, httpx.TimeoutException)):
            reason = "请求超时"
        elif isinstance(exc, httpx.HTTPError):
            # 只报异常类型，不带异常文本：httpx 的报错里可能有完整 URL，而节点地址里可能带 key
            reason = f"网络异常（{type(exc).__name__}）"
        else:
            reason = f"意外错误（{type(exc).__name__}）"
            unexpected = True
        self.last_error = reason
        self.pause_until = max(self.pause_until, now + backoff)
        if streak <= 3 or streak % 20 == 0:
            LOG.warning(
                "[chain] 读链上日志失败（连续第 %d 次）：%s，%s。这段时间的告警由 Predict 接口照常发",
                streak, reason, f"{backoff:.1f}s 后重试" if backoff else "下一拍重试",
                exc_info=exc if unexpected else None,
            )
        if isinstance(exc, ChainRpcError) and exc.refused:
            if not self.settled:
                self.refusals += 1
            losses = self.filter_losses
            flapping = (
                self.mode == "filter" and len(losses) == losses.maxlen
                and now - losses[0] <= self._FILTER_LOSS_WINDOW_SEC
            )
            if flapping:
                self._switch_mode("节点上的过滤器反复丢失（它前面多半有负载均衡）")
            elif self.refusals >= self._REFUSALS_TO_SWITCH:
                method = "过滤器（eth_newFilter）" if self.mode == "filter" else " eth_getLogs "
                self._switch_mode(f"节点不让用{method}")


_SPORTS_VARIANTS = ("SPORTS_", "ESPORTS_")


def market_title_of(market: Dict[str, Any]) -> str:
    """盘口的标题；什么都没有返回空串。

    体育 / 电竞盘口的 title 是给网页盘口列表用的缩写（"PSG"、"Spread -8.5"、"Match Winner"），单独拿出来
    看不懂，让分盘还会读反；question 才写全了（"Will Paris Saint-Germain FC win on 2026-12-08?"）。
    别的市场 title 就是想要的短写法（"No change"），父标题另有一行，照旧用 title。
    """
    title = str(market.get("title") or market.get("question") or market.get("name") or "")
    if str(market.get("marketVariant") or "").startswith(_SPORTS_VARIANTS):
        return str(market.get("question") or title)
    return title


def market_name_of(market: Dict[str, Any]) -> str:
    """一个盘口的完整名字，摘要和屏蔽列表用："比赛 / 问题 — 盘口"。同一场比赛有很多盘口，只写哪一半都分不清。
    标题自己就写全了的不重复：涨跌盘（"Bitcoin Up or Down - December 8, 7:30AM-7:35AM ET"）、写了两队的。
    """
    title = market_title_of(market) or f"Market {market.get('id') or market.get('marketId') or '?'}"
    variant = str(market.get("marketVariant") or "")
    if variant.endswith("UP_DOWN") or (variant.startswith(_SPORTS_VARIANTS) and re.search(r"\bvs\b", title)):
        return title
    # slug 尾巴上的长数字是时间戳 / 内部编号，不是名字的一部分
    parent = re.sub(r"\s+\d{9,}$", "", _infer_parent_title(_market_slug_of(market), title))
    return f"{parent} — {title}" if parent else title


def _team_key(name: Any) -> str:
    return re.sub(r"[\W_]+", "", str(name or "")).casefold()


def market_sides(market: Dict[str, Any]) -> Dict[str, set]:
    """市场每个选项的所有叫法：{链上 token id: {"sea", "seattleseahawks", "seahawks"}}。"""
    sides = market.get("sides")   # 链上通道记下的精简市场里已经算好了
    if isinstance(sides, dict):
        return sides
    out: Dict[str, set] = {}
    outcomes = market.get("outcomes")
    for outcome in outcomes if isinstance(outcomes, list) else ():
        if not isinstance(outcome, dict):
            continue
        names = {_team_key(outcome.get("name"))}
        for holder in (outcome.get("variantData"), outcome):
            team = holder.get("team") if isinstance(holder, dict) else None
            if isinstance(team, dict):
                names |= {_team_key(team.get("name")), _team_key(team.get("alias"))}
        out[str(outcome.get("onChainId") or "")] = names - {""}
    return out


# "Spread: Celtics (-8.5)"；电竞的两边都写："Map Handicap: FUT (-1.5) vs Natus Vincere (+1.5)"
_HANDICAP_RE = re.compile(
    r"(?P<kind>[^:]*(?:Spread|Handicap))\s*:\s*(?P<a>.+?)\s*\((?P<line_a>[+-]?\d+(?:\.\d+)?)\)"
    r"(?:\s+vs\.?\s+(?P<b>.+?)\s*\((?P<line_b>[+-]?\d+(?:\.\d+)?)\))?",
    re.IGNORECASE,
)


def handicap_text(title: str, outcome: Dict[str, Any], sides: Dict[str, set]) -> str:
    """让分盘里成交的那一方自己的盘口："Spread: Celtics (-8.5)" 买老鹰 → "Spread: Hawks +8.5"。

    标题的让分是写给某一队的，买的是另一队时正负号要反过来。靠队名认出成交的是哪一方：题面写的队名要和
    某一边的叫法一字不差。认不出（不是让分盘、题面用了没见过的缩写）返回空串，由调用方照原题显示，绝不猜。
    """
    hit = _HANDICAP_RE.fullmatch(title.strip())
    name = str(outcome.get("name") or "").strip()
    if hit is None or not name:
        return ""

    def signed(line: str, flip: bool = False) -> str:
        size = line.lstrip("+-")
        if not size.strip("0."):
            return size  # 平手盘，没有正负
        return ("+" if line.startswith("-") == flip else "-") + size

    token = str(outcome.get("onChainId") or "")
    mine = {_team_key(name)} | sides.get(token, set())
    rival = set().union(*(names for key, names in sides.items() if key != token)) if token in sides else set()
    team_a, team_b = _team_key(hit["a"]), _team_key(hit["b"])
    is_a = team_a in mine or team_b in rival
    is_b = team_b in mine or team_a in rival
    if is_a == is_b:
        return ""
    if is_a:
        line = signed(hit["line_a"])
    else:
        line = signed(hit["line_b"]) if hit["line_b"] else signed(hit["line_a"], flip=True)
    return f"{hit['kind'].strip()}: {name} {line}"


PRESET_AMOUNTS = (Decimal("100"), Decimal("300"), Decimal("500"), Decimal("1000"))
MIN_THRESHOLD_USDT = Decimal("10")  # 防止 DM 用户设到 $1 导致刷屏
MAX_THRESHOLD_USDT = Decimal("10000000")


def _menu_text(
    state: RuntimeState, *, mode: str = "", chat_id: Optional[Any] = None
) -> str:
    """紧凑两行：阈值 + 元数据。chat_id 决定显示主频道还是用户私有的阈值/语言。"""
    if chat_id is None or state.is_main_chat(chat_id):
        threshold = state.threshold_usdt
        lang = state.lang
        scope_hint = ""
    else:
        threshold = state.get_threshold_for(chat_id)
        lang = state.get_lang_for(chat_id)
        # 给私聊用户一句话提示这是"个人门槛"
        if lang == "zh":
            scope_hint = "（私聊订阅 · 你的门槛）\n"
        else:
            scope_hint = "(your private subscription)\n"

    # 临时 view-state 用来取翻译；不修改真正的 state.lang
    tmp_state = state if lang == state.lang else dataclass_replace_lang(state, lang)
    lang_label = t(tmp_state, "lang_zh") if lang == "zh" else t(tmp_state, "lang_en")
    paused = state.is_paused_for(chat_id) if chat_id is not None else state.paused
    if paused:
        status_line = "\n⏸ <b>推送已暂停</b>" if lang == "zh" else "\n⏸ <b>Alerts paused</b>"
    else:
        status_line = ""
    if state.summary_interval_sec <= 0:
        dfreq_label = t(tmp_state, "dfreq_off_label")
    else:
        dfreq_label = _format_duration_label(state.summary_interval_sec, lang)
    return (
        f"{t(tmp_state, 'menu_title')}\n\n"
        f"{scope_hint}"
        f"💵 {t(tmp_state, 'match_short')} <b>${fmt_decimal(threshold, 2)} USDT</b>\n"
        f"⏱ {t(tmp_state, 'dfreq_short')} <b>{dfreq_label}</b>\n"
        f"🌐 {lang_label}"
        f"{status_line}"
    )


def dataclass_replace_lang(state: RuntimeState, lang: str) -> RuntimeState:
    """生成一个 lang 不同的浅拷贝 state，用来给翻译函数传上下文。"""
    if lang == state.lang:
        return state
    # dataclasses.replace 是浅拷贝：所有字段原样带过来（容器字段与原 state 共享同一个
    # 对象），只换 lang。以前这里手工列字段，漏了 address_labels / paused / name_display
    # 等，导致语言跟主频道不同的订阅者，卡片上看不到地址别名。
    # _path 置空：view 副本永远不碰盘。
    return dataclasses.replace(state, lang=lang, _path="")


def _menu_keyboard(state: RuntimeState, *, chat_id: Optional[Any] = None) -> Dict[str, Any]:
    """3 行紧凑布局：预设 + 自定义；底部控制按钮。chat_id 决定按钮文案的语言。"""
    lang = state.get_lang_for(chat_id) if chat_id is not None else state.lang
    view = state if lang == state.lang else dataclass_replace_lang(state, lang)

    def amount_label(amt: Decimal) -> str:
        v = int(amt)
        # 万以下显示 $1k/$5k；万以上显示 $10k 这样的紧凑形式
        if v >= 1000:
            return f"${v // 1000}k"
        return f"${v}"

    def preset_row(prefix: str, head_emoji: str) -> List[Dict[str, str]]:
        cells = []
        for i, amt in enumerate(PRESET_AMOUNTS):
            label = amount_label(amt)
            text = f"{head_emoji} {label}" if i == 0 else label
            cells.append({"text": text, "callback_data": f"{prefix}:{int(amt)}"})
        cells.append({"text": t(view, "btn_custom"), "callback_data": f"custom:{prefix}"})
        return cells

    paused = state.is_paused_for(chat_id) if chat_id is not None else state.paused
    pause_btn_key = "btn_resume" if paused else "btn_pause"
    name_mode = state.get_name_display_for(chat_id)
    name_btn_key = "btn_name_display_addr" if name_mode == "addr" else "btn_name_display_name"
    return {
        "inline_keyboard": [
            preset_row("match", "💵"),
            [
                {"text": t(view, "btn_summary"), "callback_data": "summary"},
                {"text": t(view, "btn_dfreq"), "callback_data": "dfreq:open"},
                {"text": t(view, name_btn_key), "callback_data": "namedisp:toggle"},
            ],
            [
                {"text": t(view, "btn_blocked_list"), "callback_data": "blk:list"},
                {"text": t(view, "btn_speed"), "callback_data": "speed"},
                {"text": t(view, "btn_board"), "callback_data": "board"},
            ],
            [
                {"text": t(view, "btn_lang_switch"), "callback_data": "lang:toggle"},
                {"text": t(view, pause_btn_key), "callback_data": "pause:toggle"},
                {"text": t(view, "btn_refresh"), "callback_data": "refresh"},
            ],
            [
                {"text": t(view, "btn_order_alerts"), "url": "https://t.me/predictfun007_bot"},
            ],
        ]
    }


# 汇总频率预设：(秒, 翻译键)。0 = 关闭。点开后用户从这里选一个，比手输 "/set_summary 60"
# 友好得多。新增/删除档位时同步更新 i18n（btn_dfreq_*）。
DIGEST_FREQ_PRESETS: List[Tuple[int, str]] = [
    (0, "btn_dfreq_off"),
    (1800, "btn_dfreq_30m"),
    (3600, "btn_dfreq_1h"),
    (10800, "btn_dfreq_3h"),
    (21600, "btn_dfreq_6h"),
    (43200, "btn_dfreq_12h"),
    (86400, "btn_dfreq_24h"),
]


def _digest_freq_text(state: RuntimeState, *, chat_id: Optional[Any] = None) -> str:
    """汇总频率子菜单的标题/说明 + 当前生效值。"""
    lang = state.get_lang_for(chat_id) if chat_id is not None else state.lang
    view = state if lang == state.lang else dataclass_replace_lang(state, lang)
    cur_secs = state.summary_interval_sec
    if cur_secs <= 0:
        cur_label = t(view, "dfreq_off_label")
    else:
        cur_label = _format_duration_label(cur_secs, lang)
    return (
        f"{t(view, 'dfreq_title')}\n\n"
        f"{t(view, 'dfreq_hint')}\n"
        f"{t(view, 'dfreq_current_fmt').format(label=cur_label)}"
    )


def _digest_freq_keyboard(
    state: RuntimeState, *, chat_id: Optional[Any] = None
) -> Dict[str, Any]:
    """子菜单按钮：7 个预设档（0 / 30m / 1h / 3h / 6h / 12h / 24h）+ 返回。
    当前已选的档位前面加 ✓，给用户一眼反馈。"""
    lang = state.get_lang_for(chat_id) if chat_id is not None else state.lang
    view = state if lang == state.lang else dataclass_replace_lang(state, lang)
    current = state.summary_interval_sec

    def cell(secs: int, key: str) -> Dict[str, str]:
        label = t(view, key)
        if secs == current:
            label = f"✓ {label}"
        return {"text": label, "callback_data": f"dfreq:set:{secs}"}

    # 4 + 3 双行布局
    row1 = [cell(s, k) for s, k in DIGEST_FREQ_PRESETS[:4]]
    row2 = [cell(s, k) for s, k in DIGEST_FREQ_PRESETS[4:]]
    back_row = [{"text": t(view, "btn_dfreq_back"), "callback_data": "dfreq:back"}]
    return {"inline_keyboard": [row1, row2, back_row]}


def _blocked_list_text(state: RuntimeState, *, chat_id: Optional[Any] = None) -> str:
    """屏蔽列表子菜单的标题/说明。"""
    lang = state.get_lang_for(chat_id) if chat_id is not None else state.lang
    view = state if lang == state.lang else dataclass_replace_lang(state, lang)
    blocked = state.get_blocked_markets_for(chat_id)
    if not blocked:
        return f"{t(view, 'blocked_title')}\n\n{t(view, 'blocked_empty')}"
    return f"{t(view, 'blocked_title')}\n\n{t(view, 'blocked_hint')}"


def _blocked_list_keyboard(
    state: RuntimeState, *, chat_id: Optional[Any] = None
) -> Dict[str, Any]:
    """每个被屏蔽市场一行「❌ 标题」按钮（取消屏蔽）+ 清空 + 返回。"""
    lang = state.get_lang_for(chat_id) if chat_id is not None else state.lang
    view = state if lang == state.lang else dataclass_replace_lang(state, lang)
    blocked = state.get_blocked_markets_for(chat_id)
    rows: List[List[Dict[str, str]]] = []
    for token, title in list(blocked.items())[:20]:
        label = (title or token)[:64]
        rows.append([{"text": f"❌ {label}", "callback_data": f"ublk:{token}"}])
    if blocked:
        rows.append([{"text": t(view, "btn_blocked_clear"), "callback_data": "blk:clear"}])
    rows.append([{"text": t(view, "btn_dfreq_back"), "callback_data": "blk:back"}])
    return {"inline_keyboard": rows}


# 自定义输入提示里的标记文字。_handle_message 通过 reply_to_message 检测到
# 这串后把后续消息当作金额处理，因此别随意改字面。
CUSTOM_PROMPT_MARKER = "请输入自定义"


def _custom_prompt_markup() -> Dict[str, Any]:
    return {
        "force_reply": True,
        "input_field_placeholder": "如 2500",
        "selective": True,
    }


def _persistent_keyboard() -> Dict[str, Any]:
    """聊天框底部常驻按钮。点一下发送「菜单」，bot 当 /menu 处理。"""
    return {
        "keyboard": [[{"text": "菜单"}, {"text": "状态"}]],
        "is_persistent": True,
        "resize_keyboard": True,
    }


# 持久键盘按钮文本到内部命令的映射
KEYBOARD_ALIASES = {
    "菜单": "/menu",
    "menu": "/menu",
    "Menu": "/menu",
    "状态": "/status",
    "status": "/status",
    "Status": "/status",
    "测速": "/speed",
    "speed": "/speed",
    "Speed": "/speed",
    "盈亏榜": "/board",
    "排行榜": "/board",
    "看板": "/board",
    "board": "/board",
    "Board": "/board",
}


def _parse_amount(text: str) -> Optional[Decimal]:
    raw = text.strip().lstrip("$").replace(",", "").replace("_", "")
    if not raw:
        return None
    try:
        value = Decimal(raw)
    except InvalidOperation:
        return None
    if not (MIN_THRESHOLD_USDT <= value <= MAX_THRESHOLD_USDT):
        return None
    return value


# -------------------- /speed 测速 --------------------

SPEED_COOLDOWN_SEC = 5.0         # 同一个 chat 两次测速至少隔这么久（防连点）
SPEED_PROBE_TIMEOUT_SEC = 5.0    # 单个探测请求的时限
SPEED_TG_PROBES = 3              # 量 Telegram 往返时连发几个 getMe
SPEED_RTT_HIGH_SEC = 0.15        # 往返超过这个数，就提示"部署区域可能离得远"
# 量"查显示名"往返用的地址：公开的销毁地址，在 Predict 上没有资料，接口照常应答。
SPEED_PROBE_ADDRESS = "0x000000000000000000000000000000000000dEaD"


def _clock_offset(date_header: Optional[str], rtt: float) -> Optional[float]:
    """拿应答的 Date 头估一下本机时钟偏了多少秒（正数 = 本机快）。

    卡片上的"延迟"、/speed 里所有"成交 → …"的数字都是"本机时间 − 成交时间"，本机时钟
    不准它们就跟着不准。Date 只精确到秒，所以结果有 ±0.5s 的误差，只用来发现明显的偏差。
    """
    if not date_header:
        return None
    try:
        server = parsedate_to_datetime(date_header).timestamp()
    except Exception:
        return None
    return (time.time() - rtt / 2) - (server + 0.5)


def format_speed_report(lang: str, snap: Dict[str, Any]) -> str:
    """把 TelegramBot._speed_snapshot 收集的数字排成一条消息（中 / 英）。"""
    zh = lang == "zh"

    def L(cn: str, en: str) -> str:
        return cn if zh else en

    def sec(x: float) -> str:
        return f"{x:.2f}s"

    def ms(x: float) -> str:
        return f"{x * 1000:.0f}ms"

    lag = snap.get("feed_lag")
    rtt = snap.get("poll_rtt")
    tg_probe = snap.get("tg_probe")
    tg_rtt = snap.get("tg_rtt")
    name_wait = snap.get("name_wait")
    name_rtt = snap.get("name_rtt")
    alerts = snap.get("alerts") or {}
    quota = snap.get("quota")
    interval = float(snap.get("interval") or 0.0)
    interval_cfg = float(snap.get("interval_cfg") or 0.0)
    period = snap.get("poll_period")
    wait_cap = float(snap.get("name_wait_cap") or 0.0)
    chain = snap.get("chain")  # None = 没开链上直连
    chain_lag = chain.get("lag") if chain else None
    chain_rtt = chain.get("rtt") if chain else None
    chain_lead = chain.get("lead") if chain else None
    chain_interval = float(chain.get("interval") or 0.0) if chain else 0.0
    # 链上通道这会儿真的在出数：大单是它先发的，① 就按它的数字算
    chain_live = bool(
        chain and not chain.get("disabled") and chain.get("healthy") and chain_lag and chain_rtt
    )
    seen_lag = chain_lag if chain_live else lag

    title = L("⚡ <b>测速</b>", "⚡ <b>Speed test</b>")
    if snap.get("region"):
        title += f" · <code>{html.escape(str(snap['region']))}</code>"
    lines: List[str] = [title, ""]

    # ---- 一笔成交走完全程，每段花多久 ----
    lines.append(L("<b>成交 → 推送，每段花多久</b>", "<b>Trade → alert, stage by stage</b>"))
    if chain_live:
        lines.append(L(
            f"① 成交 → bot 读到：中位 <b>{sec(chain_lag['p50'])}</b>"
            f"（最快 {sec(chain_lag['min'])}，P90 {sec(chain_lag['p90'])}）· 链上直连",
            f"① Trade → seen: median <b>{sec(chain_lag['p50'])}</b>"
            f" (best {sec(chain_lag['min'])}, P90 {sec(chain_lag['p90'])}) · on-chain",
        ))
        versus: List[str] = []
        if lag:
            versus.append(L(
                f"同样的成交 Predict 接口要 {sec(lag['p50'])}",
                f"the Predict API takes {sec(lag['p50'])} for the same trades",
            ))
        if chain_lead:
            versus.append(L(
                f"链上早 中位 <b>{sec(chain_lead['p50'])}</b>",
                f"on-chain is <b>{sec(chain_lead['p50'])}</b> earlier (median)",
            ))
        if versus:
            lines.append("　 " + L("，", ", ").join(versus))
    elif lag:
        lines.append(L(
            f"① 成交 → bot 拉到：中位 <b>{sec(lag['p50'])}</b>"
            f"（最快 {sec(lag['min'])}，P90 {sec(lag['p90'])}）",
            f"① Trade → fetched: median <b>{sec(lag['p50'])}</b>"
            f" (best {sec(lag['min'])}, P90 {sec(lag['p90'])})",
        ))
    else:
        lines.append(L(
            "① 成交 → bot 拉到：还没有样本（刚启动，或这几分钟没有成交）",
            "① Trade → fetched: no samples yet (just started, or no trades lately)",
        ))

    if wait_cap <= 0:
        lines.append(L("② 等用户名：已设为不等", "② Name lookup wait: disabled"))
    elif name_wait:
        lines.append(L(
            f"② 等用户名：新钱包中位 <b>{ms(name_wait['p50'])}</b>"
            f"（最多等 {wait_cap:g}s）；名字在缓存里的不等",
            f"② Name lookup wait: new wallets median <b>{ms(name_wait['p50'])}</b>"
            f" (cap {wait_cap:g}s); cached names don't wait",
        ))
    elif name_rtt:
        lines.append(L(
            f"② 等用户名：新钱包约 <b>{ms(name_rtt['p50'])}</b>"
            f"（查一次的往返，最多等 {wait_cap:g}s）；名字在缓存里的不等",
            f"② Name lookup wait: about <b>{ms(name_rtt['p50'])}</b> for a new wallet"
            f" (one lookup, cap {wait_cap:g}s); cached names don't wait",
        ))
    else:
        lines.append(L(
            f"② 等用户名：只有新钱包等，最多 {wait_cap:g}s；名字在缓存里的不等",
            f"② Name lookup wait: new wallets only, cap {wait_cap:g}s",
        ))

    # ③ 优先用真实告警量到的"入队 → Telegram 确认"，没有就退到探测值
    send_sec: Optional[float] = None
    if alerts.get("n"):
        send_sec = alerts.get("send")
    if send_sec is None and tg_rtt:
        send_sec = tg_rtt["p50"]
    if send_sec is None and snap.get("placeholder") is not None:
        send_sec = float(snap["placeholder"])
    if send_sec is None and tg_probe:
        send_sec = tg_probe["p50"]
    if send_sec is not None:
        lines.append(L(
            f"③ 发到 Telegram：<b>{ms(send_sec)}</b>",
            f"③ Send to Telegram: <b>{ms(send_sec)}</b>",
        ))
    else:
        lines.append(L("③ 发到 Telegram：没量到", "③ Send to Telegram: not measured"))

    # bot 自己在 ① 里占的那一小块：平均等半个轮询间隔 + 应答回来的那半程
    poll_share: Optional[float] = None
    if chain_live:
        poll_share = max(chain_interval, float(chain.get("period") or 0.0)) / 2 + chain_rtt["p50"] / 2
    elif rtt and interval > 0:
        poll_share = max(interval, float(period or 0.0)) / 2 + rtt["p50"] / 2
    if seen_lag and send_sec is not None:
        # ①+③：名字已在缓存里的告警走的就是这两段；新钱包要再加上 ②
        total = seen_lag["p50"] + send_sec
        if poll_share is not None:
            row = L(
                f"合计 ①+③：中位约 <b>{sec(total)}</b>，其中 bot 自己只占约 <b>{ms(poll_share + send_sec)}</b>",
                f"Total ①+③: about <b>{sec(total)}</b> median, of which the bot itself is ~<b>{ms(poll_share + send_sec)}</b>",
            )
        else:
            row = L(
                f"合计 ①+③：中位约 <b>{sec(total)}</b>", f"Total ①+③: about <b>{sec(total)}</b> median",
            )
        if wait_cap > 0:
            row += L("；新钱包另加 ②", "; new wallets add ②")
        lines.append(row)
    if alerts.get("n"):
        named = int(alerts.get("named") or 0)
        measured = L(
            f"近 1 小时 {alerts['n']} 条告警实测"
            + (f"（{named} 条等了用户名）" if named else "")
            + f"：拉到 → 发出 中位 {ms(alerts['bot'])}",
            f"Last hour, {alerts['n']} alerts measured"
            + (f" ({named} waited for a name)" if named else "")
            + f": fetched → sent median {ms(alerts['bot'])}",
        )
        if alerts.get("e2e") is not None:
            measured += L(
                f"，成交 → 发出 中位 <b>{sec(alerts['e2e'])}</b>",
                f", trade → sent median <b>{sec(alerts['e2e'])}</b>",
            )
        lines.append(measured)
        if chain:
            via = int(alerts.get("via_chain") or 0)
            row = L(
                f"其中链上先发 {via} 条，接口发 {int(alerts['n']) - via} 条",
                f"{via} of them came from the chain, {int(alerts['n']) - via} from the API",
            )
            missed = int(chain.get("missed") or 0)
            if missed:
                row += L(
                    f"（有 {missed} 笔大单所在的市场 bot 还没见过，头一笔只能走接口）",
                    f" ({missed} big trades were in markets the bot hadn't seen yet — a market's first trade goes via the API)",
                )
            lines.append(row)
        if alerts.get("fanout") is not None:
            lines.append(L(
                f"发给所有订阅者：最慢的一次用了 {sec(alerts['fanout'])}",
                f"Fan-out to all subscribers: slowest run took {sec(alerts['fanout'])}",
            ))

    if snap.get("split"):
        lines.append(L(
            f"另有 {snap['split']} 条是拆单按整单推的：最后一笔成交后再等 {snap['split_wait']:g}s 才发，上面的耗时不含它们",
            f"{snap['split']} more were split orders alerted as a whole, sent {snap['split_wait']:g}s after the last"
            " fill; the timings above exclude them",
        ))
    if snap.get("failed"):
        lines.append(L(
            f"⚠️ 近 1 小时有 <b>{snap['failed']}</b> 条告警没发出去（连不上 Telegram、被限流或对方拒收，原因见日志），"
            "上面的耗时不含它们",
            f"⚠️ <b>{snap['failed']}</b> alerts in the last hour were not delivered (Telegram unreachable, rate limited"
            " or rejected; see the log). The timings above exclude them",
        ))

    if poll_share is not None and chain_live:
        lines.append("")
        lines.append(L(
            f"① 里 bot 读链只占约 <b>{ms(poll_share)}</b>（间隔 {chain_interval:g}s、节点往返 {ms(chain_rtt['p50'])}，各算一半），"
            "其余是新区块传到节点、能被读到之前的时间。",
            f"Of ①, reading the chain is only ~<b>{ms(poll_share)}</b> (half the {chain_interval:g}s interval + half the"
            f" {ms(chain_rtt['p50'])} round trip); the rest is the time a new block takes to reach the node.",
        ))
        lines.append(L(
            "成交时间只精确到秒，所以 ① 和卡片上的“延迟”平均虚高约 0.5s。",
            "Trade timestamps are whole seconds, so ① and the card's “delay” read ~0.5s high on average.",
        ))
    elif poll_share is not None:
        lines.append("")
        lines.append(L(
            f"① 里 bot 的轮询只占约 <b>{ms(poll_share)}</b>（间隔 {interval:g}s、往返 {ms(rtt['p50'])}，各算一半）。"
            "其余是 Predict 的出数延迟：成交后 1 秒多才出现在接口里，轮询再快也省不掉。",
            f"Of ①, polling is only ~<b>{ms(poll_share)}</b> (half the {interval:g}s interval + half the"
            f" {ms(rtt['p50'])} round trip). The rest is Predict's own publishing lag: a trade shows up"
            " in the API over a second after it happens — faster polling can't remove that.",
        ))
        lines.append(L(
            "成交时间只精确到秒，所以 ① 和卡片上的“延迟”平均虚高约 0.5s。",
            "Trade timestamps are whole seconds, so ① and the card's “delay” read ~0.5s high on average.",
        ))

    # ---- 网络 ----
    lines.append("")
    lines.append(L("<b>网络</b>", "<b>Network</b>"))
    http_t = str(snap.get("http_tg") or "")
    if rtt:
        row = L(
            f"Predict API：往返中位 <b>{ms(rtt['p50'])}</b>，P90 {ms(rtt['p90'])}",
            f"Predict API: round trip median <b>{ms(rtt['p50'])}</b>, P90 {ms(rtt['p90'])}",
        )
        if snap.get("cf_colo"):
            row += f" · Cloudflare {html.escape(str(snap['cf_colo']))}"
        lines.append(row)
    else:
        err = html.escape(str(snap.get("predict_error") or "?"))
        lines.append(L(f"Predict API：❌ 没量到（{err}）", f"Predict API: ❌ no reading ({err})"))
    if tg_probe:
        row = L(
            f"Telegram API：往返中位 <b>{ms(tg_probe['p50'])}</b>",
            f"Telegram API: round trip median <b>{ms(tg_probe['p50'])}</b>",
        )
        if http_t:
            row += f" · {http_t}"
        lines.append(row)
    else:
        err = html.escape(str(snap.get("tg_error") or "?"))
        lines.append(L(f"Telegram API：❌ 没量到（{err}）", f"Telegram API: ❌ no reading ({err})"))
    if chain:
        if chain.get("disabled"):
            why = html.escape(str(chain["disabled"]))
            lines.append(L(f"BNB 链节点：已停用（{why}）", f"BNB Chain node: disabled ({why})"))
        elif chain.get("healthy") and chain_rtt:
            row = L(
                f"BNB 链节点：往返中位 <b>{ms(chain_rtt['p50'])}</b>，P90 {ms(chain_rtt['p90'])}",
                f"BNB Chain node: round trip median <b>{ms(chain_rtt['p50'])}</b>, P90 {ms(chain_rtt['p90'])}",
            )
            if chain.get("period"):
                row += L(
                    f" · 每秒读 {1.0 / float(chain['period']):.1f} 次",
                    f" · {1.0 / float(chain['period']):.1f} reads/s",
                )
            if chain.get("mode") == "logs":
                row += " · eth_getLogs"
            lines.append(row)
        else:
            err = html.escape(str(chain.get("error") or L("还没连上", "not connected yet")))
            lines.append(L(
                f"BNB 链节点：❌ 这会儿不通（{err}），告警暂时只走 Predict 接口",
                f"BNB Chain node: ❌ unreachable ({err}); alerts fall back to the Predict API",
            ))
    # 按"最近这段时间平均多久发一个请求"折算，而不是数最近 60 秒发了几个：
    # 刚启动不满一分钟的时候，后者会把速率报低。
    per_sec = 1.0 / float(period) if period else int(snap.get("polls_60s") or 0) / 60.0
    row = L(
        f"轮询：每秒 {per_sec:.1f} 次（间隔 {interval:g}s）",
        f"Polling: {per_sec:.1f}/s (interval {interval:g}s)",
    )
    if quota and int(quota[0]) > 0:
        used = min(100, round(per_sec * 60 * 100 / int(quota[0])))
        row += L(
            f" · 限速 {quota[0]}/分，占用 {used}%",
            f" · limit {quota[0]}/min, {used}% used",
        )
    lines.append(row)
    late_rows = int(snap.get("late_rows") or 0)
    if late_rows:
        late_alerts = int(alerts.get("late") or 0)
        lines.append(L(
            f"晚入库的成交：近 1 小时 {late_rows} 笔排到了接口第一页后面（普通轮询看不到），靠深拉补到"
            + (f"，其中 {late_alerts} 笔发了告警" if late_alerts else ""),
            f"Late-listed trades: {late_rows} in the last hour landed below the API's first page"
            " (invisible to normal polls) and were picked up by the deep poll"
            + (f"; {late_alerts} of them were alerted" if late_alerts else ""),
        ))
    if snap.get("pending") or snap.get("dropped"):
        lines.append(L(
            f"出站队列：待发 {int(snap.get('pending') or 0)} 条，启动以来因积压丢弃 {int(snap.get('dropped') or 0)} 条",
            f"Outbox: {int(snap.get('pending') or 0)} queued, {int(snap.get('dropped') or 0)} dropped since start",
        ))

    # ---- 还能怎么快 ----
    tips: List[str] = []
    # 链上直连没开 / 没在干活：这一项值 1 秒左右，比下面哪一条都大，放最前面
    if chain is None:
        tips.append(L(
            "Predict 接口要在成交上链一秒多之后才出数，这是现在延迟的大头。设环境变量 "
            "<code>BSC_RPC_URL=https://bsc-dataseed.bnbchain.org</code> 开启链上直连："
            "bot 直接读官方交易所合约的成交日志，告警能再快 1 秒左右",
            "The Predict API only publishes a trade a second or more after it settles on-chain — most of the delay."
            " Set <code>BSC_RPC_URL=https://bsc-dataseed.bnbchain.org</code> to read the exchange contracts'"
            " trade logs directly: alerts arrive about 1s sooner",
        ))
    elif chain.get("disabled"):
        tips.append(L(
            "链上直连被停用了（原因见上），告警只走 Predict 接口；修好后重启 bot 才会重新启用",
            "On-chain reading was disabled (see above); alerts use the Predict API only until the bot restarts",
        ))
    elif not chain.get("healthy"):
        tips.append(L(
            "链上节点这会儿连不上，告警退回只走 Predict 接口（慢 1 秒左右），节点恢复后自动接上。"
            "一直这样的话换一个 BSC_RPC_URL",
            "The chain node is unreachable; alerts fall back to the Predict API (about 1s slower) and"
            " switch back automatically. If it persists, use another BSC_RPC_URL",
        ))
    if http_t and http_t != "HTTP/2":
        tips.append(L(
            f"到 Telegram 的连接是 {http_t}、没走 HTTP/2：确认依赖里装的是 httpx[http2]，否则并发的告警要各建各的连接",
            f"Telegram connection is {http_t}, not HTTP/2: make sure httpx[http2] is installed",
        ))
    if quota:
        limit = int(quota[0])
        if float(snap.get("interval_floor") or 0.0) > interval_cfg + 1e-9:
            tips.append(L(
                f"这把 key 限速 {limit}/分，撑不住 POLL_INTERVAL_SEC={interval_cfg:g}，轮询已自动放慢到 {interval:.2f}s 一次",
                f"This key allows {limit}/min, not enough for POLL_INTERVAL_SEC={interval_cfg:g}; polling was slowed to {interval:.2f}s",
            ))
        elif interval > 0.1 + 1e-9 and limit >= 1000:
            tips.append(L(
                f"POLL_INTERVAL_SEC 现在是 {interval:g}，调到 0.1 平均再快约 {ms((interval - 0.1) / 2)}"
                f"（限速 {limit}/分 只会用到 {600 * 100 // limit}%）",
                f"POLL_INTERVAL_SEC is {interval:g}; 0.1 would be ~{ms((interval - 0.1) / 2)} faster on average"
                f" (only {600 * 100 // limit}% of the {limit}/min limit)",
            ))
    if period and interval > 0 and float(period) > interval * 1.5 + 0.02:
        tips.append(L(
            f"实际每 {sec(float(period))} 才发出一次轮询，比设定的 {interval:g}s 慢：接口这会儿应答慢、或者刚失败过，轮询在等它",
            f"Polls actually go out every {sec(float(period))}, slower than the {interval:g}s target: the API is slow or was just failing",
        ))
    if chain and not chain.get("disabled") and chain.get("healthy"):
        if chain_rtt and chain_rtt["p50"] >= SPEED_RTT_HIGH_SEC:
            tips.append(L(
                f"到链上节点往返 {ms(chain_rtt['p50'])} 偏高：换一个离部署区域近的节点（BSC_RPC_URL），这个数每降 100ms，告警快约 50ms",
                f"Chain node round trip of {ms(chain_rtt['p50'])} is high: a node closer to the deploy region would help (BSC_RPC_URL)",
            ))
        if chain_lead and chain_lead["n"] >= 20 and chain_lead["p50"] < 0.3:
            tips.append(L(
                f"链上只比 Predict 接口早 {sec(chain_lead['p50'])}：这个节点拿到新区块偏慢，换一个节点试试",
                f"On-chain is only {sec(chain_lead['p50'])} ahead of the Predict API: this node gets new blocks late — try another",
            ))
    if chain and int(chain.get("orphans") or 0) > 0:
        tips.append(L(
            f"近 24 小时有 {int(chain['orphans'])} 条链上先发的告警，之后没在 Predict 接口里出现"
            "（可能是所在区块被重组丢掉、那笔单最后没成交，也可能只是接口没收录），详见日志里的 [chain]",
            f"{int(chain['orphans'])} on-chain alert(s) in the last 24h never showed up in the Predict API"
            " (their block may have been reorganised away, so the trade didn't happen — or the API just"
            " never listed it) — see [chain] in the logs",
        ))
    if rtt and rtt["p50"] >= SPEED_RTT_HIGH_SEC:
        if chain_live:
            tips.append(L(
                f"到 Predict 往返 {ms(rtt['p50'])} 偏高（多半是部署区域离得远）。现在大单走链上，它只拖慢新钱包查名字的那一次往返",
                f"Predict round trip of {ms(rtt['p50'])} is high (likely the deploy region). Alerts come from the chain now, so it only slows the name lookup for new wallets",
            ))
        else:
            tips.append(L(
                f"到 Predict 往返 {ms(rtt['p50'])} 偏高，多半是部署区域离得远。换个区域再 /speed 对比：这个数每降 100ms，告警快约 50ms，新钱包还要多省一次查名字的往返",
                f"Predict round trip of {ms(rtt['p50'])} is high — likely the deploy region. Try another region and compare /speed",
            ))
    if tg_probe and tg_probe["p50"] >= SPEED_RTT_HIGH_SEC:
        tips.append(L(
            f"到 Telegram 往返 {ms(tg_probe['p50'])} 偏高（Bot API 的机房一般认为在欧洲），这个数降多少，告警就快多少",
            f"Telegram round trip of {ms(tg_probe['p50'])} is high (the Bot API is generally hosted in Europe); every ms saved here is saved on each alert",
        ))
    if int(snap.get("dropped") or 0) > 0:
        tips.append(L(
            "有告警因为积压被丢弃过：某个 chat 被 Telegram 限流了（群 / 频道每分钟约 20 条），把它的阈值调高一些",
            "Some alerts were dropped from a backlog: a chat is being rate-limited by Telegram — raise its threshold",
        ))
    offset = snap.get("clock_offset")
    if offset is not None and abs(float(offset)) > 1.5:
        tips.append(L(
            f"本机时钟和 Telegram 服务器差了约 {float(offset):+.1f}s：上面所有“成交 →”的数字、卡片上的“延迟”都带着这个误差",
            f"This host's clock is off by about {float(offset):+.1f}s vs Telegram: every “trade →” figure above carries that error",
        ))
    if not tips:
        if chain_live and chain_lead:
            tips.append(L(
                f"告警已经走链上直连，比 Predict 接口早约 {sec(chain_lead['p50'])}；bot 这一侧没什么可再压的了",
                f"Alerts already come straight from the chain, about {sec(chain_lead['p50'])} ahead of the Predict API"
                " — nothing left to squeeze on the bot side",
            ))
        else:
            tips.append(L(
                "bot 这一侧没什么可再压的了",
                "Nothing left to squeeze on the bot side",
            ))
    lines.append("")
    lines.append(L("<b>还能怎么快</b>", "<b>What would make it faster</b>"))
    lines.extend(f"• {tip}" for tip in tips)
    return "\n".join(lines)


class TelegramBot:
    """Telegram 命令/菜单处理。长轮询 getUpdates，运行期改 RuntimeState 的阈值。"""

    def __init__(
        self,
        cfg: Config,
        state: RuntimeState,
        tg: Telegram,
        client: httpx.AsyncClient,
        predict: "Predict",
        feed: "Optional[ChainFeed]" = None,
        board: "Optional[leaderboard.Board]" = None,
    ) -> None:
        self.cfg = cfg
        self.state = state
        self.tg = tg
        self.client = client
        self.predict = predict
        self.feed = feed  # 链上直连（没开是 None）；/speed 读它的状态
        self.board = board  # 网页盈亏看板（没开是 None）；/board 读它
        self.base = tg.base
        # 命令可以来自任何 chat（私聊 / 群 / 主告警频道）；回复就地。
        # 主告警频道（cfg.tg_chat_id）只用作告警目的地。
        self._main_chat_id = str(cfg.tg_chat_id)
        # 写入类命令（改主频道的阈值 / 暂停 / 屏蔽、测试推送、摘要间隔、地址别名）只有这些 user_id 能用
        self._admins = admin_ids_of(cfg)
        # /speed 测速：放后台任务里跑（要发好几个探测请求，不能占着命令循环）。
        self._speed_lock = asyncio.Lock()         # 同一时刻只跑一轮探测，免得读数互相干扰
        self._speed_last: Dict[str, float] = {}   # chat → 上次测速的时刻（防连点）
        self._bg_tasks: "set[asyncio.Task[None]]" = set()
        # 每条 update 一个后台任务：不同 chat 之间并行，同一个 chat 内按到达顺序串行
        # （chat → [锁, 还有几条在排队/处理]，计数归零就把这项删掉，不会越攒越多）。
        self._update_locks: Dict[str, List[Any]] = {}

    def _is_admin(self, user_id: Any) -> bool:
        """是否允许执行写操作（见 admin_ids_of）。"""
        try:
            return int(user_id) in self._admins
        except (TypeError, ValueError):
            return False

    def _admin_only(self, text: str) -> str:
        """拒绝非管理员时的提示。一个管理员都没有的话，顺带说怎么设，不然部署的人不知道为什么改不了。
        （按钮的应答最多 200 个字，这里要短。）"""
        if self._admins:
            return text
        return text + "\n还没有管理员：在 Railway 变量 ALLOWED_USER_IDS 里填你的数字 ID（发 /whoami 可查），重新部署后生效。"

    def _t(self, chat_id: Any, key: str) -> str:
        """按"这个 chat 自己的语言"取翻译：主频道 = 全局语言，私聊 = 订阅者各自的语言。"""
        return tr(self.state.get_lang_for(chat_id), key)

    def _track_task(self, task: "asyncio.Task[None]") -> None:
        """后台任务登记到 _bg_tasks（保住引用、退出时统一收尾）；结束时自动移除，
        没兜住的异常记日志（不然只会在进程退出时冒出一句 never retrieved）。"""
        self._bg_tasks.add(task)
        task.add_done_callback(self._bg_task_done)

    def _bg_task_done(self, task: "asyncio.Task[None]") -> None:
        self._bg_tasks.discard(task)
        if task.cancelled():
            return
        exc = task.exception()
        if exc is not None:
            LOG.error("Telegram 后台任务异常退出: %r", exc, exc_info=exc)

    @staticmethod
    def _update_chat_key(update: Dict[str, Any]) -> str:
        """update 属于哪个 chat（同一个 chat 的 update 串行处理）。"""
        msg = update.get("message")
        if isinstance(msg, dict):
            return str((msg.get("chat") or {}).get("id", "?"))
        cb = update.get("callback_query")
        if isinstance(cb, dict):
            chat_id = ((cb.get("message") or {}).get("chat") or {}).get("id")
            if chat_id is None:  # 内联消息上的按钮没有 message：按点按钮的人分
                chat_id = "u" + str((cb.get("from") or {}).get("id", "?"))
            return str(chat_id)
        return "?"

    def _dispatch_update(self, update: Dict[str, Any]) -> None:
        """把一条 update 交给后台任务处理，立刻返回。以前在长轮询循环里逐条 await：某个 chat
        被 Telegram 限流时，等 retry_after 会把所有人的命令和按钮都卡住 10~40 秒。"""
        key = self._update_chat_key(update)
        entry = self._update_locks.get(key)
        if entry is None:
            entry = self._update_locks[key] = [asyncio.Lock(), 0]
        entry[1] += 1
        self._track_task(asyncio.create_task(self._process_update(key, entry, update)))

    async def _process_update(self, key: str, entry: List[Any], update: Dict[str, Any]) -> None:
        # 命令应答 / 按钮回调遇到限流最多等 TG_INTERACTIVE_MAX_WAIT_SEC，等不起就放弃这条回复
        _TG_MAX_WAIT.set(TG_INTERACTIVE_MAX_WAIT_SEC)
        _TG_REPLYING.set(True)
        try:
            async with entry[0]:
                await self._handle_update(update)
        except asyncio.CancelledError:
            raise
        except Exception:
            LOG.exception("处理 Telegram update 出错")
        finally:
            entry[1] -= 1
            if entry[1] <= 0 and self._update_locks.get(key) is entry:
                del self._update_locks[key]

    async def _shutdown_bg_tasks(self) -> None:
        """退出时：正在处理的命令给一小段时间做完（用户最后一次改阈值别丢），然后全部取消并等它们收尾。"""
        tasks = list(self._bg_tasks)
        if not tasks:
            return
        try:
            _, pending = await asyncio.wait(tasks, timeout=UPDATE_SHUTDOWN_GRACE_SEC)
        except asyncio.CancelledError:
            for task in tasks:
                task.cancel()
            raise
        for task in pending:
            task.cancel()
        if pending:
            await asyncio.gather(*pending, return_exceptions=True)
            LOG.info("[telegram] 退出时取消了 %d 个还没处理完的命令 / 后台任务", len(pending))

    async def run(self, stop: asyncio.Event) -> None:
        LOG.info("Telegram 命令机器人启动，主告警 chat_id=%s（命令接受来自任意 chat）", self._main_chat_id)
        try:
            await self._run(stop)
        finally:
            await self._shutdown_bg_tasks()

    async def _run(self, stop: asyncio.Event) -> None:
        await self._prepare()

        # 从持久化的 runtime state 恢复 offset，避免重启后重新处理 24h 内的旧命令。
        offset = self.state.telegram_offset
        if offset:
            LOG.info("Telegram 长轮询从 offset=%d 续跑", offset)
        long_poll_timeout = 25
        # 长轮询要求 HTTP 超时大于 polling timeout
        http_timeout = httpx.Timeout(long_poll_timeout + 10)
        health = self.tg.perf.health

        while not stop.is_set():
            try:
                resp = await self.client.get(
                    f"{self.base}/getUpdates",
                    params={
                        "timeout": long_poll_timeout,
                        "offset": offset,
                        "allowed_updates": json.dumps(["message", "callback_query"]),
                    },
                    timeout=http_timeout,
                )
            except Exception as exc:
                LOG.warning("Telegram getUpdates 网络异常: %s", exc)
                health.tg_error = (f"网络异常 {type(exc).__name__}", f"network error {type(exc).__name__}")
                try:
                    await asyncio.wait_for(stop.wait(), timeout=3)
                except asyncio.TimeoutError:
                    pass
                continue

            try:
                payload = resp.json()
            except Exception:
                LOG.warning(
                    "Telegram getUpdates 返回非 JSON status=%s body=%s",
                    resp.status_code,
                    resp.text[:300],
                )
                health.tg_error = (f"HTTP {resp.status_code}",) * 2
                await asyncio.sleep(3)
                continue

            if not payload.get("ok"):
                code = payload.get("error_code")
                desc = payload.get("description", "")
                if code == 409:
                    health.note_tg_ok()  # 命令收不到，但 Telegram 连得上、token 也对，告警照发
                    LOG.warning(
                        "Telegram getUpdates 冲突 409：另一个实例占着轮询，或 webhook 还在生效。"
                        "正在重新尝试 deleteWebhook。详情：%s",
                        desc,
                    )
                    await self._delete_webhook()
                elif code == 401:
                    LOG.error("Telegram token 无效（401），命令机器人退出。检查 TG_BOT_TOKEN。")
                    health.tg_error = ("token 无效 401，检查 TG_BOT_TOKEN", "invalid token (401), check TG_BOT_TOKEN")
                    return
                else:
                    LOG.warning("Telegram getUpdates 错误 %s: %s", code, desc)
                    health.tg_error = (f"HTTP {code}",) * 2
                try:
                    await asyncio.wait_for(stop.wait(), timeout=3)
                except asyncio.TimeoutError:
                    pass
                continue

            health.note_tg_ok()
            updates = payload.get("result") or []
            for update in updates:
                offset = int(update.get("update_id", 0)) + 1
                # 先把 offset 记进内存再处理：进程在处理中途被停掉（部署时的 SIGTERM）时，
                # 退出前的最后一次 persist 会带上它，重启后不会把这条 update 再执行一遍
                # ——"暂停/恢复""屏蔽"这类开关型按钮重放一次就等于被悄悄翻回去了。
                self.state.telegram_offset = offset
                # 交给后台任务：同一个 chat 内按顺序处理，不同 chat 互不等待
                self._dispatch_update(update)

            # 拿到一批就把 offset 记下（persist 会合并写盘，退出时 main() 还会强制落盘一次）。
            if updates:
                self.state.persist()

            # 背压：在途的命令处理太多（多半是 Telegram 整体变慢）就先别拉新的
            while len(self._bg_tasks) >= UPDATE_MAX_IN_FLIGHT and not stop.is_set():
                await asyncio.wait(
                    list(self._bg_tasks), timeout=1.0, return_when=asyncio.FIRST_COMPLETED,
                )

    async def _prepare(self) -> None:
        # webhook 和 getUpdates 互斥。bot 之前设过 webhook 会让 getUpdates 一直 409。
        await self._delete_webhook()

        # 在 Telegram 里登记命令，输入 / 时会有补全提示，新用户更容易发现菜单。
        try:
            resp = await self.client.post(
                f"{self.base}/setMyCommands",
                json={
                    # 这里只挂"主流程入口"，少而精；阈值/订阅/别名等都从 /menu 里走。
                    # /set_match /unsubscribe /label /labels /unlabel /subscribers /status
                    # 仍然可用，只是不在 / 自动补全里露出，避免菜单太长。
                    "commands": [
                        {"command": "menu", "description": "打开监控菜单"},
                        {"command": "summary", "description": "查看当前窗口摘要"},
                        {"command": "speed", "description": "测速：成交到推送各环节花多久"},
                        {"command": "board", "description": "今日盈亏榜（胜率、市场类型、网页看板）"},
                        {"command": "dfreq", "description": "汇总推送频率（点按钮选 30m / 1h / 关闭…）"},
                        {"command": "pause", "description": "暂停推送（DM 改自己 / 主频道 admin）"},
                        {"command": "resume", "description": "恢复推送"},
                        {"command": "whoami", "description": "查看自己的 user_id"},
                        {"command": "help", "description": "查看帮助"},
                    ]
                },
                timeout=httpx.Timeout(10),
            )
            if resp.status_code == 200 and resp.json().get("ok"):
                LOG.info("Telegram 命令列表已注册")
        except Exception as exc:
            LOG.warning("setMyCommands 失败（不影响功能）: %s", exc)

    async def _delete_webhook(self) -> None:
        try:
            resp = await self.client.post(
                f"{self.base}/deleteWebhook",
                json={"drop_pending_updates": False},
                timeout=httpx.Timeout(10),
            )
            if resp.status_code == 200 and resp.json().get("ok"):
                LOG.info("Telegram webhook 已清空（如有）")
        except Exception as exc:
            LOG.warning("deleteWebhook 失败（可忽略）: %s", exc)

    async def _handle_update(self, update: Dict[str, Any]) -> None:
        if "message" in update:
            await self._handle_message(update["message"])
        elif "callback_query" in update:
            await self._handle_callback(update["callback_query"])

    async def _handle_message(self, msg: Dict[str, Any]) -> None:
        chat = msg.get("chat") or {}
        chat_id = chat.get("id")
        chat_type = chat.get("type")
        text = (msg.get("text") or "").strip()
        from_user = msg.get("from") or {}
        user_id = from_user.get("id")
        user_label = from_user.get("username") or from_user.get("first_name") or user_id

        is_admin = self._is_admin(user_id)
        is_main = self.state.is_main_chat(chat_id)
        # 命令在哪发的就回哪。私聊 → 私聊回复，群里 → 群里回复。
        src = chat_id

        # 私聊或非主频道首次发任何命令 → 自动注册订阅者，初始阈值 = 全局
        if not is_main and chat_type == "private" and (text.startswith("/") or text in KEYBOARD_ALIASES):
            self.state.upsert_subscriber(chat_id)
            self.state.persist()

        # 自定义阈值的 force_reply 回填
        reply_to = msg.get("reply_to_message")
        if (
            isinstance(reply_to, dict)
            and (reply_to.get("from") or {}).get("is_bot")
            and CUSTOM_PROMPT_MARKER in (reply_to.get("text") or "")
            and not text.startswith("/")
            and text not in KEYBOARD_ALIASES
        ):
            # 主频道：要 admin（改全局）；私聊：用户改自己的（无需 admin）
            if is_main and not is_admin:
                await self.tg.send(self._admin_only("⛔ 仅管理员可改全局阈值。"), chat_id=src)
                return
            await self._set_threshold(text, reply_chat_id=src, target_chat_id=chat_id)
            LOG.info(
                "%s 改了%s阈值 -> %s",
                "admin" if is_main else "subscriber", "全局" if is_main else "私聊", text,
            )
            return

        # 持久键盘按钮发回来的是纯文本（如「菜单」），转成对应命令处理。
        if text in KEYBOARD_ALIASES:
            text = KEYBOARD_ALIASES[text]

        if not text.startswith("/"):
            return

        LOG.info(
            "收到命令 chat=%s(type=%s%s) user=%s(id=%s) text=%r admin=%s",
            chat_id, chat_type, " main" if is_main else "",
            user_label, user_id, text[:80], is_admin,
        )

        head, _, tail = text.partition(" ")
        # 兼容 "/set_match@MyBot 1000"
        cmd = head.split("@", 1)[0].lower()
        arg = tail.strip()

        # 主频道里 /set_match / /set_summary / /pause / /resume 需要 admin。
        # 私聊里这些命令是改"自己的"，不要 admin 检查。
        admin_only_cmds = {"/set_summary"}
        main_chat_admin_cmds = {"/set_match", "/pause", "/resume"}
        if cmd in admin_only_cmds and not is_admin:
            await self.tg.send(
                self._admin_only(f"⛔ 仅管理员可执行此命令。当前 user_id=<code>{user_id}</code>。"),
                chat_id=src,
            )
            LOG.warning("非管理员尝试 %s: user=%s id=%s", cmd, user_label, user_id)
            return
        if cmd in main_chat_admin_cmds and is_main and not is_admin:
            await self.tg.send(
                self._admin_only("⛔ 仅管理员可在主频道执行此命令。私聊 bot 调你自己的不需要管理员权限。"),
                chat_id=src,
            )
            return

        if cmd == "/start":
            await self.tg.send(
                _menu_text(self.state, chat_id=chat_id),
                reply_markup=_persistent_keyboard(),
                chat_id=src,
            )
        elif cmd == "/menu":
            await self.tg.send(
                _menu_text(self.state, chat_id=chat_id),
                reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                chat_id=src,
            )
        elif cmd == "/status":
            await self.tg.send(
                _menu_text(self.state, chat_id=chat_id)
                + "\n\n" + health_status_text(self.tg.perf.health, self.state.get_lang_for(chat_id)),
                reply_markup=_persistent_keyboard(),
                chat_id=src,
            )
        elif cmd == "/whoami":
            scope = "全局（主告警频道）" if is_main else "私聊订阅"
            my_threshold = self.state.get_threshold_for(chat_id)
            await self.tg.send(
                f"你的 Telegram user_id：<code>{user_id}</code>\n"
                f"用户名：<code>{html.escape(str(user_label))}</code>\n"
                f"管理员权限：<b>{'✅ 是' if is_admin else self._admin_only('❌ 否')}</b>\n"
                f"当前 chat 类型：{scope}\n"
                f"chat 阈值：<b>${fmt_decimal(my_threshold, 2)} USDT</b>",
                chat_id=src,
            )
        elif cmd == "/lang":
            wanted = arg.strip().lower()
            new_lang: Optional[str] = None
            if wanted in {"zh", "cn", "chinese", "中文"}:
                new_lang = "zh"
            elif wanted in {"en", "english", "英文"}:
                new_lang = "en"
            if new_lang is None:
                cur = self.state.get_lang_for(chat_id)
                await self.tg.send(
                    f"Current language: <b>{cur}</b>\n"
                    "Usage: <code>/lang zh</code> or <code>/lang en</code>",
                    chat_id=src,
                )
            else:
                if is_main:
                    self.state.lang = new_lang
                else:
                    self.state.upsert_subscriber(chat_id, lang=new_lang)
                self.state.persist()
                # 用更新后的语言回应
                await self.tg.send(t(dataclass_replace_lang(self.state, new_lang), "lang_switched"), chat_id=src)
        elif cmd == "/set_match":
            await self._set_threshold(arg, reply_chat_id=src, target_chat_id=chat_id)
            LOG.info(
                "%s (id=%s) /set_match -> %s on chat %s",
                user_label, user_id, arg, chat_id,
            )
        elif cmd == "/unsubscribe":
            if is_main:
                await self.tg.send("主频道不可退订。", chat_id=src)
            elif self.state.remove_subscriber(chat_id):
                self.state.persist()
                await self.tg.send("✅ 已退订，不再向你私聊推送大单。", chat_id=src)
            else:
                await self.tg.send("你当前没有订阅记录。", chat_id=src)
        elif cmd == "/summary":
            await self._send_summary(reply_chat_id=src)
        elif cmd in ("/speed", "/ping"):
            if not self._start_speed_test(src):
                await self.tg.send(self._t(chat_id, "speed_busy"), chat_id=src)
        elif cmd in ("/board", "/pnl", "/leaderboard"):
            await self._send_board(chat_id, src, user_id=user_id, private=chat_type == "private")
        elif cmd == "/dfreq":
            # 直接弹汇总频率子菜单（用按钮选档位，不用记 /set_summary 语法）
            await self.tg.send(
                _digest_freq_text(self.state, chat_id=chat_id),
                reply_markup=_digest_freq_keyboard(self.state, chat_id=chat_id),
                chat_id=src,
            )
        elif cmd == "/set_summary":
            await self._handle_set_summary(arg, reply_chat_id=src)
        elif cmd == "/subscribers":
            # admin 才能查看订阅列表
            if not is_admin:
                await self.tg.send(self._admin_only("⛔ 仅管理员"), chat_id=src)
                return
            await self._send_subscriber_list(reply_chat_id=src)
        elif cmd in ("/label", "/unlabel"):
            # 别名是全局共享的，会优先显示在主频道的告警卡片上：只让管理员改，
            # 免得陌生人私聊 bot 就能把大户改名成 "SCAM" 或冒充身份。/labels 查看不受限。
            if not is_admin:
                await self.tg.send(
                    self._admin_only(
                        self._t(chat_id, "label_admin_only_fmt").format(user_id=html.escape(str(user_id))),
                    ),
                    chat_id=src,
                )
                LOG.warning("非管理员尝试 %s: user=%s id=%s", cmd, user_label, user_id)
                return
            if cmd == "/label":
                await self._handle_label(arg, reply_chat_id=src)
            else:
                await self._handle_unlabel(arg, reply_chat_id=src)
        elif cmd == "/labels":
            await self._handle_labels_list(reply_chat_id=src)
        elif cmd == "/blocked":
            await self.tg.send(
                _blocked_list_text(self.state, chat_id=chat_id),
                reply_markup=_blocked_list_keyboard(self.state, chat_id=chat_id),
                chat_id=src,
            )
        elif cmd == "/pause":
            await self._handle_pause(
                paused=True, target_chat_id=chat_id, reply_chat_id=src,
                is_main=is_main, is_admin=is_admin,
            )
        elif cmd == "/resume":
            await self._handle_pause(
                paused=False, target_chat_id=chat_id, reply_chat_id=src,
                is_main=is_main, is_admin=is_admin,
            )
        elif cmd == "/help":
            await self.tg.send(
                self._t(chat_id, "help_text"),
                reply_markup=_persistent_keyboard(),
                chat_id=src,
            )
        # /test 命令已废弃（按用户要求清理"测试功能"）。_send_test_alert 方法
        # 保留在代码里以备调试用，不再在命令路由里挂出来。

    async def _handle_callback(self, cb: Dict[str, Any]) -> None:
        cb_id = cb.get("id", "")
        chat_id = ((cb.get("message") or {}).get("chat") or {}).get("id")
        chat_type = ((cb.get("message") or {}).get("chat") or {}).get("type", "")
        from_user = cb.get("from") or {}
        user_id = from_user.get("id")
        user_label = from_user.get("username") or from_user.get("first_name") or user_id

        data = cb.get("data") or ""
        message_id = (cb.get("message") or {}).get("message_id")
        src = chat_id
        is_main = self.state.is_main_chat(chat_id)

        # 私聊里点按钮也算自动注册一次
        if not is_main and chat_type == "private":
            self.state.upsert_subscriber(chat_id)
            self.state.persist()

        # 刷新：只读，谁都能点
        if data == "refresh":
            await self.tg.answer_callback_query(cb_id, "✓")
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return

        # 摘要按钮：任何人可点；在源 chat 里直接发当前窗口摘要
        if data == "summary":
            await self.tg.answer_callback_query(cb_id, "✓")
            await self._send_summary(reply_chat_id=src)
            return

        # 盈亏榜：只读，谁都能点；榜单另发一条消息
        if data == "board":
            await self.tg.answer_callback_query(cb_id, "✓")
            await self._send_board(chat_id, src, user_id=user_id, private=chat_type == "private")
            return

        # 测速：只读，谁都能点；结果另发一条消息
        if data == "speed":
            started = self._start_speed_test(src)
            await self.tg.answer_callback_query(
                cb_id, "⏱" if started else self._t(chat_id, "speed_busy"),
            )
            return

        # 切换语言：在 DM 里只翻 sub.lang；在主频道翻 state.lang
        if data == "lang:toggle":
            if is_main:
                self.state.lang = "en" if self.state.lang == "zh" else "zh"
                new_lang = self.state.lang
            else:
                cur = self.state.get_lang_for(chat_id)
                new_lang = "en" if cur == "zh" else "zh"
                self.state.upsert_subscriber(chat_id, lang=new_lang)
            self.state.persist()
            await self.tg.answer_callback_query(
                cb_id,
                t(dataclass_replace_lang(self.state, new_lang), "lang_switched"),
            )
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return

        # 测试推送：仅 admin
        if data == "test":
            if not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ admin only"))
                return
            await self.tg.answer_callback_query(cb_id, "✓")
            await self._send_test_alert(reply_chat_id=src)
            return

        # 汇总频率子菜单：打开 / 返回 任意人都可以；改值要 admin（这是全局设置）。
        if data == "dfreq:open":
            await self.tg.answer_callback_query(cb_id, "✓")
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _digest_freq_text(self.state, chat_id=chat_id),
                    reply_markup=_digest_freq_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return
        if data == "dfreq:back":
            await self.tg.answer_callback_query(cb_id, "✓")
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return
        if data.startswith("dfreq:set:"):
            # 全局设置 → 任意 chat 改都需要 admin（保持跟 /set_summary 一致）
            if not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可改汇总频率"))
                return
            try:
                secs = int(data.split(":", 2)[2])
            except (ValueError, IndexError):
                secs = -1
            # callback_data 是客户端传回来的，不能当成"一定是我们按钮上那几个值"：
            # 只接受预设档位，否则改包发个 dfreq:set:1 就能让摘要每 10 秒刷一次主频道。
            if secs not in {preset for preset, _ in DIGEST_FREQ_PRESETS}:
                await self.tg.answer_callback_query(cb_id, "无效操作")
                return
            self.state.summary_interval_sec = secs
            # 重置基线：用户"打开"汇总后第一次推送只算激活后的成交，不带历史
            self.state.reset_summary_baseline()
            self.state.persist()
            if secs == 0:
                ack = self._t(chat_id, "dfreq_set_off_ok")
            else:
                ack = self._t(chat_id, "dfreq_set_ok_fmt").format(
                    label=_format_duration_label(secs, self.state.get_lang_for(chat_id)),
                )
            LOG.info(
                "[dfreq] summary_interval_sec → %ds by user=%s(id=%s)",
                secs, user_label, user_id,
            )
            await self.tg.answer_callback_query(cb_id, "✓")
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            await self.tg.send(ack, chat_id=src)
            return

        # 切换交易者展示模式：主频道改全局（要 admin），DM 改自己（不要 admin）
        if data == "namedisp:toggle":
            if is_main and not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可改全局显示"))
                return
            cur = self.state.get_name_display_for(chat_id)
            new_mode = "addr" if cur == "name" else "name"
            self.state.set_name_display_for(chat_id, new_mode)
            self.state.persist()
            ack = "✓ 👤 用户名" if new_mode == "name" else "✓ 🆔 地址"
            await self.tg.answer_callback_query(cb_id, ack)
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return

        # 暂停 / 恢复推送：主频道改全局（要 admin），DM 改自己（不要 admin）
        if data == "pause:toggle":
            if is_main and not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可暂停全局推送"))
                return
            cur = self.state.is_paused_for(chat_id)
            self.state.set_paused_for(chat_id, not cur)
            # 主频道从"暂停"恢复 → 重置汇总基线，下次 auto-summary 不带暂停期间的成交
            if is_main and cur and not self.state.paused:
                self.state.reset_summary_baseline()
            self.state.persist()
            await self.tg.answer_callback_query(
                cb_id, "⏸ 已暂停" if not cur else "▶️ 已恢复",
            )
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return

        # ---- 市场屏蔽 ----
        # 打开屏蔽列表子菜单（只读，任何人可看自己的列表）
        if data == "blk:list":
            await self.tg.answer_callback_query(cb_id, "✓")
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _blocked_list_text(self.state, chat_id=chat_id),
                    reply_markup=_blocked_list_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return
        if data == "blk:back":
            await self.tg.answer_callback_query(cb_id, "✓")
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _menu_text(self.state, chat_id=chat_id),
                    reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return
        if data == "blk:clear":
            # 主频道清空全局屏蔽要 admin；DM 清自己的不需要
            if is_main and not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可改全局屏蔽"))
                return
            self.state.clear_blocked_for(chat_id)
            self.state.persist()
            await self.tg.answer_callback_query(cb_id, self._t(chat_id, "blocked_cleared"))
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _blocked_list_text(self.state, chat_id=chat_id),
                    reply_markup=_blocked_list_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return
        if data.startswith("ublk:"):
            # 从列表里取消屏蔽某市场
            if is_main and not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可改全局屏蔽"))
                return
            token = data.split(":", 1)[1]
            self.state.unblock_token_for(chat_id, token)
            self.state.persist()
            await self.tg.answer_callback_query(cb_id, self._t(chat_id, "blocked_ack_off"))
            if message_id:
                await self.tg.edit_message(
                    message_id,
                    _blocked_list_text(self.state, chat_id=chat_id),
                    reply_markup=_blocked_list_keyboard(self.state, chat_id=chat_id),
                    chat_id=src,
                )
            return
        if data.startswith("blk:"):
            # 巨鲸卡片上的「屏蔽 / 取消屏蔽该市场」开关
            if is_main and not self._is_admin(user_id):
                await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可改全局屏蔽"))
                return
            token = data.split(":", 1)[1]
            if self.state.is_token_blocked_for(chat_id, token):
                self.state.unblock_token_for(chat_id, token)
                now_blocked = False
                ack = self._t(chat_id, "blocked_ack_off")
            else:
                title = self.state.market_meta.get(token, "")
                self.state.block_token_for(chat_id, token, title)
                now_blocked = True
                ack = self._t(chat_id, "blocked_ack_on")
            self.state.persist()
            await self.tg.answer_callback_query(cb_id, ack)
            # 就地翻转卡片上那颗按钮的文案（保留其它 url 按钮）
            if message_id:
                existing = (cb.get("message") or {}).get("reply_markup") or {}
                kb = existing.get("inline_keyboard")
                if isinstance(kb, list):
                    # 卡片本身是按这个 chat 的语言渲染的，翻转按钮时也得用同一种语言
                    new_label = self._t(
                        chat_id,
                        "btn_unblock_market" if now_blocked else "btn_block_market",
                    )
                    for row in kb:
                        for btn in row:
                            if btn.get("callback_data") == data:
                                btn["text"] = new_label
                    await self.tg.edit_message_reply_markup(
                        message_id, {"inline_keyboard": kb}, chat_id=src,
                    )
            return

        # 其它写操作（改阈值）：主频道里要 admin；DM 里改自己的不要 admin
        if is_main and not self._is_admin(user_id):
            LOG.warning(
                "非管理员尝试改全局阈值（callback）user=%s id=%s data=%r",
                user_label, user_id, data,
            )
            await self.tg.answer_callback_query(cb_id, self._admin_only("⛔ 仅管理员可改全局阈值"))
            return

        if data == "custom:match":
            await self.tg.answer_callback_query(cb_id, "输入成交阈值")
            await self.tg.send(
                f"💰 {CUSTOM_PROMPT_MARKER}成交阈值（USDT 数字，如 2500，最低 ${int(MIN_THRESHOLD_USDT)}）。\n"
                "回复这条消息即可，发送 /menu 取消。",
                reply_markup=_custom_prompt_markup(),
                chat_id=src,
            )
            return

        kind, _, raw_amount = data.partition(":")
        amount = _parse_amount(raw_amount)
        if kind != "match" or amount is None:
            await self.tg.answer_callback_query(cb_id, "无效操作")
            return

        # 主频道改全局；DM 改私有
        if is_main:
            self.state.threshold_usdt = amount
            # 改了阈值 → 重置汇总基线，下一次 auto-summary 不带旧门槛下的历史
            self.state.reset_summary_baseline()
            self.state.persist()
            scope_label = "global"
        else:
            self.state.upsert_subscriber(chat_id, threshold_usdt=amount)
            self.state.persist()
            scope_label = "private"

        LOG.info(
            "callback %s -> %s by user=%s(id=%s) scope=%s",
            kind, amount, user_label, user_id, scope_label,
        )
        await self.tg.answer_callback_query(cb_id, f"✓ ${int(amount):,}")
        if message_id:
            await self.tg.edit_message(
                message_id,
                _menu_text(self.state, chat_id=chat_id),
                reply_markup=_menu_keyboard(self.state, chat_id=chat_id),
                chat_id=src,
            )

    # ---------- /board 盈亏榜 ----------

    def _is_board_admin(self, user_id: Any) -> bool:
        """网页看板的管理员：必须明写在 ALLOWED_USER_IDS 里（bot 命令的管理员见 admin_ids_of）。"""
        try:
            return int(user_id) in self.cfg.allowed_user_ids
        except (TypeError, ValueError):
            return False

    @property
    def board_password_on(self) -> bool:
        """开了密码登录（BOARD_PASSWORD 够长；太短的看板那边不收）。"""
        return leaderboard is not None and len(self.cfg.board_password) >= leaderboard.PASSWORD_MIN_LEN

    def board_login_url(self, user_id: Any) -> str:
        """给这个管理员的网页登录链接（15 分钟内有效）。没有公网地址返回空串。"""
        base = self.cfg.board_public_url
        if not base or leaderboard is None:
            return ""
        token = leaderboard.sign_token(board_secret_of(self.cfg), "login", int(user_id), leaderboard.LOGIN_TTL_SEC)
        return f"{base}/login?t={token}"

    async def _send_board(self, chat_id: Any, reply_chat_id: Any, *, user_id: Any, private: bool) -> None:
        """今日盈利榜前 10（带胜率和主要市场类型）。网页只对管理员开放：登录链接只在管理员和
        bot 的私聊里发（群里、频道里发出来别人也能点）。"""
        if self.board is None:
            await self.tg.send(self._t(chat_id, "board_off"), chat_id=reply_chat_id)
            return
        lang = self.state.get_lang_for(chat_id)
        try:
            text = await self.board.telegram_text(10, lang=lang)
        except Exception:
            LOG.exception("[board] 生成 Telegram 榜单出错")
            text = "⚠️ 盈亏榜暂时出不来，稍后再试" if lang == "zh" else "⚠️ Leaderboard unavailable, try again later"
        if self._is_board_admin(user_id):
            if not private:
                text += "\n\n" + self._t(chat_id, "board_login_dm")
            elif not self.cfg.board_public_url:
                text += "\n\n<i>" + self._t(chat_id, "board_no_url") + "</i>"
            else:
                url = self.board_login_url(user_id)
                text += "\n\n" + self._t(chat_id, "board_login").format(
                    url=html.escape(url, quote=True), home=html.escape(self.cfg.board_public_url))
                LOG.info("[board] 给管理员 %s 发了网页登录链接", user_id)
        elif not self.cfg.allowed_user_ids and private and (self._is_admin(user_id) or not self._admins):
            # 没设管理员名单：开了密码登录就给网址，没开就说怎么开网页。一个管理员都没有时谁问都说，
            # 不然部署的人自己也看不到
            if not self.board_password_on:
                text += "\n\n" + self._t(chat_id, "board_need_admins")
            elif self.cfg.board_public_url:
                text += "\n\n" + self._t(chat_id, "board_password").format(
                    home=html.escape(self.cfg.board_public_url))
            else:
                text += "\n\n<i>" + self._t(chat_id, "board_no_url") + "</i>"
        await self.tg.send(text, chat_id=reply_chat_id)

    # ---------- /speed 测速 ----------

    def _start_speed_test(self, chat_id: Any) -> bool:
        """起一个后台测速任务，结果发回 chat_id。同一个 chat 短时间内重复点返回 False、不再起。"""
        key = str(chat_id)
        now = time.monotonic()
        if now - self._speed_last.get(key, -SPEED_COOLDOWN_SEC) < SPEED_COOLDOWN_SEC:
            return False
        if len(self._speed_last) > 500:
            self._speed_last = {
                k: ts for k, ts in self._speed_last.items() if now - ts < SPEED_COOLDOWN_SEC
            }
        self._speed_last[key] = now
        self._track_task(asyncio.create_task(self._run_speed_test(chat_id)))
        return True

    async def _run_speed_test(self, chat_id: Any) -> None:
        try:
            lang = self.state.get_lang_for(chat_id)
            # 先发一条"测速中"占位，量到的顺便就是"往这个 chat 真发一条消息"要多久
            started = time.monotonic()
            message_id = await self.tg.send(tr(lang, "speed_running"), chat_id=chat_id)
            if message_id is None:
                return  # 这个 chat 发不进去，测了也没处回
            placeholder_sec = time.monotonic() - started
            async with self._speed_lock:
                snap = await self._speed_snapshot(placeholder_sec)
            await self.tg.edit_message(message_id, format_speed_report(lang, snap), chat_id=chat_id)
        except asyncio.CancelledError:
            raise
        except Exception:
            LOG.exception("[speed] 测速出错")

    async def _speed_snapshot(self, placeholder_sec: Optional[float]) -> Dict[str, Any]:
        """跑一轮主动探测，再把各环节的滚动统计收成一份快照，交给 format_speed_report 排版。

        Predict 那头平时不用另外探测：监控每秒都在真实地轮询，直接读它最近一分钟的
        往返耗时，比临时发几个请求准得多。监控没在正常轮询（刚启动 / 退避中）才现发几个。
        """
        cfg, predict, tg = self.cfg, self.predict, self.tg
        pperf, tperf = predict.perf, tg.perf
        snap: Dict[str, Any] = {
            "region": (os.getenv("RAILWAY_REPLICA_REGION") or "").strip(),
            "placeholder": placeholder_sec,
        }
        probe_timeout = httpx.Timeout(SPEED_PROBE_TIMEOUT_SEC)

        # --- Telegram：连发几个 getMe（最轻的接口，量到的基本就是网络往返）---
        tg_samples: List[float] = []
        for _ in range(SPEED_TG_PROBES):
            started = time.monotonic()
            try:
                resp = await asyncio.wait_for(
                    self.client.get(f"{self.base}/getMe", timeout=probe_timeout),
                    timeout=SPEED_PROBE_TIMEOUT_SEC,
                )
            except Exception as exc:
                snap["tg_error"] = type(exc).__name__  # 只留异常类型：消息里可能带着含 token 的 URL
                break
            elapsed = time.monotonic() - started
            if resp.status_code != 200:
                snap["tg_error"] = f"HTTP {resp.status_code}"
                break
            tg_samples.append(elapsed)
            tperf.tg_http = resp.http_version
            if "clock_offset" not in snap:
                snap["clock_offset"] = _clock_offset(resp.headers.get("date"), elapsed)
        if tg_samples:
            tg_samples.sort()
            snap["tg_probe"] = {
                "n": float(len(tg_samples)),
                "min": tg_samples[0],
                "p50": _percentile(tg_samples, 0.5),
            }

        # --- Predict 成交接口：读真实轮询的往返；没有就现发 ---
        rtt = pperf.summarize(pperf.poll_rtt, 60)
        if rtt is None or rtt["n"] < 3:
            for _ in range(3):
                try:
                    await predict.get("/v1/orders/matches", params={"first": cfg.matches_page_size})
                except PredictRateLimited:
                    snap["predict_error"] = "429"
                    break
                except httpx.HTTPStatusError as exc:
                    snap["predict_error"] = f"HTTP {exc.response.status_code}"
                    break
                except Exception as exc:
                    snap["predict_error"] = type(exc).__name__
                    break
            rtt = pperf.summarize(pperf.poll_rtt, 60)
        snap["poll_rtt"] = rtt

        # --- Predict 显示名接口：近 10 分钟没查过新钱包的话，现查两次量一下往返 ---
        if pperf.summarize(pperf.name_rtt, 600) is None and not predict.username_lookups_paused():
            for _ in range(2):
                started = time.monotonic()
                try:
                    resp = await asyncio.wait_for(
                        predict.client.get(
                            f"{cfg.predict_api_base}/v1/account/{SPEED_PROBE_ADDRESS}",
                            headers=predict.headers, timeout=probe_timeout,
                        ),
                        timeout=SPEED_PROBE_TIMEOUT_SEC,
                    )
                except Exception:
                    break
                if resp.status_code not in (200, 404):
                    break
                finished = time.monotonic()
                pperf.name_rtt.append((finished, finished - started))

        # --- 各环节的滚动统计 ---
        now = time.monotonic()
        snap["feed_lag"] = pperf.summarize(pperf.feed_lag, 300, now)
        snap["name_rtt"] = pperf.summarize(pperf.name_rtt, 600, now)
        snap["name_wait"] = pperf.summarize(pperf.name_wait, 3600, now)
        snap["name_wait_cap"] = predict.username_wait_sec
        snap["tg_rtt"] = tperf.summarize(tperf.tg_rtt, 600, now)

        # 近 1 小时真实告警的分段耗时
        bot_side: List[float] = []
        send: List[float] = []
        e2e: List[float] = []
        fanout: List[float] = []
        named = 0
        via_chain = 0
        late = 0
        failed = 0
        split = 0
        for trace in list(tperf.alerts):
            if now - trace.seen_at > 3600:
                continue
            failed += bool(trace.failed)
            if not trace.first_sent_at:
                continue
            if trace.source == "split":
                split += 1   # 特意等整张单成交完才发的，不算进耗时
                continue
            took = trace.first_sent_at - trace.seen_at
            bot_side.append(took)
            if trace.name_wait > 0:
                named += 1
            if trace.source == "chain":
                via_chain += 1
            if trace.late:
                late += 1
            send.append(trace.first_sent_at - trace.enqueued_at)
            if trace.executed_lag is not None:
                e2e.append(trace.executed_lag + took)
            if trace.recipients > 1:
                fanout.append(trace.last_sent_at - trace.enqueued_at)
        if bot_side:
            snap["alerts"] = {
                "n": len(bot_side),
                "named": named,
                "via_chain": via_chain,
                "late": late,
                "bot": _percentile(sorted(bot_side), 0.5),
                "send": _percentile(sorted(send), 0.5),
                "e2e": _percentile(sorted(e2e), 0.5) if e2e else None,
                "fanout": max(fanout) if fanout else None,
            }

        snap["failed"] = failed
        snap["split"] = split
        snap["split_wait"] = cfg.split_order_wait_sec

        # 轮询节拍和限速
        floor = predict.poll_interval_floor()
        snap["interval_cfg"] = cfg.poll_interval_sec
        snap["interval_floor"] = floor
        snap["interval"] = max(cfg.poll_interval_sec, floor)
        sent = [ts for ts in list(pperf.poll_sent) if now - ts <= 60]
        snap["poll_period"] = (sent[-1] - sent[0]) / (len(sent) - 1) if len(sent) >= 2 else None
        snap["polls_60s"] = predict.requests_last_minute()
        snap["late_rows"] = sum(1 for ts in list(pperf.late_rows) if now - ts <= 3600)
        snap["quota"] = predict.matches_quota()
        snap["http_tg"] = tperf.tg_http
        snap["cf_colo"] = pperf.cf_colo
        snap["pending"] = tg.pending_alerts()
        snap["dropped"] = sum(tg._outbox_dropped.values())

        # 链上直连
        feed = self.feed
        if feed is not None:
            asked = [ts for ts, _ in list(pperf.chain_rtt) if now - ts <= 60]
            snap["chain"] = {
                "mode": feed.mode,
                "healthy": feed.healthy,
                "error": feed.last_error,
                "disabled": feed.disabled,
                "interval": cfg.chain_poll_interval_sec,
                "period": (asked[-1] - asked[0]) / (len(asked) - 1) if len(asked) >= 2 else None,
                "rtt": pperf.summarize(pperf.chain_rtt, 60, now),
                "lag": pperf.summarize(pperf.chain_lag, 300, now),
                "lead": pperf.summarize(pperf.chain_lead, 300, now),
                "missed": sum(1 for ts, _ in list(pperf.chain_miss) if now - ts <= 3600),
                "orphans": sum(1 for ts, _ in list(pperf.chain_orphans) if now - ts <= 86400),
            }
        return snap

    async def _set_threshold(
        self,
        raw: str,
        *,
        reply_chat_id: Optional[Any] = None,
        target_chat_id: Optional[Any] = None,
    ) -> None:
        """改阈值。target_chat_id 决定改全局（主频道）还是私有（DM 订阅者）。"""
        amount = _parse_amount(raw)
        if amount is None:
            await self.tg.send(
                f"❌ 无效金额：<code>{html.escape(raw or '(空)')}</code>\n"
                f"范围 ${int(MIN_THRESHOLD_USDT)}–${int(MAX_THRESHOLD_USDT):,} USDT",
                chat_id=reply_chat_id,
            )
            return

        if target_chat_id is None or self.state.is_main_chat(target_chat_id):
            self.state.threshold_usdt = amount
            # 主频道改全局阈值 → 重置汇总基线
            self.state.reset_summary_baseline()
            LOG.info("全局成交阈值更新为 %s USDT", amount)
        else:
            self.state.upsert_subscriber(target_chat_id, threshold_usdt=amount)
            LOG.info(
                "[subscribers] chat_id=%s 私有阈值更新为 %s USDT",
                target_chat_id, amount,
            )
        self.state.persist()

        await self.tg.send(
            _menu_text(self.state, chat_id=target_chat_id),
            reply_markup=_menu_keyboard(self.state, chat_id=target_chat_id),
            chat_id=reply_chat_id,
        )

    async def _send_summary(self, *, reply_chat_id: Optional[Any] = None) -> None:
        """渲染当前窗口摘要并发到指定 chat（无指定 = 主告警频道）。
        统计口径跟着这个 chat 走：它自己的门槛、屏蔽表和语言。"""
        chat = reply_chat_id if reply_chat_id is not None else self.state.main_chat_id
        lang = self.state.get_lang_for(chat)
        # 用当前自动间隔做窗口；间隔 = 0（关闭）时仍按"过去 1 小时"快查
        window = self.state.summary_interval_sec or 3600
        summary = self.state.summarize_for(chat, window)
        if not summary:
            label = _format_duration_label(window, lang)
            await self.tg.send(
                tr(lang, "summary_none_fmt").format(label=label),
                chat_id=reply_chat_id,
            )
            return
        text = format_summary_alert(summary, self.cfg, self.state, lang=lang)
        await self.tg.send(text, chat_id=reply_chat_id)

    async def _handle_set_summary(
        self, raw: str, *, reply_chat_id: Optional[Any] = None
    ) -> None:
        """改自动摘要间隔；admin 已由调用方校验。"""
        chat = reply_chat_id if reply_chat_id is not None else self.state.main_chat_id
        lang = self.state.get_lang_for(chat)
        if not raw:
            await self.tg.send(tr(lang, "summary_set_help"), chat_id=reply_chat_id)
            return
        secs = _parse_duration(raw)
        if secs is None:
            await self.tg.send(
                tr(lang, "summary_set_invalid") + "\n" + tr(lang, "summary_set_help"),
                chat_id=reply_chat_id,
            )
            return
        self.state.summary_interval_sec = secs
        self.state.persist()
        if secs == 0:
            await self.tg.send(tr(lang, "summary_set_off"), chat_id=reply_chat_id)
        else:
            label = _format_duration_label(secs, lang)
            await self.tg.send(
                tr(lang, "summary_set_ok_fmt").format(label=label),
                chat_id=reply_chat_id,
            )

    async def _send_subscriber_list(self, *, reply_chat_id: Optional[Any] = None) -> None:
        """admin only：列出所有订阅者及其阈值。"""
        subs = self.state.subscribers
        if not subs:
            await self.tg.send("(无订阅者)", chat_id=reply_chat_id)
            return
        lines = [f"<b>订阅者列表（{len(subs)}）</b>"]
        for cid, info in sorted(subs.items(), key=lambda kv: kv[0]):
            try:
                amt = Decimal(str(info.get("threshold_usdt", "0")))
            except (InvalidOperation, ValueError, TypeError):
                amt = Decimal("0")
            lines.append(
                f"<code>{html.escape(cid)}</code> · "
                f"${fmt_decimal(amt, 0)} · "
                f"{info.get('lang', 'zh')} · "
                f"last_seen=<code>{html.escape(str(info.get('last_seen', '?'))[:19])}</code>"
                + (" · ⛔ 发不进去（已拉黑 bot / 注销），暂停推送" if info.get("unreachable") else "")
            )
        await self.tg.send("\n".join(lines), chat_id=reply_chat_id)

    async def _handle_label(
        self, raw: str, *, reply_chat_id: Optional[Any] = None
    ) -> None:
        """/label 0xabc... 我的别名 — 维护全局共享的别名表（仅管理员，权限由分发器校验）。
        表有上限（ADDRESS_LABELS_MAX），满了提示先删再加；改已有地址的别名不受影响。"""
        parts = (raw or "").split(None, 1)
        if len(parts) < 2:
            await self.tg.send(
                "用法：<code>/label 0x地址 别名</code>\n"
                "示例：<code>/label 0x1234abcd…ef 巨鲸A</code>\n"
                "查看现有：<code>/labels</code>，删除：<code>/unlabel 0x地址</code>",
                chat_id=reply_chat_id,
            )
            return
        address, label = parts[0].strip(), parts[1].strip()
        if not _WALLET_ADDRESS_RE.fullmatch(address):
            await self.tg.send(
                f"❌ 无效地址：<code>{html.escape(address)}</code>（需要 0x 开头 40 位 hex）",
                chat_id=reply_chat_id,
            )
            return
        if label and self.state.address_labels_full_for(address):
            lang = self.state.get_lang_for(reply_chat_id) if reply_chat_id is not None else self.state.lang
            await self.tg.send(
                tr(lang, "label_full_fmt").format(max=ADDRESS_LABELS_MAX),
                chat_id=reply_chat_id,
            )
            return
        clean = self.state.set_address_label(address, label)
        if not clean:
            await self.tg.send("❌ 别名不能为空。", chat_id=reply_chat_id)
            return
        self.state.persist()
        await self.tg.send(
            f"✅ 已记别名：<b>{html.escape(clean)}</b> · "
            f"<code>{html.escape(short_addr(address))}</code>",
            chat_id=reply_chat_id,
        )

    async def _handle_unlabel(
        self, raw: str, *, reply_chat_id: Optional[Any] = None
    ) -> None:
        address = (raw or "").strip().split(None, 1)[0] if raw else ""
        if not address:
            await self.tg.send(
                "用法：<code>/unlabel 0x地址</code>",
                chat_id=reply_chat_id,
            )
            return
        if self.state.remove_address_label(address):
            self.state.persist()
            await self.tg.send(
                f"✅ 已删除 <code>{html.escape(short_addr(address))}</code> 的别名。",
                chat_id=reply_chat_id,
            )
        else:
            await self.tg.send(
                f"<code>{html.escape(short_addr(address))}</code> 没有别名记录。",
                chat_id=reply_chat_id,
            )

    async def _handle_labels_list(
        self, *, reply_chat_id: Optional[Any] = None
    ) -> None:
        labels = self.state.address_labels
        if not labels:
            await self.tg.send(
                "(还没有任何地址别名。用 <code>/label 0x地址 别名</code> 添加)",
                chat_id=reply_chat_id,
            )
            return
        lines = [f"<b>地址别名（{len(labels)}）</b>"]
        for addr, name in sorted(labels.items(), key=lambda kv: kv[1].lower()):
            lines.append(
                f"• <b>{html.escape(name)}</b> · "
                f"<code>{html.escape(short_addr(addr))}</code>"
            )
        await self.tg.send("\n".join(lines), chat_id=reply_chat_id)

    async def _handle_pause(
        self,
        *,
        paused: bool,
        target_chat_id: Any,
        reply_chat_id: Optional[Any] = None,
        is_main: bool = False,
        is_admin: bool = False,
    ) -> None:
        """暂停/恢复推送。主频道改全局；DM 改自己。
        admin 检查由分发器（main_chat_admin_cmds）兜底，这里只关心写状态。"""
        already = self.state.is_paused_for(target_chat_id)
        self.state.set_paused_for(target_chat_id, paused)
        # 主频道从"暂停"恢复 → 重置汇总基线，下次 auto-summary 不带暂停期间的成交
        if is_main and not paused and already:
            self.state.reset_summary_baseline()
        self.state.persist()

        scope = "全局推送" if is_main else "你的私聊推送"
        if paused:
            if already:
                msg = f"⏸ {scope}已经处于暂停状态。"
            else:
                msg = (
                    f"⏸ 已暂停 <b>{scope}</b>。\n"
                    f"在此期间监控仍然在跑（不会丢数据），只是不向你推大单告警。\n"
                    f"用 <code>/resume</code> 或菜单里的「▶️ 恢复」继续。"
                )
        else:
            if not already:
                msg = f"▶️ {scope}本来就在推送中。"
            else:
                msg = f"▶️ 已恢复 <b>{scope}</b>。下一笔满足阈值的大单会立刻推过来。"
        LOG.info(
            "[pause] target_chat_id=%s scope=%s paused=%s by %s",
            target_chat_id, "main" if is_main else "dm", paused,
            "admin" if is_admin else "user",
        )
        await self.tg.send(msg, chat_id=reply_chat_id)

    async def _send_test_alert(self, *, reply_chat_id: Optional[Any] = None) -> None:
        """构造一笔假成交，按当前阈值/语言渲染一遍。用于验证消息样式 + 通道。
        不进滚动窗口，不影响真实的摘要和"近 1H 次数"。"""
        # 用当前 match 阈值 + 0.5 价格凑整（threshold/$0.5 = 份额）
        sample_notional = self.state.threshold_usdt
        sample_price = Decimal("0.5")  # 50¢
        sample_shares = sample_notional / sample_price if sample_price > 0 else Decimal("100")

        scale_shares = Decimal(10) ** self.cfg.shares_wei_decimals
        scale_usdt = Decimal(10) ** self.cfg.usdt_wei_decimals

        # 用 takerAssetId=0 + takerAmountFilled 构造，配合 Phase 1 新解码路径
        fake_event = {
            "transactionHash": "0x" + "ab" * 32,
            "executedAt": datetime.now(timezone.utc).isoformat(),
            "amountFilled": str(int((sample_shares * scale_shares).to_integral_value(rounding=ROUND_DOWN))),
            "takerAmountFilled": str(int((sample_notional * scale_usdt).to_integral_value(rounding=ROUND_DOWN))),
            "takerAssetId": "0",
            "makerAssetId": "12345",
            "market": {
                "id": 0,
                "title": "Test Market",
                "slug": "predict-bot-test-event",
            },
            "taker": {
                "signer": "0x1234567890abcdef1234567890abcdef12345678",
                "outcome": {"name": "Yes"},
                "quoteType": "Bid",
                "fee": {
                    "amount": str(int(
                        (sample_notional * Decimal("0.001") * scale_usdt).to_integral_value(rounding=ROUND_DOWN)
                    )),
                },
            },
            # 演示对手方计数（>1 才会渲染）
            "makers": [
                {"signer": "0xa" * 40},
                {"signer": "0xb" * 40},
                {"signer": "0xc" * 40},
            ],
        }

        text, markup = format_match_alert(
            fake_event, self.cfg, self.state, resolved_username="predict_bot_test",
        )
        # 加个"测试推送"前缀，让用户分清这不是真单
        text = f"{t(self.state, 'test_caption')}\n\n{text}"
        await self.tg.send(text, reply_markup=markup, chat_id=reply_chat_id)


_notional_fallback_logged = False  # event_value_usdt 的兜底路径只在第一次打 INFO


def _wei_int(value: Any) -> int:
    text = str(value)
    if not text.isdecimal():
        raise ValueError(text)
    return int(text)


def _value_from_makers(event: Dict[str, Any], taker: Dict[str, Any], cfg: Config) -> Optional[Decimal]:
    """吃单方实际付出 / 收到的 USDT：按每个挂单自己的份额和价格逐条加总，全程整数。

    挂单方做的是同一个选项，就按它的挂单价；做的是另一个选项（两边都买 = 一起铸造一对份额，两边都卖 =
    一起合并换回 USDT），吃单方那一侧是 1 − 挂单价。这和链上合约的结算一致。
    缺字段、数字不是整数 wei、或者挂单份额之和对不上成交份额，就返回 None，由调用方另想办法。
    """
    makers = event.get("makers")
    if not isinstance(makers, list) or not makers:
        return None
    one = 10 ** cfg.usdt_wei_decimals
    shares = total = 0
    try:
        token = taker["outcome"]["onChainId"]
        filled = _wei_int(event.get("amountFilled") or taker.get("amount"))
        if not token or filled < SHARES_WEI_FLOOR:
            return None
        for maker in makers:
            amount, price = _wei_int(maker["amount"]), _wei_int(maker["price"])
            maker_token = maker["outcome"]["onChainId"]
            if not maker_token or not PRICE_WEI_FLOOR <= price <= one:
                return None
            shares += amount
            total += amount * (price if maker_token == token else one - price)
    except (KeyError, TypeError, ValueError):
        return None
    if shares != filled:
        return None
    return (Decimal(total) / 10 ** (cfg.usdt_wei_decimals + cfg.shares_wei_decimals)).quantize(USDT_DUST)


def event_value_usdt(event: Dict[str, Any], cfg: Config) -> Decimal:
    """
    解出本笔成交的 USDT 总额。优先级：
    (1) API 直接给的 valueUsdt / notionalUsdt / valueUsdtWei 等字段
    (2) 链上 OrderFilled 同名字段：takerAmountFilled（当 takerAssetId=0）
        或 makerAmountFilled（当 makerAssetId=0）— 0 在 Predict 的 ConditionalTokens
        语义里是 collateral（USDT）
    (3) 其它直接的 USDT 金额字段：collateralAmount / usdtAmount / usdAmount
    (4) 按挂单逐条加总（_value_from_makers）。现在接口给的成交都走这一条
    (5) 挂单数据不全才用 amountFilled × priceExecuted，带合理范围护栏；再不行返回 0 + 写 warning。
        接口的 priceExecuted 是把各挂单的价格不分选项直接平均出来的：一笔买单同时吃到同选项的卖单
        和另一选项的买单时，它乘份额就不是实付。24 小时 106 万笔里有 3350 笔差超过 1 美分、最多差
        $10，正好 $1,000 的单会算成 $999.9x 而漏报。
    """

    # (1) 顶层显式 USDT 字段
    for key in (
        "valueUsdt", "valueUSDT", "valueUsdtWei",
        "notionalUsdt", "notionalUsdtWei",
        "totalValueUsdt", "totalValueUsdtWei",
    ):
        if event.get(key) is not None:
            return to_decimal(event.get(key), cfg.usdt_wei_decimals)

    # (1') taker 嵌套的 USDT 字段
    taker = event.get("taker") if isinstance(event.get("taker"), dict) else {}
    for key in (
        "valueUsdt", "valueUSDT", "valueUsdtWei",
        "notionalUsdt", "notionalUsdtWei",
    ):
        if taker.get(key) is not None:
            return to_decimal(taker.get(key), cfg.usdt_wei_decimals)

    # (2) 链上 OrderFilled 风格字段
    # taker_asset_id == 0 → takerAmountFilled 就是 USDT
    # 与之配对：当 makerAssetId == 0，makerAmountFilled 才是 USDT。
    def _maybe_int(v: Any) -> Optional[int]:
        try:
            return int(str(v))
        except (TypeError, ValueError):
            return None

    taker_asset_id = _maybe_int(event.get("takerAssetId"))
    maker_asset_id = _maybe_int(event.get("makerAssetId"))
    if taker_asset_id == 0 and event.get("takerAmountFilled") is not None:
        return to_decimal(event.get("takerAmountFilled"), cfg.usdt_wei_decimals)
    if maker_asset_id == 0 and event.get("makerAmountFilled") is not None:
        return to_decimal(event.get("makerAmountFilled"), cfg.usdt_wei_decimals)

    # (3) 其它直接 USDT 金额字段
    for key in ("collateralAmount", "collateralAmountFilled", "usdtAmount", "usdAmount"):
        if event.get(key) is not None:
            return to_decimal(event.get(key), cfg.usdt_wei_decimals)

    # (4) 按挂单逐条加总
    exact = _value_from_makers(event, taker, cfg)
    if exact is not None:
        return exact

    # (5) 兜底：amount × priceExecuted。曾经因为某些市场算出 6.88e16 的天文数字
    # 被禁用，但禁用后没有 valueUsdt / takerAmountFilled 的事件会被静默过滤掉，
    # 整个 bot 沉默。这里加一道"合理范围"护栏：
    #  - 单笔 < 1B USDT 才用兜底（trump-china 那种 6.88e16 会被拦下）
    #  - 第一次用兜底 LOG 一条 INFO 方便排查，之后降为 DEBUG（否则每笔成交一行）
    # 价格用 PRICE_WEI_FLOOR 解码：1¢ 以下的价格 wei 值 < 1e16，按 to_decimal 的默认
    # 下限会被当成"没编码的整数"原样返回，amount × price 直接变成 1e15+ 量级 ——
    # 上面那种天文数字正是这个量级。修正后低价（冷门 / 长尾）市场的大单能正常算出金额。
    amount = to_decimal(
        event.get("amountFilled") or taker.get("amount"), cfg.shares_wei_decimals, wei_floor=SHARES_WEI_FLOOR,
    )
    price = to_decimal(
        event.get("priceExecuted") or taker.get("price"),
        cfg.usdt_wei_decimals,
        wei_floor=PRICE_WEI_FLOOR,
    )
    if amount > 0 and price > 0:
        fallback_notional = amount * price
        if 0 < fallback_notional < Decimal("1000000000"):
            fallback_notional = fallback_notional.quantize(USDT_DUST)  # 抹零头，见 USDT_DUST
            global _notional_fallback_logged
            if not _notional_fallback_logged:
                _notional_fallback_logged = True
                LOG.info(
                    "[notional fallback] 接口没给直接的 USDT 成交额字段，按 amount × price 计算："
                    "%s × %s = $%s (event keys=%s)。之后同类日志降为 DEBUG。",
                    amount, price, fallback_notional, sorted(event.keys()),
                )
            elif LOG.isEnabledFor(logging.DEBUG):
                LOG.debug(
                    "[notional fallback] %s × %s = $%s (event keys=%s)",
                    amount, price, fallback_notional, sorted(event.keys()),
                )
            return fallback_notional
        else:
            LOG.warning(
                "[notional rejected] amount × price = %s 超出合理范围（>1B），"
                "可能是 priceExecuted 编码异常。event keys=%s",
                fallback_notional, sorted(event.keys()),
            )

    # 真正都拿不到才返回 0；附完整字段名便于定位
    LOG.warning(
        "[notional=0] event keys=%s taker keys=%s — alert 会被过滤掉，"
        "请把这些字段名贴出来调整 event_value_usdt",
        sorted(event.keys()),
        sorted(taker.keys()) if taker else [],
    )
    return Decimal("0")


def event_price_usdt(event: Dict[str, Any], notional: Decimal, amount: Decimal) -> Decimal:
    """
    解每份额成交价：notional / amount。notional 不可用时返回 0 让 alert 显示 "-"。
    不再退回 priceExecuted —— 它在某些市场是限价单的原始 limit price 编码而不是
    per-share 价格，会算出离谱数（e.g. 200,000,000,000,000,000¢）。
    """
    if notional > 0 and amount > 0:
        price = notional / amount
        try:
            return price.quantize(USDT_DUST)  # 抹零头，见 USDT_DUST
        except InvalidOperation:
            return price  # 数字离谱到没法取整（份额近乎为 0）：原样返回，不能让一张卡片因此发不出去
    return Decimal("0")


def _render_template(template: str, **kwargs: Any) -> str:
    """
    安全的字符串模板渲染：
    - 模板里出现的占位符必须有非空值，否则返回空串（避免拼出 .../event/ 这种半截链接）
    - 异常一律返回空串
    """
    if not template:
        return ""
    for key, value in kwargs.items():
        if ("{" + key + "}") in template and not str(value):
            return ""
    try:
        return template.format(**{k: str(v) for k, v in kwargs.items()})
    except Exception:
        return ""


def _market_of(event: Dict[str, Any]) -> Dict[str, Any]:
    market = event.get("market")
    return market if isinstance(market, dict) else {}


def _market_slug_of(market: Dict[str, Any]) -> str:
    return str(
        market.get("slug") or market.get("urlSlug") or market.get("categorySlug") or ""
    )


def _infer_parent_title(slug: str, raw_title: str) -> str:
    """父市场推断：slug 转标题，再把尾部的 raw_title 切掉。

    例：slug=la-liga-winner-real-madrid + title=Real Madrid → parent=La Liga Winner
    单结果市场（slug 整个就是 title）→ 返回空串，卡片直接显示 title。
    """
    parent_full = slug_to_label(slug)
    if not parent_full:
        return ""
    if not raw_title:
        return parent_full

    # 词级正则切尾
    m = re.search(r"\s+" + re.escape(raw_title) + r"$", parent_full, re.IGNORECASE)
    if m:
        return parent_full[: m.start()].rstrip()

    # norm 比较：去掉所有标点空格后字符相同 = 同一个市场
    def _norm(text: str) -> str:
        return re.sub(r"[^0-9a-z]", "", text.lower())

    norm_p, norm_t = _norm(parent_full), _norm(raw_title)
    if norm_p and norm_p == norm_t:
        return ""  # 单结果市场，title 已完整
    if norm_p and norm_t and norm_p.endswith(norm_t):
        # 字符层匹配但词层正则没匹上（标点不同）。按 norm_t 长度反推切点：
        # 从右往左累计 alnum 字符直到等于 norm_t 长度，记录下切点
        cut = len(parent_full)
        acc = 0
        for i in range(len(parent_full) - 1, -1, -1):
            if parent_full[i].isalnum():
                acc += 1
            if acc >= len(norm_t):
                cut = i
                break
        return parent_full[:cut].rstrip(" -_")

    # 词集合包含：title 的每个词都在 parent 里（即 slug 只是把 title 的所有词拼了
    # 进去再加点限定词，比如多了"2026"），此时父行只是冗余，直接跳过。比 endswith
    # 更宽松，能处理 parent 里在 title 词中间塞了年份/分类的情况。
    title_words = {_norm(w) for w in raw_title.split()}
    title_words.discard("")
    parent_words = {_norm(w) for w in parent_full.split()}
    parent_words.discard("")
    if title_words and title_words.issubset(parent_words):
        return ""
    return parent_full


@dataclass
class MatchCard:
    """一笔成交里"跟接收方无关"的全部渲染素材，由 build_match_card 算一次。

    fanout 时主频道 + 每个订阅者共用同一个 card，各自只做一次很便宜的 render()
    （语言 / 交易者显示模式 / 各自门槛下的近 1H 次数）；组合相同的直接复用缓存。
    以前是每个接收方都完整跑一遍 format：重新解析金额、推断父市场、扫两遍滚动窗口，
    订阅者一多，单笔成交就能把事件循环卡住几百毫秒。
    """

    market_block: str             # 📊 市场两行（已 HTML 转义）
    action_key: str               # buy / sell / trade
    notional_str: str
    price_str: str
    qty_str: str
    time_str: str                 # 展示时区的 HH:MM:SS
    delay_str: str                # 成交 → 渲染时刻的秒数，如 "1.4"
    has_signer: bool
    label: str                    # 用户给这个地址起的别名（最高优先）
    username: str                 # Predict 显示名（Predict.resolve_username 查到的），没有则为空
    short: str                    # 短地址 0xabc…123
    market_link: str
    user_link: str
    tx_link: str
    block_token: str
    signer_values: RecentValues   # 近 1H 同一钱包的历史成交额（不含本笔）
    market_values: RecentValues   # 近 1H 同一市场的历史成交额（不含本笔）
    split: Optional[SplitInfo] = None   # 按整单推的：拆成了几笔、最大一笔多少
    _rendered: Dict[Tuple[Any, ...], Tuple[str, Optional[Dict[str, Any]]]] = field(
        default_factory=dict, repr=False,
    )

    def render(
        self,
        lang: str,
        *,
        name_mode: str = "name",
        threshold: Optional[Decimal] = None,
        blocked: bool = False,
    ) -> Tuple[str, Optional[Dict[str, Any]]]:
        """
        flamy.gg 风格的巨鲸告警卡片，紧凑：

            🐳 <b>巨鲸提醒</b>
            <b>ioup</b> 进行了一笔交易：

            📊 <b>La Liga Winner</b>
            Real Madrid — No

            🟢 <b>买入 $480.97 @ 99.3¢</b> · 484.36 份额
            👤 钱包出现次数：近 1H 2 次
            📊 市场大额次数：近 1H 5 笔
            <i>20:14:15 · 延迟 1.4s</i>

        按整单推的，动作行下面多一行"🧩 整单拆成 48 笔成交，最大一笔 $150.00"。
        底部按钮：查看市场 / 查看钱包 / 交易哈希，第二行屏蔽该市场。
        threshold：接收方自己的门槛，"近 1H 次数"只数 ≥ 它的成交（即它实际收到过的）。
        返回的 markup 会被多个接收方共用，调用方不要原地修改。
        """
        # +1 是当前这笔：它此刻还没进滚动窗口
        signer_n = self.signer_values.count(threshold) + 1
        market_n = self.market_values.count(threshold) + 1
        key = (lang, name_mode, signer_n, market_n, blocked)
        cached = self._rendered.get(key)
        if cached is not None:
            return cached

        # ---- 抬头：交易者名称（点开钱包链接） + 「进行了一笔交易：」 ----
        # 优先级：用户别名 > [name 模式] Predict 显示名 > 短地址。
        # name_mode="addr" 时强制跳过用户名，直接显示短地址（别名仍优先）。
        if name_mode == "addr":
            display_name = (self.label or self.short).strip()
        else:
            display_name = (self.label or self.username or self.short).strip()
        if display_name:
            name_html = f"<b>{normalize_text(display_name)}</b>"
            if self.user_link:
                name_html = (
                    f'<a href="{html.escape(self.user_link, quote=True)}">{name_html}</a>'
                )
        else:
            name_html = f"<b>{tr(lang, 'card_anon_wallet')}</b>"

        # ---- 动作行：方向色点 + 动作 + 金额 + 价格 + 数量 ----
        # 方向：Ask = SELL → 红，Bid = BUY → 绿
        dir_emoji = (
            "🟢" if self.action_key == "buy" else "🔴" if self.action_key == "sell" else "⚪️"
        )
        action_line = (
            f"{dir_emoji} <b>{tr(lang, self.action_key)} {self.notional_str} @ {self.price_str}</b>"
            f" · {self.qty_str} {tr(lang, 'shares')}"
        )

        # ---- 频次脚注 + 时间（小字斜体，不抢戏）。signer 缺失时跳过钱包行 ----
        window_label = tr(lang, "window_1h")
        lines: List[str] = [
            tr(lang, "whale_title"),
            f"{name_html} {tr(lang, 'made_trade')}",
            "",
            self.market_block,
            "",
            action_line,
        ]
        if self.split is not None:
            lines.append(tr(lang, "split_order_fmt").format(
                n=self.split.fills, largest=fmt_money_full(self.split.largest),
            ))
        if self.has_signer:
            lines.append(
                tr(lang, "count_signer_fmt").format(window=window_label, n=signer_n)
            )
        lines.append(tr(lang, "count_market_fmt").format(window=window_label, n=market_n))
        delay = tr(lang, "card_delay_fmt").format(n=self.delay_str)
        lines.append(f"<i>{self.time_str} · {delay}</i>")
        text = "\n".join(lines)

        # 三个按钮：市场 / 钱包 / 交易哈希
        buttons: List[Dict[str, str]] = []
        if self.market_link:
            buttons.append({"text": tr(lang, "view_market"), "url": self.market_link})
        if self.user_link:
            buttons.append({"text": tr(lang, "view_wallet"), "url": self.user_link})
        if self.tx_link:
            buttons.append({"text": tr(lang, "view_tx"), "url": self.tx_link})

        # 第二行：屏蔽 / 取消屏蔽该市场
        rows: List[List[Dict[str, str]]] = []
        if buttons:
            rows.append(buttons)
        if self.block_token:
            block_key = "btn_unblock_market" if blocked else "btn_block_market"
            rows.append([{
                "text": tr(lang, block_key),
                "callback_data": f"blk:{self.block_token}",
            }])
        markup: Optional[Dict[str, Any]] = {"inline_keyboard": rows} if rows else None

        self._rendered[key] = (text, markup)
        return text, markup


def build_match_card(
    event: Dict[str, Any],
    cfg: Config,
    state: "RuntimeState",
    *,
    notional: Optional[Decimal] = None,
    resolved_username: str = "",
) -> MatchCard:
    """解析一笔成交，产出与接收方无关的卡片素材。notional 传了就不再重复解码。"""
    market = _market_of(event)
    taker = event.get("taker") if isinstance(event.get("taker"), dict) else {}

    outcome_raw = taker.get("outcome") or event.get("outcome")
    if isinstance(outcome_raw, dict):
        outcome_name = str(outcome_raw.get("name") or "-")
    elif outcome_raw:
        outcome_name = str(outcome_raw)
    else:
        outcome_name = "-"

    raw_title = market_title_of(market) or str(event.get("marketTitle") or "")
    mid = market.get("id") or event.get("marketId")
    mid_str = str(mid) if mid is not None else ""
    slug = _market_slug_of(market)
    if not raw_title:
        raw_title = f"Market #{mid_str}" if mid_str else "Unknown market"

    parent_clean = _infer_parent_title(slug, raw_title)

    # 市场两行：父市场（粗体） + 子标题（outcome 或 raw_title — outcome）
    title_safe = normalize_text(raw_title)
    outcome_safe = normalize_text(outcome_name)
    has_outcome = bool(outcome_name) and outcome_name != "-"
    # 让分盘只写成交的那一方自己的盘口（"Spread: Hawks +8.5"），原题的正负号可能是写给另一队的
    handicap = handicap_text(raw_title, outcome_raw, market_sides(market)) if isinstance(outcome_raw, dict) else ""
    if handicap:
        title_safe, has_outcome = normalize_text(handicap), False  # 队名已经写在里面了
    if parent_clean:
        market_block = f"📊 <b>{normalize_text(parent_clean)}</b>\n" + (
            f"{title_safe} — {outcome_safe}" if has_outcome else title_safe
        )
    else:
        market_block = f"📊 <b>{title_safe}</b>" + (
            f"\n{outcome_safe}" if has_outcome else ""
        )

    amount = to_decimal(
        event.get("amountFilled") or taker.get("amount"), cfg.shares_wei_decimals, wei_floor=SHARES_WEI_FLOOR,
    )
    if notional is None:
        notional = event_value_usdt(event, cfg)
    price = event_price_usdt(event, notional, amount)

    quote_type = str(taker.get("quoteType") or event.get("quoteType") or "").strip().lower()
    if quote_type in {"bid", "buy"}:
        action_key = "buy"
    elif quote_type in {"ask", "sell"}:
        action_key = "sell"
    else:
        action_key = "trade"

    signer = extract_signer(event)
    # 成交事件本身不带名字，显示名由调用方另查好传进来（Predict.resolve_username）
    username = resolved_username
    label = (state.address_labels.get(signer.lower()) or "") if signer else ""

    tx = extract_tx_hash(event)
    market_link = _render_template(cfg.market_url_template, id=mid_str, slug=slug, title=raw_title)
    user_link = (
        # 名字是对方自己填的，进 URL 之前先转义
        _render_template(cfg.user_url_template, address=signer, username=quote(username, safe=""))
        if signer
        else ""
    )
    tx_link = _render_template(cfg.tx_url_template, hash=tx) if tx else ""

    # 本地时间 + 延迟
    tzinfo, _tz_label = get_display_tz(cfg.display_tz)
    now_utc = datetime.now(timezone.utc)
    ts_dt = parse_iso_ts(event.get("executedAt") or event.get("createdAt")) or now_utc
    delay_secs = max(0.0, (now_utc - ts_dt).total_seconds())

    # 近 1H 该 signer / 该市场 的历史成交额：整个窗口只扫这一遍，
    # 各接收方按自己的门槛在 render() 里 bisect 取次数。
    signer_values, market_values = state.recent_values_for(
        signer, slug=slug, market_id=mid_str, hours=1,
    )

    # 屏蔽 token 记进内存缓存，点「屏蔽该市场」按钮时回调能取到标题
    block_token = market_block_token(mid_str, slug)
    if block_token:
        state.remember_market(block_token, market_name_of(market) if market else raw_title)

    return MatchCard(
        market_block=market_block,
        action_key=action_key,
        notional_str=fmt_money_full(notional),
        price_str=f"{fmt_decimal(price * Decimal('100'), 1)}¢" if price > 0 else "-",
        qty_str=fmt_qty(amount),
        time_str=ts_dt.astimezone(tzinfo).strftime("%H:%M:%S"),
        delay_str=f"{delay_secs:.1f}",
        has_signer=bool(signer),
        label=label,
        username=username,
        short=short_addr(signer) if signer else "",
        market_link=market_link,
        user_link=user_link,
        tx_link=tx_link,
        block_token=block_token,
        signer_values=signer_values,
        market_values=market_values,
        split=SplitInfo.of(event),
    )


def format_match_alert(
    event: Dict[str, Any],
    cfg: Config,
    state: "RuntimeState",
    *,
    resolved_username: str = "",
    chat_id: Optional[Any] = None,
) -> Tuple[str, Optional[Dict[str, Any]]]:
    """给单个接收方渲染一张卡片的便捷入口（测试推送用）。语言取 state.lang。
    真正的 fanout 走 build_match_card + MatchCard.render，一笔成交只解析一次。"""
    card = build_match_card(event, cfg, state, resolved_username=resolved_username)
    return card.render(
        state.lang,
        name_mode=state.get_name_display_for(chat_id),
        threshold=state.get_threshold_for(chat_id) if chat_id is not None else state.threshold_usdt,
        blocked=state.is_token_blocked_for(chat_id, card.block_token),
    )


def _dispatch_match(
    ev: Dict[str, Any],
    cfg: Config,
    state: "RuntimeState",
    tg: "Telegram",
    predict: "Predict",
    notional: Decimal,
    trace: Optional[AlertTrace] = None,
) -> Tuple[bool, int]:
    """
    分发一笔成交告警：主频道（过全局阈值）+ 私聊订阅者（按各自门槛）。

    只做"定接收方 → 渲染 → 入队"，全程同步、不等 Telegram 应答：真正的发送由
    Telegram.enqueue 的每 chat 后台 worker 完成，所以这里不会被任何一个慢 / 被限流
    的 chat 拖住，监控循环可以马上回去拉下一轮。
    notional 由调用方在过滤阶段算好传入，避免重复解析。
    按整单推的（事件带着 SplitInfo）只给 over < 门槛 <= 整单合计 的接收方，别人已经收到过单笔的。
    trace：这笔成交的计时记录（可选），有接收方时记下入队时刻，随消息一路带到发完。
    返回 (是否入了主频道的队, 入了几个订阅者的队)。
    """
    signer = extract_signer(ev)
    market = _market_of(ev)
    mid = str(market.get("id") or ev.get("marketId") or "")
    slug = _market_slug_of(market)
    # 市场屏蔽 token：主频道和每个订阅者各自判断是否屏蔽了这个市场。
    block_token = market_block_token(mid, slug)
    split = SplitInfo.of(ev)
    over = split.over if split is not None else NOT_SPLIT

    # 主告警频道：过全局阈值才发；state.paused 时全局静默；屏蔽的市场跳过
    to_main = (
        over < state.threshold_usdt <= notional
        and not state.paused
        and not state.is_token_blocked_for(state.main_chat_id, block_token)
    )

    # 私聊订阅者：按各自门槛分发；暂停的、Telegram 已拒收的、屏蔽了该市场的跳过
    subs: List[Tuple[str, str, str, Decimal]] = []  # (chat_id, lang, name_mode, threshold)
    for sub_chat_id, info in state.subscribers.items():
        if info.get("paused") or info.get("unreachable"):
            continue
        if sub_chat_id == state.main_chat_id:
            # 主频道已经在上面按全局设置处理过了。它出现在订阅表里只有一种来历：
            # TG_CHAT_ID 后来改成了某个以前私聊订阅过的 chat —— 不跳过的话每单发两遍。
            continue
        try:
            sub_threshold = Decimal(str(info.get("threshold_usdt", "0")))
        except (InvalidOperation, ValueError, TypeError):
            continue
        if not over < sub_threshold <= notional:
            continue
        sub_blocked = info.get("blocked_markets")
        if block_token and isinstance(sub_blocked, dict) and block_token in sub_blocked:
            continue
        sub_lang = info.get("lang", state.lang)
        sub_mode = info.get("name_display")
        subs.append((
            str(sub_chat_id),
            sub_lang,
            sub_mode if sub_mode in {"name", "addr"} else "name",
            sub_threshold,
        ))

    if to_main or subs:
        # 用户名读缓存（缓存预热由 monitor_matches 在分发前并行做完），不在这里 await。
        card = build_match_card(
            ev, cfg, state,
            notional=notional,
            resolved_username=predict.cached_username(signer),
        )
        if trace is not None:
            trace.enqueued_at = time.monotonic()
            trace.recipients = int(to_main) + len(subs)
            tg.perf.alerts.append(trace)
        if to_main:
            text, markup = card.render(
                state.lang,
                name_mode=state.get_name_display_for(state.main_chat_id),
                threshold=state.threshold_usdt,
            )
            tg.enqueue(text, reply_markup=markup, trace=trace)
        for sub_chat_id, sub_lang, sub_mode, sub_threshold in subs:
            text, markup = card.render(sub_lang, name_mode=sub_mode, threshold=sub_threshold)
            tg.enqueue(text, reply_markup=markup, chat_id=sub_chat_id, trace=trace)

    # 记入滚动窗口（摘要 + 之后卡片上的近 1H 次数），不影响告警发送。
    # 必须放在渲染之后：卡片上的次数是"历史 + 本笔"，本笔此刻还不能在窗口里。
    if notional > 0:
        try:
            state.add_match_for_summary(
                market_title=market_name_of(market),
                market_slug=slug,
                market_id=mid,
                value=notional,
                signer=signer,
                timestamp=(
                    parse_iso_ts(ev.get("executedAt") or ev.get("createdAt"))
                    or datetime.now(timezone.utc)
                ),
                over=over,
            )
        except Exception:
            LOG.exception("[summary] add_match_for_summary 异常（忽略）")

    return to_main, len(subs)


# seen 落盘节流。本轮有过阈值的成交 → 立刻写，保证重启后绝不重复推送；
# 只有小单的轮次攒着，最多隔这么久写一次：小单的 seen 丢了也无妨（重启后重新拉到，
# 重新判断还是不过阈值），没必要为它们每轮整写一遍几百 KB 的文件。
SEEN_SAVE_INTERVAL_SEC = 10.0
# 没有过阈值成交时，隔这么久打一行汇总心跳（代替以前每轮一行的日志）。
MONITOR_HEARTBEAT_SEC = 60.0
# 同时在途的轮询请求上限。正常只有一两个在途（往返比间隔长才会重叠）；接口整体变慢时
# 到这个数就不再加码，等有请求回来了再发，不会越堆越多。
POLL_MAX_IN_FLIGHT = 4
# 接口里的成交按成交时间从新到旧排，但入库有先有后：同一秒的几笔里，有的要晚一两秒才出现，
# 一出现就排在比它新的几十笔后面（实测 3 分钟 1666 笔里，第一次出现就排在第 30 位以后的有 6 笔，
# 最深到第 41 位）。普通轮询只看第一页（MATCHES_PAGE_SIZE 条），第一页里有处理过的就不往后翻，
# 这种成交以前会被永久漏掉。所以每隔 REST_SWEEP_EVERY_SEC 秒，把一拍普通轮询换成"深拉"：
# 一页按接口上限拉，覆盖不到最新那笔往前 REST_SWEEP_WINDOW_SEC 秒就接着往后翻。
# 请求数不变；实测一页 150 条比 30 条只慢十几毫秒。
REST_SWEEP_EVERY_SEC = 1.0
REST_SWEEP_WINDOW_SEC = 10.0
# 连续失败时，两次轮询之间最长隔多久（秒）。
POLL_MAX_BACKOFF_SEC = 30.0
# 收到停止信号后，给还在途的轮询请求多久跑完（秒）。
POLL_STOP_GRACE_SEC = 2.0
# 拆单：一张吃单吃掉很多个挂单时，会拆成很多笔成交，接口里它们带着同一个订单哈希（taker.hash）。
# 等整张单安静 SPLIT_ORDER_WAIT_SEC 秒再按合计推；一直有新的成交进来，也最多等这么久（秒）。
SPLIT_MAX_WAIT_SEC = 5.0
# 一张单最后一笔成交之后，账再留这么久（秒）：深拉还会往回捞 REST_SWEEP_WINDOW_SEC 秒里晚入库的成交。
SPLIT_KEEP_SEC = 60.0
# 整单合计抹到这一位再比门槛：每笔金额各自抹过零头（USDT_DUST），几十笔加起来会差最后几位，
# 正好 $1,000 的单不能因此算成没过。
SPLIT_DUST = Decimal("0.000001")


@dataclass
class _TakerOrder:
    """一张吃单到现在为止拉到的各笔成交，见 _MatchMonitor._note_fill。"""
    fills: int = 0
    total: Decimal = Decimal(0)
    shares: Decimal = Decimal(0)
    largest: Decimal = Decimal(0)    # 最大的一笔
    settled: Decimal = Decimal(0)    # 上一次按整单算到多少：门槛不高于它的接收方，该推的已经推过
    seen_at: float = 0.0             # 最近一笔拉到的时刻
    # 成交时间最新的那一笔，卡片用它的时间和交易哈希。只有一笔的单不留：绝大多数单都是，留着白占内存
    event: Optional[Dict[str, Any]] = None
    executed: Optional[datetime] = None
    lag: Optional[float] = None
    timer: Optional[asyncio.TimerHandle] = None   # 在等它安静下来；None = 没有要推的
    deadline: float = 0.0


async def _sleep_or_stop(stop: asyncio.Event, seconds: float) -> None:
    """睡 seconds 秒，stop 置位就提前醒。seconds <= 0 时也让出一次事件循环。"""
    if seconds <= 0:
        await asyncio.sleep(0)
        return
    try:
        await asyncio.wait_for(stop.wait(), timeout=seconds)
    except asyncio.TimeoutError:
        pass


class _MatchMonitor:
    """成交监控：按固定节拍轮询 /v1/orders/matches，新成交过滤后分发告警。

    为了让"成交出现在接口里"到"告警进出站队列"之间尽量不白等，三件事互不阻塞：

    - 轮询按节拍发，不等上一个请求回来（最多 POLL_MAX_IN_FLIGHT 个在途）。所以轮询频率
      不受请求往返时间限制；某个请求卡住 / 特别慢，后面的照发，不会整条轮询跟着停。
      先回来的先处理，重叠的请求拉到同一笔成交时靠 seen 去重 —— "判重 + 标记"是一段
      不含 await 的同步代码，不会有两个轮询同时把同一笔当成新的。
      连续失败后退回保守模式（self.patient）：一次只发一个、耐心等应答，也就是以前的
      顺序轮询。接口整体变慢（几秒才应答）时，并行 + 短超时只会把每个请求都判成失败；
      保守模式下慢归慢，成交照样能拉到。应答速度恢复后自动回到并行。
    - 钱包显示名只让"需要查的那几笔"等，最多等 USERNAME_WAIT_SEC；同一批里名字已在
      缓存里的照常立刻入队，轮询也不停。
    - 发 Telegram 本来就是每个 chat 自己的出站队列（Telegram.enqueue）。
    """

    def __init__(
        self,
        cfg: Config,
        state: RuntimeState,
        predict: Predict,
        tg: Telegram,
        stop: asyncio.Event,
        feed: Optional[ChainFeed] = None,
        board: "Optional[leaderboard.Board]" = None,
    ) -> None:
        self.cfg = cfg
        self.state = state
        self.predict = predict
        self.tg = tg
        self.stop = stop
        self.perf = predict.perf
        # 网页盈亏看板：每条新成交（不管金额）都交给它记账，见 _feed_board
        self.board = board
        # ---- 链上直连（feed 为 None = 没开，下面这些都不会被用到）----
        self.feed = feed
        self.chain_task: "Optional[asyncio.Task[None]]" = None
        # outcome 的链上 token id → (市场, outcome, 名字是不是成交方带的那种写法)，
        # 从接口返回的成交里学来，见 _learn_tokens
        self.token_markets: Dict[str, Tuple[Dict[str, Any], Dict[str, Any], bool]] = {}
        # 两条通道互相去重：接口已经处理过的交易 → 拉到的时刻；链上读到过的交易 → 读到的时刻
        self.rest_txs: "OrderedDict[str, float]" = OrderedDict()
        self.chain_txs: "OrderedDict[str, float]" = OrderedDict()
        # 链上已经发了告警、还没在接口里出现的交易 → 发的时刻
        self.chain_unconfirmed: Dict[str, float] = {}
        # 接口轮询最近一次成功的时刻，以及"从什么时候起一直是通的"（中间断过就重新算）
        self.rest_ok_at = time.monotonic()
        self.rest_ok_since = self.rest_ok_at
        # seen 至少要装得下"一轮最多能拉回来的条数"的一倍半：每轮都会把拉回来的整页过一遍，
        # 页里的旧成交必须还在 seen 里，否则会被当成新成交反复推送。补单一轮最多 CATCH_UP_MAX_PAGES 页。
        # 默认的 10000 够用，这里只是防 MAX_SEEN_IDS 被配得太小。
        rows_per_round = MATCHES_PAGE_MAX * max(CATCH_UP_MAX_PAGES, cfg.matches_max_pages)
        self.seen_cap = max(cfg.max_seen_ids, rows_per_round * 3 // 2)
        self.seen: "OrderedDict[str, None]" = load_seen(cfg.seen_state_path, self.seen_cap)
        # 从磁盘加载到了 seen，说明这是重启续跑（不是空白首次部署）。续跑场景下
        # 历史事件已经在 seen 里了，"新事件"自然就是上次保存之后才发生的，可以直接告警。
        self.resumed_from_disk = bool(self.seen)
        self.raw_logged = False  # 只对第一笔事件记一次原始字段，便于调试解码
        self.seen_dirty = False
        self.seen_save_task: "Optional[asyncio.Task[None]]" = None
        self.seen_save_again = False
        self.last_seen_save = time.monotonic()
        self.heartbeat = dict.fromkeys(
            (
                "polls", "new", "late", "filtered", "main", "subs", "split",
                "chain_logs", "chain_alerts", "chain_unknown", "chain_stale",
            ),
            0,
        )
        self.heartbeat_since = time.monotonic()
        self.fail_streak = 0
        self.last_fail_at = 0.0
        self.patient = False     # 保守模式：连续失败后一次只发一个请求、耐心等应答
        self.pause_until = 0.0   # 这个时刻之前不发轮询（失败退避 / 被限速）
        # 从负无穷起算：机器刚开机时 time.monotonic() 还不到 600，从 0 起算会把头一次警告吞掉
        self.slow_interval_logged = float("-inf")
        self.polls: "set[asyncio.Task[bool]]" = set()
        self.dispatches: "set[asyncio.Task[None]]" = set()
        # 订单哈希 → 这张单的账，按最近一笔拉到的先后排着
        self.orders: "OrderedDict[str, _TakerOrder]" = OrderedDict()
        self.no_hash_logged = False

    # ---------- 主流程 ----------

    async def run(self) -> None:
        try:
            await self._first_round()
            if self.feed is not None and not self.stop.is_set():
                # 第一轮跑完再开：它定下了"哪些算历史成交"，链上通道只管这之后的新区块
                self.chain_task = asyncio.create_task(self._chain_loop())
            await self._tick_loop()
            await self._wind_down()
        finally:
            self._flush_orders()   # 被取消时；正常收尾在 _wind_down 里已经推完了
            # 正常收尾走到这里时两个集合都已经空了；被取消（收尾超时 / 任务被重启）时把
            # 子任务一并带走。等名字的那些告警在被取消时会先按短地址入队，不会丢。
            leftovers = [*self.polls, *self.dispatches]
            if self.chain_task is not None:
                leftovers.append(self.chain_task)
            for task in leftovers:
                task.cancel()
            if leftovers:
                await asyncio.gather(*leftovers, return_exceptions=True)

    def _interval(self) -> float:
        """当前实际用的轮询间隔：配置值，和这把 key 的限速撑得住的最短间隔，取大的。"""
        floor = self.predict.poll_interval_floor()
        if floor > self.cfg.poll_interval_sec:
            now = time.monotonic()
            if now - self.slow_interval_logged >= 600:
                self.slow_interval_logged = now
                quota = self.predict.matches_quota()
                LOG.warning(
                    "[matches] POLL_INTERVAL_SEC=%gs 超出了这把 key 的限速余量"
                    "（%s 次/分钟，本窗口还剩 %s 次），轮询自动放慢到 %.2fs 一次",
                    self.cfg.poll_interval_sec,
                    quota[0] if quota else "?", quota[1] if quota else "?", floor,
                )
            return floor
        return self.cfg.poll_interval_sec

    async def _first_round(self) -> None:
        """启动后的第一轮单独跑、跑成功为止：它定下"哪些算历史成交"（首次部署只 seed
        不补推 / 重启后补停机期间的单），后面重叠着跑的轮询都以它为基线。"""
        while not self.stop.is_set():
            if await self._poll_round(first=True):
                return
            await _sleep_or_stop(
                self.stop, max(self._interval(), self.pause_until - time.monotonic()),
            )

    async def _tick_loop(self) -> None:
        stop_waiter = asyncio.create_task(self.stop.wait())
        try:
            next_tick = time.monotonic()
            next_sweep = next_tick + REST_SWEEP_EVERY_SEC
            while not self.stop.is_set():
                now = time.monotonic()
                due = max(next_tick, self.pause_until)
                if now < due:
                    await _sleep_or_stop(self.stop, due - now)
                    continue
                if len(self.polls) >= (1 if self.patient else POLL_MAX_IN_FLIGHT):
                    # 名额用完了（接口这会儿很慢 / 保守模式）：等任意一个在途的回来再发下一个
                    await asyncio.wait(
                        {*self.polls, stop_waiter}, return_when=asyncio.FIRST_COMPLETED,
                    )
                    continue
                # 隔一阵把这一拍换成深拉（见 REST_SWEEP_EVERY_SEC）：请求数不变，捞晚入库的成交
                sweep = now >= next_sweep
                if sweep:
                    next_sweep = now + REST_SWEEP_EVERY_SEC
                task = asyncio.create_task(self._poll_round(sweep=sweep))
                self.polls.add(task)
                task.add_done_callback(self.polls.discard)
                # 固定节拍：下一拍从"这一拍本该开始的时刻"起算，不受请求耗时影响。
                # 已经落后超过一拍（等名额 / 刚从暂停里出来）就从现在重新起拍，不补发。
                interval = self._interval()
                next_tick += interval
                if next_tick <= now:
                    next_tick = now + interval
        finally:
            stop_waiter.cancel()

    async def _wind_down(self) -> None:
        """stop 置位后的正常收尾（被 cancel 不会到这）：在途的轮询给一点时间跑完，
        还在等名字的告警发出去，最后把攒着的 seen 写掉。"""
        if self.chain_task is not None:
            # 链上通道先停：它只在等节点应答 / 等下一拍的时候才会被打断，
            # "判重 → 标记 → 入队"是一段同步代码，不会停在半截
            self.chain_task.cancel()
            await asyncio.gather(self.chain_task, return_exceptions=True)
        if self.polls:
            _, late = await asyncio.wait(set(self.polls), timeout=POLL_STOP_GRACE_SEC)
            for task in late:
                task.cancel()
            if late:
                await asyncio.gather(*late, return_exceptions=True)
        self._flush_orders()   # 放在等 seen 写完之前：它推了告警也要落盘
        if self.dispatches:
            await asyncio.gather(*set(self.dispatches), return_exceptions=True)
        # 正在线程池里写的那一次等它写完，再决定要不要补写：线程里的写取消不掉，不等的话
        # 它可能落在下面这次同步写的后面，拿旧快照把新文件盖掉。
        if self.seen_save_task is not None:
            await asyncio.gather(self.seen_save_task, return_exceptions=True)
        if self.seen_dirty:
            save_seen(self.cfg.seen_state_path, self.seen)
            self.seen_dirty = False

    # ---------- 一轮轮询 ----------

    async def _poll_round(self, first: bool = False, sweep: bool = False) -> bool:
        """拉一轮、处理一轮。永远不抛异常（取消除外）；返回这一轮成功与否。
        sweep=True 是深拉（见 REST_SWEEP_EVERY_SEC）。"""
        started = time.monotonic()
        try:
            # 首次部署（seen 是空的）：没有"已知"成交可以停下，不能按补单的规矩一路翻满
            # max_pages 把全站历史拉下来；只 seed 深拉够得着的那一段（第一页按接口上限拉，
            # 不够覆盖最新那笔往前 REST_SWEEP_WINDOW_SEC 秒就接着翻）。只 seed 一小页的话，
            # 下面那些历史成交会被之后的深拉当成新的推出去。
            seeding = first and not self.resumed_from_disk
            late: "Optional[set[str]]" = set() if sweep else None
            fetched, hit_max = await self.predict.fetch_new_matches(
                seen_ids=self.seen,
                page_size=self.cfg.matches_page_size,
                max_pages=self.cfg.matches_max_pages,
                patient=self.patient,
                scan_back_sec=REST_SWEEP_WINDOW_SEC if sweep or seeding else 0.0,
                catch_up=not seeding,
                late_ids=late,
                # 告警时效以内的都要补到，多留一点余量给翻页本身花的时间；时效关了（0）就补到见过的为止
                catch_up_sec=(
                    self.cfg.max_alert_age_sec + REST_SWEEP_WINDOW_SEC
                    if self.cfg.max_alert_age_sec > 0 else float("inf")
                ),
            )
            finished = time.monotonic()
            took = finished - started
            if finished - self.rest_ok_at > CHAIN_REST_GAP_SEC:
                self.rest_ok_since = finished  # 接口刚断过一阵（失败 / 被限速暂停），从现在重新算
            self.rest_ok_at = finished
            alerted = self._ingest(fetched, hit_max, first=first, seeding=seeding, late_ids=late)
            health = self.perf.health
            health.pull_ok_at = finished
            health.pulled = True
            if self.fail_streak:
                LOG.info("[matches] 轮询恢复正常（之前连续失败 %d 次）", self.fail_streak)
                self.fail_streak = 0
            # 应答明显快于并行模式的"连接没动静"门槛，才算恢复：不然一回去又全部超时
            if self.patient and took < self.predict.poll_silence_sec * 2 / 3:
                self.patient = False
                LOG.info("[matches] 接口应答速度正常，回到并行轮询")
            # 节流规则见 SEEN_SAVE_INTERVAL_SEC
            if self.seen_dirty and (
                alerted or time.monotonic() - self.last_seen_save >= SEEN_SAVE_INTERVAL_SEC
            ):
                self._request_seen_save()
            return True
        except PredictRateLimited as exc:
            now = time.monotonic()
            already_paused = now < self.pause_until
            self.pause_until = max(self.pause_until, now + exc.wait)
            if not already_paused:  # 重叠在途的几个请求会一起撞上，只报一次
                LOG.warning(
                    "[matches] 触发 Predict 限速（429），轮询暂停 %.0fs 等这一分钟的窗口翻篇。"
                    "常见原因：同一个 app 的额度还有别的程序在用",
                    exc.wait,
                )
            self.perf.health.pull_error = ("被 Predict 限速 429", "rate limited by Predict (429)")
        except Exception as exc:
            self._poll_failed(started, exc)
        return False

    def _poll_failed(self, started: float, exc: Exception) -> None:
        """记一次轮询失败并安排退避。这里只记日志；断得久了（默认连着 10 分钟）由 HealthWatch
        通知管理员一次，零星的失败不往 Telegram 推（用户反馈是噪音）。

        第一次失败不退避：下一拍的请求就是重试，偶发的一次丢包 / 超时零点几秒就过去了。
        连着失败才把间隔拉长到 1s、2s、4s … 最多 POLL_MAX_BACKOFF_SEC：API key 失效这类
        "重试也没用"的错误，不至于每秒白发十次请求、刷十行日志。
        """
        if started < self.last_fail_at:
            return  # 和上一次失败是同一拨（重叠在途的请求一起挂了，比如连接断开），不重复计数
        now = time.monotonic()
        self.last_fail_at = now
        self.fail_streak += 1
        backoff = (
            0.0 if self.fail_streak == 1
            else min(POLL_MAX_BACKOFF_SEC, float(2 ** min(self.fail_streak - 2, 5)))
        )
        self.pause_until = max(self.pause_until, now + backoff)
        retry = f"{backoff:.0f}s 后重试" if backoff else "下一拍重试"
        if self.fail_streak >= 2 and not self.patient:
            self.patient = True
            retry += "；改为保守轮询（一次只发一个请求、耐心等应答）"
        health = self.perf.health
        if isinstance(exc, (asyncio.TimeoutError, httpx.TimeoutException)):
            reason = "请求超时"
            health.pull_error = (reason, "request timed out")
        elif isinstance(exc, httpx.HTTPStatusError):
            code = exc.response.status_code
            reason = f"HTTP {code}" + ("（检查 PREDICT_API_KEY）" if code in (401, 403) else "")
            health.pull_error = (
                (f"HTTP {code}，检查 PREDICT_API_KEY", f"HTTP {code}, check PREDICT_API_KEY") if code in (401, 403)
                else (f"HTTP {code}",) * 2
            )
        elif isinstance(exc, httpx.HTTPError):
            reason = f"网络异常 {exc!r}"
            health.pull_error = (f"网络异常 {type(exc).__name__}", f"network error {type(exc).__name__}")
        elif isinstance(exc, PredictBadResponse):
            reason = str(exc)
            health.pull_error = ("应答格式不对", "unexpected response format")
        else:
            health.pull_error = (
                f"处理成交时出错 {type(exc).__name__}", f"error while processing trades: {type(exc).__name__}",
            )
            # 不是网络 / 接口的问题，多半是处理逻辑出了岔子：带上完整 traceback
            LOG.error(
                "[matches] 监控成交出错（连续第 %d 次，%s）", self.fail_streak, retry,
                exc_info=exc,
            )
            return
        LOG.warning("[matches] 轮询失败（连续第 %d 次）：%s，%s", self.fail_streak, reason, retry)

    def _request_seen_save(self) -> None:
        """安排把 seen 写盘。写放在线程池里、由单独的任务盯着：文件可到几百 KB，同步写会
        卡住整个事件循环（包括 Telegram 应答和 fanout）；也不挂在哪一轮轮询上，轮询被
        取消不会把写到一半的落盘一起带走。

        同一时刻只有一个在写；写的过程中又有人要写，就在这一次写完后紧接着再写一次，
        保证"要求落盘时已经在 seen 里的"最终都在文件里。"""
        task = self.seen_save_task
        if task is not None and not task.done():
            self.seen_save_again = True
            return
        self.seen_save_task = asyncio.create_task(self._save_seen())

    async def _save_seen(self) -> None:
        while True:
            self.seen_save_again = False
            self.seen_dirty = False
            # 传快照：线程在写的这会儿，轮询还会往 seen 里加东西
            await asyncio.to_thread(save_seen, self.cfg.seen_state_path, list(self.seen))
            self.last_seen_save = time.monotonic()
            if not self.seen_save_again:
                return

    # ---------- 处理拉回来的成交（同步、中间不让出事件循环） ----------

    def _ingest(
        self,
        fetched: List[Tuple[str, Dict[str, Any]]],
        hit_max: bool,
        *,
        first: bool,
        seeding: bool,
        late_ids: "Optional[set[str]]" = None,
    ) -> int:
        """去重 → 过滤 → 分发。返回这一轮过了最低门槛的成交数（> 0 时调用方立刻把 seen 落盘）。
        late_ids：深拉捞到的、普通轮询看不到的那些（见 fetch_new_matches），只用来统计。"""
        cfg, state, seen = self.cfg, self.state, self.seen
        received_mono = time.monotonic()
        received_wall = time.time()

        # seed 那一轮本来就不追"已知"成交，不算追不上
        if hit_max and not seeding:
            self._log_unfilled_gap(fetched, received_wall)

        # 每次会话第一笔成交，把完整 JSON 写到日志（截断 4000 字符）。
        # 这样金额编码、tx 哈希字段、用户名字段任何位置改了，都能从日志一眼看出。
        if fetched and not self.raw_logged:
            ev0 = fetched[0][1]
            try:
                raw_dump = json.dumps(ev0, ensure_ascii=False, default=str, sort_keys=True)
            except Exception:
                raw_dump = repr(ev0)
            LOG.info("[match raw event] %s", raw_dump[:4000])
            # 列出我们目前提取出来的关键字段，跟原始 JSON 对照
            taker0 = ev0.get("taker") if isinstance(ev0.get("taker"), dict) else {}
            LOG.info(
                "[match parsed] tx=%s signer=%s amount=%s price=%s notional=%s",
                extract_tx_hash(ev0),
                extract_signer(ev0),
                to_decimal(
                    ev0.get("amountFilled") or taker0.get("amount"), cfg.shares_wei_decimals,
                    wei_floor=SHARES_WEI_FLOOR,
                ),
                to_decimal(
                    ev0.get("priceExecuted") or taker0.get("price"),
                    cfg.usdt_wei_decimals, wei_floor=PRICE_WEI_FLOOR,
                ),
                event_value_usdt(ev0, cfg),
            )
            self.raw_logged = True

        # 关键：所有拉到的事件先记 seen（不管金额大小）。否则低于阈值的小单
        # 永远不进 seen，会被下一轮重复拉取、重复解析、重复打日志——
        # 行情清淡时等于每轮都在做无用功，还可能虚假触发 hit_max。
        # 接口按时间倒序返回，这里反过来按"旧 → 新"处理：seen 的淘汰顺序、
        # 后面的发送顺序都跟成交的先后一致。
        # 这里的判重不能省：重叠着跑的另一个轮询可能刚把同一笔标记过。
        fetched_n = len(fetched)
        # (成交, 是不是深拉才捞到的晚入库成交)
        new_events: List[Tuple[Dict[str, Any], bool]] = []
        for eid, ev in reversed(fetched):
            if eid in seen:
                continue
            seen[eid] = None
            new_events.append((ev, late_ids is not None and eid in late_ids))
        new_n = len(new_events)
        if new_n:
            self.seen_dirty = True

        while len(seen) > self.seen_cap:
            seen.popitem(last=False)

        # 决定本轮要不要真发告警：
        # - 不是第一轮（已经跑过）→ 永远发
        # - 第一轮 + 有 seen 文件（重启续跑）→ "fresh" 是上次保存后的新单 → 发
        # - 第一轮 + 无 seen 文件（首次部署 / 状态丢失）→ 默认静默 seed，
        #   除非显式 ALERT_ON_STARTUP=true 让用户主动选择补推历史
        should_alert = (not seeding) or cfg.alert_on_startup

        # 客户端按 notional value 过滤。门槛取"全局 + 所有订阅者中最低值"，
        # 让每个订阅者都能拿到 ≥ 自己门槛的成交。后续在分发处再按各自门槛二次筛。
        # notional 在这里算一次，随事件一路传到 _dispatch_match，不再重复解析。
        # 绝大多数轮次没有新成交，那时连最低门槛都不用算。
        min_threshold = state.threshold_usdt
        health = self.perf.health
        # (成交, 金额, 成交 → 拉到 的秒数（时间戳缺失为 None）, 是不是深拉捞到的晚入库成交)
        fresh: List[Tuple[Dict[str, Any], Decimal, Optional[float], bool]] = []
        late_n = 0
        if new_events:
            health.trade_at = received_mono
            min_threshold = self._min_threshold()
            feed_lag = self.perf.feed_lag
            chained = self.feed is not None
            for ev, late in new_events:
                ts = parse_iso_ts(ev.get("executedAt") or ev.get("createdAt"))
                lag = received_wall - ts.timestamp() if ts is not None else None
                # 启动后第一轮拉到的是停机期间 / 历史的成交，不算进"出数延迟"的统计
                if lag is not None and not first:
                    feed_lag.append((received_mono, lag))
                if late:
                    late_n += 1
                    self.perf.late_rows.append(received_mono)
                chain_sent = chained and self._chain_handled(ev, received_mono)
                try:
                    notional = event_value_usdt(ev, cfg)
                except Exception:
                    # 单笔解码异常不能连累同一批的其它成交（它们已经进了 seen，
                    # 这一轮不处理就再也不会被处理）
                    LOG.exception("[matches] 成交金额解码异常，跳过这一笔")
                    continue
                if notional > 0:
                    health.valued_at = received_mono
                    if cfg.split_order_wait_sec > 0:
                        realtime_fill = lag is None or not 0 < cfg.max_alert_age_sec < lag
                        try:
                            self._note_fill(
                                ev, notional, ts, lag, received_mono, min_threshold,
                                live=should_alert and realtime_fill,
                            )
                        except Exception:
                            LOG.exception("[orders] 按整单算账出错，这一笔只看单笔")
                if chain_sent:
                    continue  # 这笔交易的告警已经由链上通道发过了
                if notional >= min_threshold:
                    fresh.append((ev, notional, lag, late))
        filtered_n = len(fresh)

        # 实时性过滤：丢掉 executedAt 距 now 超过 max_alert_age_sec 的事件。
        # 触发场景：bot 重启回放、Predict API 滞后追溯、用户切阈值后 fanout 才命中
        # 旧单 —— 这些都不算"实时"，推出去会让用户看到 "延迟 7 分钟" 这种过时告警。
        # 仍把它们留在 seen 里（避免下一轮再重复评估），只是不发。
        if fresh and cfg.max_alert_age_sec > 0:
            limit_sec = cfg.max_alert_age_sec
            realtime = [item for item in fresh if item[2] is None or item[2] <= limit_sec]
            stale_n = len(fresh) - len(realtime)
            if stale_n:
                LOG.info(
                    "[matches] 丢弃 %d 个过时事件（>%ds 旧），保留 %d 个实时",
                    stale_n, limit_sec, len(realtime),
                )
            fresh = realtime

        # 每轮统计存进 state.last_iter_stats 便于排障（入队了多少条见日志和心跳）。
        state.last_iter_stats = {
            "ts": datetime.now(timezone.utc).isoformat(),
            "fetched": fetched_n,
            "new": new_n,
            "filtered": filtered_n,
            "min_threshold": str(min_threshold),
            "fresh": len(fresh),
            "subs_count": len(state.subscribers),
            "global_threshold": str(state.threshold_usdt),
        }
        round_info = (fetched_n, new_n, filtered_n, min_threshold, len(fresh))

        if fresh and not should_alert:
            LOG.info(
                "首次启动（无 seen 文件），已记录 %d 条历史成交但不告警，等下一轮新单",
                len(fresh),
            )
        elif fresh:
            # fresh 已经是"旧 → 新"，按成交先后入队。
            batch = [
                (ev, notional, AlertTrace(executed_lag=lag, seen_at=received_mono, late=late))
                for ev, notional, lag, late in fresh
            ]
            self._alert(batch, round_info)
        else:
            # 没有过阈值成交的轮次（0.1s 一轮，绝大多数什么都没发生）不逐轮打 INFO，
            # 汇总成每分钟一行心跳。要逐轮看就把 LOG_LEVEL 调成 DEBUG。
            LOG.debug(
                "[matches] fetched=%d new=%d filtered=%d(min_th=$%s) fresh=0",
                fetched_n, new_n, filtered_n, min_threshold,
            )

        if self.board is not None and new_events:
            # 看板记账排到下一轮事件循环：这一轮入队的告警先发出去，记账不占告警的时间
            asyncio.get_running_loop().call_soon(self._feed_board, [ev for ev, _late in new_events])

        hb = self.heartbeat
        hb["polls"] += 1
        hb["new"] += new_n
        hb["late"] += late_n
        # 首次启动只记不发的那一轮不算进"过阈值"，不然第一行心跳会对不上入队数
        if should_alert:
            hb["filtered"] += filtered_n
        if self.chain_unconfirmed:
            if hit_max:
                # 接口这一轮翻满了页还没追上，中间有一段成交它再也不会返回了：
                # 之前链上发的那些没法核对，不再跟踪（不然到点会被误报成"没确认"）
                self.chain_unconfirmed.clear()
            else:
                self._sweep_unconfirmed(received_mono)
        if received_mono - self.heartbeat_since >= MONITOR_HEARTBEAT_SEC:
            self._log_heartbeat(received_mono)
        return filtered_n

    def _log_unfilled_gap(self, fetched: List[Tuple[str, Dict[str, Any]]], now_wall: float) -> None:
        """补单翻到头，还是没接上以前处理过的成交：说清楚从哪一刻往前没补、影不影响告警。"""
        stamps = [t for t in (_executed_epoch(ev) for _eid, ev in fetched[-MATCHES_PAGE_MAX:]) if t is not None]
        limit = self.cfg.max_alert_age_sec
        since = "?"
        if stamps:
            tz, _label = get_display_tz(self.cfg.display_tz)
            since = datetime.fromtimestamp(min(stamps), tz).strftime("%m-%d %H:%M:%S")
        if stamps and 0 < limit <= now_wall - min(stamps):
            LOG.warning(
                "[matches] 停机或断流太久，补回了 %d 条，%s 之前的没有补（已经超过 %d 秒的告警时效，不会推送）",
                len(fetched), since, limit,
            )
        else:
            LOG.warning(
                "[matches] 往回翻了 %d 条仍未追上处理过的成交，%s 之前的可能有大单漏报"
                "（成交太密，可以调大 MATCHES_MAX_PAGES）",
                len(fetched), since,
            )

    def _feed_board(self, events: List[Dict[str, Any]]) -> None:
        """把新成交交给看板记账（旧 → 新）。看板自己兜住所有异常，这里不会抛。"""
        board = self.board
        if board is None:
            return
        for ev in events:
            board.ingest_live(ev)

    def _thresholds(self) -> Iterable[Decimal]:
        """所有可能收到告警的接收方的门槛：全局阈值，加上每个订阅者自己的。"""
        state = self.state
        yield state.threshold_usdt
        for _cid, _info in state.subscribers.items():
            # Telegram 已拒收的订阅者、主频道残留的订阅条目都不会被分发，
            # 不参与拉低门槛
            if _info.get("unreachable") or _cid == state.main_chat_id:
                continue
            try:
                sub_th = Decimal(str(_info.get("threshold_usdt", "0")))
                if not sub_th > 0:
                    continue
            except (InvalidOperation, ValueError, TypeError):
                continue
            yield sub_th

    def _min_threshold(self) -> Decimal:
        """这些门槛里最低的那个。成交额过了它才值得往下走，到分发时再按每个接收方自己的门槛筛一遍。"""
        return min(self._thresholds())

    # ---------- 拆单：按整单合计再看一遍 ----------

    def _note_fill(
        self,
        ev: Dict[str, Any],
        notional: Decimal,
        executed: Optional[datetime],
        lag: Optional[float],
        now: float,
        min_threshold: Decimal,
        *,
        live: bool,
    ) -> None:
        """把一笔成交记到它那张单上。一张大单吃掉很多个小挂单时，每一笔都可能过不了门槛，只看单笔
        就漏了（24 小时里这样的单：$1,000 门槛 209 张，$100 门槛 4867 张）。合计过了线，就等这张单
        安静下来再按整单推一条；已经收到过单笔告警的接收方不会再收到（见 SplitInfo.over）。

        live=False：首次启动的历史成交、过了告警时效的，只记账，不为它们推。"""
        taker = ev.get("taker")
        key = taker.get("hash") if isinstance(taker, dict) else None
        if not isinstance(taker, dict) or not isinstance(key, str) or not key:
            if not self.no_hash_logged:
                self.no_hash_logged = True
                LOG.warning("[orders] 接口返回的成交不带订单哈希（taker.hash），拆开的单没法合起来算，只看单笔")
            return
        orders = self.orders
        order = orders.get(key)
        if order is None:
            while orders and now - next(iter(orders.values())).seen_at > SPLIT_KEEP_SEC:
                orders.popitem(last=False)
            order = orders[key] = _TakerOrder()
        else:
            orders.move_to_end(key)
        order.fills += 1
        order.total += notional
        order.shares += to_decimal(
            ev.get("amountFilled") or taker.get("amount"), self.cfg.shares_wei_decimals,
            wei_floor=SHARES_WEI_FLOOR,
        )
        order.largest = max(order.largest, notional)
        order.seen_at = now
        if order.fills == 1:
            return
        if order.event is None or (
            executed is not None and (order.executed is None or executed >= order.executed)
        ):
            order.event, order.executed, order.lag = ev, executed, lag
        if not live or order.total.quantize(SPLIT_DUST) < min_threshold:
            return
        if order.timer is None:
            order.deadline = now + SPLIT_MAX_WAIT_SEC
            # 反正要等，顺便先把名字查好
            self.predict.start_username_lookups({extract_signer(ev)})
        else:
            order.timer.cancel()
        order.timer = asyncio.get_running_loop().call_later(
            max(0.0, min(self.cfg.split_order_wait_sec, order.deadline - now)), self._order_quiet, order,
        )

    def _order_quiet(self, order: _TakerOrder, closing: bool = False) -> None:
        """一张单安静下来了：整单合计过了谁的门槛、又没有哪一笔单独过，就给谁推一条。
        之后再有晚到的成交，只推给这一次合计还没过线的接收方，不会给同一个人推两遍。"""
        order.timer = None
        try:
            total = order.total.quantize(SPLIT_DUST)
            over = max(order.largest, order.settled)
            order.settled = total
            if order.event is None or not any(over < th <= total for th in self._thresholds()):
                return
            event = {
                **order.event,
                "amountFilled": order.shares,
                "valueUsdt": total,
                "splitOrder": SplitInfo(fills=order.fills, largest=order.largest, over=over),
            }
            batch = [(event, total, AlertTrace(executed_lag=order.lag, seen_at=order.seen_at, source="split"))]
            info = f"[orders] 一张单拆成 {order.fills} 笔成交，合计 ${total:.2f}，最大一笔 ${order.largest:.2f}"
            self.heartbeat["split"] += 1
            if closing:
                self._dispatch_group(batch, info)   # 要退出了，名字不等了
            else:
                self._alert(batch, info)
            self._request_seen_save()   # 和单笔告警一样立刻落盘，重启后不会再推一遍
        except Exception:
            self.perf.health.note_crash()
            LOG.exception("[orders] 按整单推送出错")

    def _flush_orders(self) -> None:
        """要停了：还在等安静的那些单不再等，按现在攒到的合计推。"""
        for order in list(self.orders.values()):
            if order.timer is not None:
                order.timer.cancel()
                self._order_quiet(order, closing=True)

    def _log_heartbeat(self, now: float) -> None:
        hb = self.heartbeat
        span = now - self.heartbeat_since
        rtt = self.perf.summarize(self.perf.poll_rtt, span, now)
        lag = self.perf.summarize(self.perf.feed_lag, span, now)
        LOG.info(
            "[matches] 心跳：近 %.0fs 轮询 %d 次%s，新成交 %d 条%s%s，"
            "过阈值 %d 条%s → 入队 main=%d subs=%d；待发 %d 条%s",
            span, hb["polls"],
            f"（往返中位 {rtt['p50'] * 1000:.0f}ms）" if rtt else "",
            hb["new"],
            f"（成交→拉到 中位 {lag['p50']:.2f}s）" if lag else "",
            f"，其中 {hb['late']} 条入库晚、排到了第一页后面，靠深拉补到" if hb["late"] else "",
            hb["filtered"], f"、按整单推 {hb['split']} 张" if hb["split"] else "", hb["main"], hb["subs"],
            self.tg.pending_alerts(),
            self._chain_heartbeat(span, now) if self.feed is not None else "",
        )
        self.heartbeat = dict.fromkeys(hb, 0)
        self.heartbeat_since = now

    # ---------- 分发 ----------

    def _alert(
        self,
        batch: List[Tuple[Dict[str, Any], Decimal, AlertTrace]],
        round_info: Any,
    ) -> None:
        """把一批过阈值的成交送去分发。钱包显示名已在缓存里的立刻入队；
        要现查名字的那几笔转到后台，最多等 USERNAME_WAIT_SEC，不拖住别的成交和轮询。
        名字只是锦上添花，这一步出任何岔子都不能挡住发告警。"""
        missing: "set[str]" = set()
        try:
            signers = {extract_signer(ev) for ev, _, _ in batch}
            signers.discard("")
            missing = self.predict.usernames_missing(signers)
            if missing and self.predict.username_wait_sec <= 0:
                # 配置成"完全不等"：查询照起，结果留给这个钱包的下一单
                self.predict.start_username_lookups(missing)
                missing = set()
        except Exception:
            LOG.exception("[username] 检查用户名缓存异常，这一批按短地址发")
            missing = set()

        if not missing:
            self._dispatch_group(batch, round_info)
            return
        ready = [item for item in batch if extract_signer(item[0]) not in missing]
        waiting = [item for item in batch if extract_signer(item[0]) in missing]
        if ready:
            self._dispatch_group(ready, round_info)
        task = asyncio.create_task(self._dispatch_when_named(waiting, missing, round_info))
        self.dispatches.add(task)
        task.add_done_callback(self.dispatches.discard)

    async def _dispatch_when_named(
        self,
        group: List[Tuple[Dict[str, Any], Decimal, AlertTrace]],
        signers: "set[str]",
        round_info: Any,
    ) -> None:
        started = time.monotonic()
        try:
            await self.predict.warm_usernames(signers)
        except asyncio.CancelledError:
            # 收尾超时被取消：名字不等了，告警照发
            self._dispatch_group(group, round_info, time.monotonic() - started)
            raise
        except Exception:
            LOG.exception("[username] 预热用户名缓存异常，这一批按短地址发")
        waited = time.monotonic() - started
        self.perf.name_wait.append((time.monotonic(), waited))
        self._dispatch_group(group, round_info, waited)

    def _dispatch_group(
        self,
        group: List[Tuple[Dict[str, Any], Decimal, AlertTrace]],
        round_info: Any,
        name_wait: float = 0.0,
    ) -> None:
        """round_info 只用来写日志：接口那一轮的统计（元组），或者一句描述（字符串：链上那一批、按整单推的）。"""
        sent_main = 0
        sent_subs = 0
        worst_lag: Optional[float] = None
        for ev, notional, trace in group:
            trace.name_wait = name_wait
            if trace.executed_lag is not None and (worst_lag is None or trace.executed_lag > worst_lag):
                worst_lag = trace.executed_lag
            try:
                to_main, to_subs = _dispatch_match(
                    ev, self.cfg, self.state, self.tg, self.predict, notional, trace,
                )
                sent_main += int(to_main)
                sent_subs += to_subs
                self.perf.health.note_built()
            except Exception:
                self.perf.health.note_crash()
                LOG.exception(
                    "[matches] 单笔事件分发异常 tx=%s — 继续下一笔",
                    extract_tx_hash(ev)[:16],
                )
        self.heartbeat["main"] += sent_main
        self.heartbeat["subs"] += sent_subs
        if isinstance(round_info, str):
            LOG.info(
                "%s → 入队 main=%d subs=%d/%d｜%s %s，等名字 %.0fms",
                round_info, sent_main, sent_subs, len(self.state.subscribers),
                "出块→读到" if group and group[0][2].source == "chain" else "成交→拉到",
                f"{worst_lag:.2f}s" if worst_lag is not None else "?",
                name_wait * 1000,
            )
            return
        fetched_n, new_n, filtered_n, min_threshold, fresh_n = round_info
        LOG.info(
            "[matches] fetched=%d new=%d filtered=%d(min_th=$%s) fresh=%d"
            " → 入队 main=%d subs=%d/%d｜成交→拉到 %s，等名字 %.0fms",
            fetched_n, new_n, filtered_n, min_threshold, fresh_n,
            sent_main, sent_subs, len(self.state.subscribers),
            f"{worst_lag:.2f}s" if worst_lag is not None else "?",
            name_wait * 1000,
        )

    # ---------- 链上直连 ----------

    def _learn_tokens(self, ev: Dict[str, Any]) -> None:
        """从接口返回的一笔成交里，记下它那个市场各个 outcome 的链上 token id。
        链上日志里只有 token id，靠这张表才知道是哪个市场、哪个选项。

        outcome 的名字有两个来源，写法不一定一样（体育类市场：成交方带的是 "Celtics" / "Over"，
        市场自带的列表里是 "BOS" / "Over 212.5"）。卡片用的是成交方带的那个，所以以它为准，
        每次都按最新的记（市场改了标题也跟着变）；市场列表只用来补上"还没人成交过"的那一边
        （名字按 party_outcome_name 换成成交方的写法），等它有了成交再换成成交方给的。
        """
        market = ev.get("market")
        if not isinstance(market, dict):
            return
        known = self.token_markets
        slim: Optional[Dict[str, Any]] = None
        makers = ev.get("makers")
        parties = [ev.get("taker"), *(makers if isinstance(makers, list) else ())]
        listed = market.get("outcomes")
        for exact, outcomes in (
            (True, [p.get("outcome") for p in parties if isinstance(p, dict)]),
            (False, listed if isinstance(listed, list) else ()),
        ):
            for outcome in outcomes:
                if not isinstance(outcome, dict):
                    continue
                token = str(outcome.get("onChainId") or "")
                if not token or (not exact and token in known):
                    continue
                if slim is None:
                    slim = {key: market[key] for key in _CHAIN_MARKET_KEYS if market.get(key) is not None}
                    if _HANDICAP_RE.fullmatch(market_title_of(market)):
                        slim["sides"] = market_sides(market)   # 让分卡片要靠两边的队名认正负号
                known[token] = (
                    slim,
                    {
                        "name": outcome.get("name") if exact else party_outcome_name(outcome),
                        "indexSet": outcome.get("indexSet"),
                        "onChainId": token,
                    },
                    exact,
                )
        while len(known) > CHAIN_TOKEN_CACHE_MAX:
            del known[next(iter(known))]

    def _chain_handled(self, ev: Dict[str, Any], now: float) -> bool:
        """链上直连开着时，接口拉到的每笔新成交都先过这里：学它的市场、记下交易哈希，
        并回答"这笔交易的告警是不是已经由链上通道发过了"（发过 → 接口这边不再发）。"""
        self._learn_tokens(ev)
        tx = extract_tx_hash(ev).lower()
        if not _TX_HASH_RE.fullmatch(tx):
            # 两条通道靠交易哈希认出"是同一笔"。接口哪天不给了（或者给的不是链上的哈希），
            # 就没法去重，继续读链只会每单发两遍 —— 停掉链上通道，退回只走接口。
            feed = self.feed
            if feed is not None and not feed.disabled:
                feed.disabled = "接口返回的成交不带交易哈希，没法和链上去重"
                LOG.error("[chain] %s。链上直连已停用，告警只走 Predict 接口", feed.disabled)
            return False
        if tx not in self.rest_txs:
            self.rest_txs[tx] = now
            if len(self.rest_txs) > CHAIN_TX_MEMORY:
                self.rest_txs.popitem(last=False)
            chain_at = self.chain_txs.get(tx)
            if chain_at is not None:
                self.perf.chain_lead.append((now, now - chain_at))
        if ("tx:" + tx) not in self.seen:
            return False
        self.chain_unconfirmed.pop(tx, None)
        return True

    async def _chain_warmup(self) -> None:
        """开始读链之前，把最近几百笔成交过一遍，先认识一批正在交易的市场。
        不是必须的：没认识的市场，头一笔成交由接口发，同时也就认识了。所以失败了不重试。"""
        after: Optional[str] = None
        try:
            for _ in range(CHAIN_WARMUP_PAGES):
                params: Dict[str, Any] = {"first": MATCHES_PAGE_MAX}
                if after:
                    params["after"] = after
                data = await self.predict.get("/v1/orders/matches", params=params, patient=True)
                rows = data.get("data") or []
                for ev in rows:
                    if isinstance(ev, dict):
                        self._learn_tokens(ev)
                after = data.get("cursor") or (data.get("pageInfo") or {}).get("endCursor")
                if not after or len(rows) < MATCHES_PAGE_MAX:
                    break
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            LOG.info("[chain] 预热市场表没跑完（%s），不影响使用", type(exc).__name__)

    async def _chain_loop(self) -> None:
        """链上通道的轮询：一次只发一个请求、按固定节拍；出错由 ChainFeed 记账和退避。
        这里出任何岔子都只影响链上通道自己，接口轮询那条通道不受牵连。"""
        feed = self.feed
        assert feed is not None
        try:
            await self._chain_poll_forever(feed)
        except asyncio.CancelledError:
            raise
        except Exception:
            # 循环里该兜的都兜了，走到这里是代码有 bug。没人等这个任务的结果，不记下来的话
            # 链上通道就悄悄没了：写日志，并标成停用，/speed 和心跳里都看得到。
            feed.disabled = "链上通道内部出错，详见日志"
            LOG.exception("[chain] 链上通道意外退出，已停用，告警只走 Predict 接口")

    async def _chain_poll_forever(self, feed: ChainFeed) -> None:
        interval = self.cfg.chain_poll_interval_sec
        feed.forget_position()
        await self._chain_warmup()
        LOG.info(
            "[chain] 链上直连已开启：节点 %s，每 %gs 读一次官方交易所合约的成交日志（已认识 %d 个市场选项）",
            feed.host, interval, len(self.token_markets),
        )
        next_tick = time.monotonic()
        while not self.stop.is_set() and not feed.disabled:
            now = time.monotonic()
            due = max(next_tick, feed.pause_until)
            if now < due:
                await _sleep_or_stop(self.stop, due - now)
                continue
            try:
                logs = await feed.poll()
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                feed.note_failure(exc)
            else:
                feed.note_ok()
                if logs:
                    try:
                        self._chain_ingest(logs)
                    except Exception:
                        LOG.exception("[chain] 处理链上日志出错（这一批留给接口发）")
            # 固定节拍；请求比间隔还慢时紧接着发下一个，不重叠也不补发
            next_tick = max(next_tick + interval, time.monotonic())

    def _chain_ingest(self, logs: List[Dict[str, Any]]) -> None:
        """处理节点新给的一批日志：解码 → 去重 → 过阈值的拼成事件送去分发。
        和接口那边的 _ingest 一样是一段不含 await 的同步代码，两边的"判重 + 标记"不会交错。"""
        hb = self.heartbeat
        now_mono = time.monotonic()
        now_wall = time.time()
        # 按交易分组。同一笔交易的日志在同一个区块里，节点一定一起给
        by_tx: Dict[str, List[ChainTrade]] = {}
        for lg in logs:
            if lg.get("removed"):
                tx = str(lg.get("transactionHash") or "").lower()
                if tx in self.chain_unconfirmed:
                    LOG.warning(
                        "[chain] 区块重组：已发告警的成交 tx=%s 所在的区块被换掉了。"
                        "交易通常会被重新打包（不会再发一遍）；一直没被打包的话稍后会再报一条", tx,
                    )
                continue
            trade = parse_orders_matched(lg)
            if trade is None:
                continue
            if trade.block_ts is None:
                # 没有出块时间，就分不清这条日志是刚发生的、还是节点落后 / 追块时吐出来的老成交，
                # 卡片上的成交时间和延迟也没处来。这种节点不用。
                feed = self.feed
                if feed is not None and not feed.disabled:
                    feed.disabled = "节点给的日志不带出块时间（blockTimestamp），没法判断成交的新旧"
                    LOG.error(
                        "[chain] %s。链上直连已停用，告警只走 Predict 接口；换一个节点（BSC_RPC_URL）后重启",
                        feed.disabled,
                    )
                return
            by_tx.setdefault(trade.tx, []).append(trade)
        if not by_tx:
            return
        hb["chain_logs"] += sum(len(trades) for trades in by_tx.values())

        min_threshold = self._min_threshold()
        batch: List[Tuple[Dict[str, Any], Decimal, AlertTrace]] = []
        claimed: List[str] = []
        for tx, trades in by_tx.items():
            try:
                picked = self._chain_pick(tx, trades, min_threshold, now_mono, now_wall)
            except Exception:
                LOG.exception("[chain] 解析链上成交出错 tx=%s（留给接口发）", tx)
                continue
            if picked:
                claimed.append(tx)
                batch.extend(picked)
        while len(self.chain_txs) > CHAIN_TX_MEMORY:
            self.chain_txs.popitem(last=False)
        if not batch:
            return

        # 先标记、再入队，中间没有会失败的步骤：标记了就一定发出去，
        # 接口稍后拉到同一笔交易时看到标记就不再发。
        for tx in claimed:
            self.seen["tx:" + tx] = None
            self.chain_unconfirmed[tx] = now_mono
        self.seen_dirty = True
        hb["filtered"] += len(batch)
        hb["chain_alerts"] += len(batch)
        self._alert(batch, f"[chain] 日志 {len(logs)} 条，过阈值 {len(batch)} 笔(min_th=${min_threshold})")
        self._request_seen_save()  # 有告警发出去 → 立刻落盘，重启后接口那边才不会补发一遍

    def _chain_pick(
        self,
        tx: str,
        trades: List[ChainTrade],
        min_threshold: Decimal,
        now_mono: float,
        now_wall: float,
    ) -> List[Tuple[Dict[str, Any], Decimal, AlertTrace]]:
        """一笔交易里的成交，哪些该由链上通道发。返回空列表 = 这笔交易链上不管，留给接口。"""
        cfg, perf = self.cfg, self.perf
        rest_at = self.rest_txs.get(tx)
        if rest_at is not None:
            # 接口先拉到了（节点这会儿落后）：已经按接口那边的流程处理过
            perf.chain_lead.append((now_mono, rest_at - now_mono))
            return []
        if tx in self.chain_txs or ("tx:" + tx) in self.seen:
            return []  # 处理过了：区块重组后交易被重新打包，或者 bot 重启前发过
        self.chain_txs[tx] = now_mono

        block_ts = trades[0].block_ts
        if block_ts is None:
            return []  # _chain_ingest 已经拦过，这里只是不让类型为 None 的值往下走
        lag = now_wall - block_ts
        perf.chain_lag.append((now_mono, lag))
        # 出块时间和本机时间对不上（太旧，或者跑到了未来）的都不发
        if abs(lag) > CHAIN_MAX_AGE_SEC or (0 < cfg.max_alert_age_sec < lag):
            self.heartbeat["chain_stale"] += len(trades)
            return []

        usdt_scale = Decimal(10) ** cfg.usdt_wei_decimals
        big: List[Tuple[ChainTrade, Decimal]] = []
        for trade in trades:
            notional = (Decimal(trade.usdt_wei) / usdt_scale).quantize(USDT_DUST)
            if notional >= min_threshold:
                big.append((trade, notional))
        if not big:
            return []
        # 去重是按交易哈希做的，所以一笔交易要么由链上把该发的都发了、要么整笔留给接口：
        # 过了阈值的成交里只要有一条认不出市场，就整笔留给接口。
        known = [self.token_markets.get(trade.token_id) for trade, _ in big]
        if any(hit is None for hit in known):
            perf.chain_miss.append((now_mono, float(max(notional for _, notional in big))))
            self.heartbeat["chain_unknown"] += 1
            return []
        out: List[Tuple[Dict[str, Any], Decimal, AlertTrace]] = []
        for (trade, notional), hit in zip(big, known):
            if hit is None:
                continue
            event = chain_trade_event(trade, hit[0], hit[1], notional, cfg)
            out.append((event, notional, AlertTrace(executed_lag=lag, seen_at=now_mono, source="chain")))
        return out

    def _sweep_unconfirmed(self, now: float) -> None:
        """链上发过告警的成交，过了 CHAIN_CONFIRM_SEC 还没在接口里出现的，报一条日志、不再跟踪。

        只算"接口一直通着"的时间：接口自己断过的话（失败 / 被限速暂停），从它恢复时重新算，
        不然接口一恢复就会把断线期间的告警全报成"没确认"。"""
        for tx, sent_at in list(self.chain_unconfirmed.items()):
            waited = now - max(sent_at, self.rest_ok_since)
            if waited < CHAIN_CONFIRM_SEC:
                continue
            del self.chain_unconfirmed[tx]
            self.perf.chain_orphans.append((now, now - sent_at))
            LOG.warning(
                "[chain] 链上已发告警的成交 tx=%s，过了 %.0fs 还没出现在 Predict 接口里："
                "所在区块可能被重组丢掉了（这笔单最后没成交），也可能只是接口没收录",
                tx, now - sent_at,
            )

    def _chain_heartbeat(self, span: float, now: float) -> str:
        """心跳日志里链上通道的那一段。"""
        feed, hb, perf = self.feed, self.heartbeat, self.perf
        assert feed is not None
        if feed.disabled:
            return f"｜链上：已停用（{feed.disabled}）"
        parts = [f"日志 {hb['chain_logs']} 条", f"先发 {hb['chain_alerts']} 笔"]
        if hb["chain_unknown"]:
            parts.append(f"{hb['chain_unknown']} 笔大单的市场还没见过（留给接口发了）")
        if hb["chain_stale"]:
            parts.append(f"{hb['chain_stale']} 条到得太晚没用（节点落后，或者本机时钟不准）")
        lead = perf.summarize(perf.chain_lead, span, now)
        if lead:
            parts.append(f"比接口早 中位 {lead['p50']:.2f}s")
        rtt = perf.summarize(perf.chain_rtt, span, now)
        if rtt:
            parts.append(f"节点往返 {rtt['p50'] * 1000:.0f}ms")
        if not feed.healthy and feed.last_error:
            parts.append(f"节点这会儿不通（{feed.last_error}）")
        return "｜链上：" + "，".join(parts)


async def monitor_matches(
    cfg: Config,
    state: RuntimeState,
    predict: Predict,
    tg: Telegram,
    stop: asyncio.Event,
    feed: Optional[ChainFeed] = None,
    board: "Optional[leaderboard.Board]" = None,
) -> None:
    await _MatchMonitor(cfg, state, predict, tg, stop, feed, board).run()


# -------------------- 每小时摘要 --------------------


def _format_duration_label(seconds: int, lang: str = "zh") -> str:
    """3600 → '1 小时' / '1h'; 1800 → '30 分钟' / '30m'; 等。"""
    if seconds <= 0:
        return "0"
    if seconds % 3600 == 0:
        n = seconds // 3600
        return f"{n} 小时" if lang == "zh" else f"{n}h"
    if seconds % 60 == 0:
        n = seconds // 60
        return f"{n} 分钟" if lang == "zh" else f"{n}m"
    return f"{seconds} 秒" if lang == "zh" else f"{seconds}s"


def _parse_duration(raw: str) -> Optional[int]:
    """
    /set_summary 接受：60（默认分钟）、30s、2h、0（关闭）。
    返回秒数；None = 解析失败；0 = 关闭。
    """
    s = (raw or "").strip().lower()
    if not s:
        return None
    # 0 = 关
    if s in {"0", "off", "disable", "none", "关"}:
        return 0
    # 单位后缀
    multiplier = 60  # 默认分钟
    if s.endswith(("s", "秒")):
        s = s.rstrip("s秒")
        multiplier = 1
    elif s.endswith(("m", "min", "分", "分钟")):
        for suffix in ("min", "分钟", "m", "分"):
            if s.endswith(suffix):
                s = s[: -len(suffix)]
                break
        multiplier = 60
    elif s.endswith(("h", "hour", "小时", "时")):
        for suffix in ("hour", "小时", "h", "时"):
            if s.endswith(suffix):
                s = s[: -len(suffix)]
                break
        multiplier = 3600
    s = s.strip()
    try:
        n = float(s)
    except ValueError:
        return None
    secs = int(n * multiplier)
    if secs == 0:
        return 0
    # 安全护栏：1 分钟 ~ 24 小时
    if secs < 60 or secs > 86400:
        return None
    return secs


def format_summary_alert(
    summary: Dict[str, Any],
    cfg: Config,
    state: "RuntimeState",
    *,
    lang: Optional[str] = None,
) -> str:
    """渲染摘要消息。lang 不传 = 主频道 / 全局语言；私聊里手动查摘要时传订阅者自己的。"""
    lang = lang or state.lang
    label = _format_duration_label(int(summary["window_seconds"]), lang)
    lines: List[str] = [
        tr(lang, "summary_title"),
        "",
        tr(lang, "summary_period_fmt").format(label=label),
        f"{tr(lang, 'summary_total_count')}：<b>{summary['count']}</b>",
        f"{tr(lang, 'summary_total_value')}：<b>${fmt_decimal(summary['total_value'], 0)}</b>",
        f"{tr(lang, 'summary_max_trade')}：<b>${fmt_decimal(summary['max_value'], 0)}</b>"
        f" · {normalize_text(summary['max_title'])}",
        "",
        f"{tr(lang, 'summary_top_markets')}：",
    ]
    unit = tr(lang, "shares_unit")
    for i, mkt in enumerate(summary.get("top_markets") or [], start=1):
        title_safe = normalize_text(mkt["title"])
        link = _render_template(
            cfg.market_url_template,
            id=mkt.get("mid", ""), slug=mkt.get("slug", ""), title=mkt["title"],
        )
        if link:
            title_html = f'<a href="{html.escape(link, quote=True)}">{title_safe}</a>'
        else:
            title_html = title_safe
        lines.append(
            f"{i}. {title_html} — <b>${fmt_decimal(mkt['value'], 0)}</b>"
            f" / {mkt['count']} {unit}"
        )

    return "\n".join(lines)


async def summary_runner(
    cfg: Config,
    state: "RuntimeState",
    tg: "Telegram",
    stop: asyncio.Event,
) -> None:
    """每 state.summary_interval_sec 秒发一次摘要到主告警频道。"""
    LOG.info(
        "[summary] 启动（间隔 %ds = %s）",
        state.summary_interval_sec,
        _format_duration_label(state.summary_interval_sec),
    )
    iteration = 0
    # 每 10 秒醒一次对比"距上次推送是否已满 interval"，而不是一觉睡满整个
    # interval —— 这样用户把 24h 改成 30m 后 10 秒内就生效，不用等旧周期走完。
    last_fire = time.monotonic()
    while not stop.is_set():
        try:
            await asyncio.wait_for(stop.wait(), timeout=10)
            return  # stop set
        except asyncio.TimeoutError:
            pass

        interval = state.summary_interval_sec
        if interval <= 0:
            # 关闭状态：基线跟着走，重新打开后从"打开时刻"起算
            last_fire = time.monotonic()
            continue
        if time.monotonic() - last_fire < interval:
            continue
        last_fire = time.monotonic()
        iteration += 1

        try:
            window = state.summary_interval_sec  # 用最新值（可能刚被 /set_summary 改过）
            if window <= 0:
                continue
            # auto summary 只算"汇总基线"之后的成交 — 用户刚切了档位/恢复推送时，
            # 不会被历史回放刷屏。口径 = 主频道自己的阈值 + 屏蔽表，也就是这段时间
            # 主频道实际推过的那些大单，不掺订阅者更低门槛下的小单。
            summary = state.summarize_for(
                state.main_chat_id, window, respect_baseline=True,
            )
            if not summary:
                LOG.info(
                    "[summary] iter=%d 过去 %ds 无大单，跳过",
                    iteration, window,
                )
                # 同时也清掉太老的滚动窗口记录
                state.prune_recent()
                continue
            if state.paused:
                LOG.info("[summary] iter=%d 主频道已暂停，跳过推送", iteration)
                continue
            text = format_summary_alert(summary, cfg, state)
            await tg.send(text, silent=True)
            LOG.info(
                "[summary] iter=%d 已推送（%d 笔，总额 $%s，最大 $%s）",
                iteration, summary["count"],
                fmt_decimal(summary["total_value"], 0),
                fmt_decimal(summary["max_value"], 0),
            )
        except Exception:
            LOG.exception("[summary] iter=%d 失败", iteration)


# 退出时给监控任务跑完当前这一轮、以及把出站队列发完的时间上限（秒）。
SHUTDOWN_MONITOR_GRACE_SEC = 5.0
SHUTDOWN_FLUSH_SEC = 5.0
# 最后那条“已停止”通知最多等多久（秒）。
SHUTDOWN_NOTICE_SEC = 3.0
# _supervise：重启退避的上限；任务稳定跑满这么久之后再出事，退避从头算。
SUPERVISE_MAX_BACKOFF_SEC = 300.0
SUPERVISE_STABLE_SEC = 600.0


async def _supervise(
    name: str,
    factory: Callable[[], Awaitable[None]],
    stop: asyncio.Event,
) -> None:
    """守护一个常驻任务：被没兜住的异常带走时，记日志、退避后原地重启。

    监控 / 命令 / 摘要三个任务的循环里各自都兜了异常，正常永远走不到这里，这是最后
    一道保险。以前任何一个任务意外退出，进程照常活着却少了一条腿 —— 比如监控任务
    没了但命令照样能回，看着一切正常，实际一单都不会再推，只能等人发现后手动重启。
    任务自己正常 return 不重启：要么是收到了停止信号，要么是它主动放弃（命令机器人
    遇到 token 无效 401）。重启只写日志，不往 Telegram 发任何提醒。
    """
    delay = 1.0
    while True:
        started = time.monotonic()
        try:
            await factory()
            return
        except Exception:
            if stop.is_set():
                LOG.exception("常驻任务 %s 在退出过程中抛了异常（忽略）", name)
                return
            if time.monotonic() - started >= SUPERVISE_STABLE_SEC:
                delay = 1.0
            LOG.exception("常驻任务 %s 意外退出，%.0fs 后原地重启", name, delay)
        await _sleep_or_stop(stop, delay)
        if stop.is_set():
            return
        delay = min(delay * 2, SUPERVISE_MAX_BACKOFF_SEC)


# 每隔多久看一眼告警通不通；恢复后要连着正常这么久才算真好了（一通一断的时候不来回发消息）。
HEALTH_CHECK_SEC = 20.0
HEALTH_RECOVER_SEC = 120.0
# 外部心跳多久报一次平安（秒）。
HEARTBEAT_EVERY_SEC = 60.0


class HealthWatch:
    """告警停了要有人知道：连续异常满 cfg.health_alert_sec 就私聊管理员一条，恢复后再来一条。

    - "连续异常"是指中间没有哪一段连着正常 HEALTH_RECOVER_SEC：一通一断算同一次，只通知一遍。
    - 只发管理员的私聊，绝不往群 / 频道里发；这个人暂停了推送的，等他恢复推送再说。
    - Telegram 自己断了的话当时发不出去，恢复时在同一条里说清楚停了多久、丢了几条。那种情况，还有
      进程整个没了、机器停了，只能靠外面的监控发现：盯看板的 /readyz（停了就是 503），或者填
      HEARTBEAT_URL（正常时每分钟访问一次，断了由对方报警）。
    """

    def __init__(
        self, cfg: Config, state: RuntimeState, tg: "Telegram", health: Health,
        feed: "Optional[ChainFeed]" = None, client: Optional[httpx.AsyncClient] = None,
    ) -> None:
        self.cfg, self.state, self.tg, self.health = cfg, state, tg, health
        self.feed = feed
        self.client = client           # 只给外部心跳用；没填 HEARTBEAT_URL 就是 None
        self.limit = cfg.health_alert_sec or HEALTH_LIMIT_SEC
        self.bad_since: Optional[float] = None    # 这一次异常从什么时候起；None = 正常
        self.good_since: Optional[float] = None   # 异常之后又正常了，从什么时候起
        self.alarmed = False           # 已经够久了，算出事了
        self.told = False              # 这一次的故障通知发出去了
        self.tries = 0
        self.causes: Dict[str, Tuple[str, str]] = {}   # 这一次碰到过的问题 → (中文, 英文)
        self.recovery: Dict[str, str] = {}             # 恢复通知的正文，按语言；没送到要重试时内容不变
        self.pinged_at = float("-inf")
        self.ping_fails = 0

    def ready(self) -> bool:
        """/readyz 用：False = 告警已经停了够久。"""
        return not self.alarmed

    async def run(self, stop: asyncio.Event) -> None:
        while not stop.is_set():
            await self.check()
            await self._ping()
            await _sleep_or_stop(stop, HEALTH_CHECK_SEC)

    async def check(self) -> None:
        now = time.monotonic()
        issues = self.health.issues(now, self.limit)
        if issues:
            if self.good_since is not None:
                self.good_since, self.tries = None, 0
            if self.bad_since is None:
                self.bad_since = min(since for _, since in issues)
            for code, _ in issues:
                self.causes[code] = tuple(health_issue_text(code, self.health, lang) for lang in ("zh", "en"))
            if not self.alarmed and now - self.bad_since >= self.limit:
                self.alarmed = True
                LOG.error("[health] 告警不正常已经 %s：%s", span_text(now - self.bad_since), self._causes("zh"))
            # Telegram 自己不通的时候发也白发，等它恢复再说
            if self.alarmed and not self.told and all(code != "telegram" for code, _ in issues):
                self.told = await self._tell(lambda lang: self._fault_text(issues, lang))
            return
        if self.bad_since is None:
            return
        if self.good_since is None:
            self.good_since, self.tries = now, 0
        if now - self.good_since < HEALTH_RECOVER_SEC:
            return
        if self.alarmed:
            if self.tries == 0:
                LOG.warning(
                    "[health] 告警恢复正常，之前有 %s不正常：%s", span_text(self.good_since - self.bad_since), self._causes("zh"),
                )
                self.recovery = {lang: self._recovery_text(lang) for lang in ("zh", "en")}
            # 发不出去就隔一阵再试，试满一阵还不行就算了（日志里有）
            if not await self._tell(self.recovery.__getitem__) and self.tries < 64:
                return
        self.bad_since = self.good_since = None
        self.alarmed = self.told = False
        self.tries = 0
        self.causes = {}

    async def _tell(self, text_for: Callable[[str], str]) -> bool:
        """私聊每个管理员。有一个收到就算通知到了；没人能收就按 1、2、4、8… 次检查的间隔重试。"""
        if self.cfg.health_alert_sec <= 0:
            return True
        self.tries += 1
        if self.tries & (self.tries - 1):
            return False
        told = False
        for uid in sorted(admin_ids_of(self.cfg)):
            if self.state.is_paused_for(uid):
                continue
            lang = self.state.get_lang_for(uid)
            told = await self.tg.send(text_for(lang), chat_id=uid, max_wait=30.0) is not None or told
        return told

    def _causes(self, lang: str) -> str:
        return ("；" if lang == "zh" else "; ").join(pair[0 if lang == "zh" else 1] for pair in self.causes.values())

    def _clock(self, mono: float) -> str:
        age = time.monotonic() - mono
        at = datetime.fromtimestamp(time.time() - age, get_display_tz(self.cfg.display_tz)[0])
        return at.strftime("%H:%M" if age < 72000 else "%m-%d %H:%M")

    def _fault_text(self, issues: List[Tuple[str, float]], lang: str) -> str:
        zh = lang == "zh"
        now = time.monotonic()
        lines = ["🚨 <b>大单告警出问题了</b>" if zh else "🚨 <b>Whale alerts have a problem</b>"]
        for code, since in issues:
            text = html.escape(health_issue_text(code, self.health, lang))
            lines.append(
                f"{text}。从 {self._clock(since)} 起，已经 {span_text(now - since)}" if zh
                else f"{text}, since {self._clock(since)} ({span_text(now - since, lang)})"
            )
        if any(code == "pull" for code, _ in issues) and self.feed is not None and self.feed.healthy:
            lines.append(
                "链上直连还在工作：最近见过的市场照常告警，没见过的会漏" if zh
                else "The on-chain feed still works: known markets keep alerting, new ones are missed"
            )
        lines.append("恢复后会再发一条" if zh else "You'll get one more message when it recovers")
        return "\n".join(lines)

    def _recovery_text(self, lang: str) -> str:
        zh = lang == "zh"
        since, until = self.bad_since or 0.0, self.good_since or 0.0
        span = span_text(until - since, lang)
        lines = [
            "✅ <b>大单告警恢复正常了</b>" if zh else "✅ <b>Whale alerts are back to normal</b>",
            f"{self._clock(since)}–{self._clock(until)}，共 {span}：{html.escape(self._causes(lang))}" if zh
            else f"{self._clock(since)}–{self._clock(until)} ({span}): {html.escape(self._causes(lang))}",
        ]
        # 起点取的是最后一次正常应答的时刻，前后脚失败的告警也算这一次的
        lost = sum(1 for ts in list(self.health.lost_at) if ts >= since - 30)
        if lost:
            lines.append(f"这期间有 {lost} 条告警没发出去" if zh else f"{lost} alerts were not delivered")
        if "pull" in self.causes and self.cfg.max_alert_age_sec > 0:
            age = span_text(self.cfg.max_alert_age_sec, lang)
            lines.append(
                f"这段时间的成交，只补推了恢复前 {age}内的大单" if zh
                else f"Of the trades made meanwhile, only those from the last {age} were alerted"
            )
        return "\n".join(lines)

    async def _ping(self) -> None:
        """告警正常时向 HEARTBEAT_URL 报平安；有环节不通就不报，对方过了宽限时间会报警。"""
        now = time.monotonic()
        if self.client is None or not self.health.pulled or now - self.pinged_at < HEARTBEAT_EVERY_SEC:
            return
        if self.health.issues(now, self.limit):
            return
        self.pinged_at = now
        try:
            resp = await asyncio.wait_for(self.client.get(self.cfg.heartbeat_url), timeout=15.0)
            problem = "" if resp.status_code < 400 else f"HTTP {resp.status_code}"
        except Exception as exc:
            problem = type(exc).__name__   # 只留异常类型：消息里可能带着完整地址
        if not problem:
            self.ping_fails = 0
            return
        self.ping_fails += 1
        if self.ping_fails & (self.ping_fails - 1) == 0:
            LOG.warning("[health] 外部心跳没报上去（连续第 %d 次）：%s", self.ping_fails, problem)


USERNAME_SAVE_EVERY_SEC = 300.0


async def username_saver(cfg: Config, predict: "Predict", stop: asyncio.Event) -> None:
    """每 5 分钟把钱包显示名缓存存一次盘（有变化才存，在线程里写，不卡事件循环）。退出时 main() 再存一次。"""
    if not cfg.username_state_path:
        await stop.wait()
        return
    saved = predict.username_version
    while not stop.is_set():
        with contextlib.suppress(asyncio.TimeoutError):
            await asyncio.wait_for(stop.wait(), timeout=USERNAME_SAVE_EVERY_SEC)
        if stop.is_set():
            return
        if predict.username_version != saved:
            saved = predict.username_version
            await asyncio.to_thread(save_usernames_file, cfg.username_state_path, predict.username_snapshot())


def _make_board(
    cfg: Config, predict: "Predict", client: Optional[httpx.AsyncClient],
    ready: Optional[Callable[[], bool]] = None,
) -> "Tuple[Optional[leaderboard.Board], Optional[leaderboard.BoardServer]]":
    """建网页盈亏看板。出任何问题只关看板、记日志，不影响告警。"""
    if client is None or leaderboard is None:
        return None, None
    try:
        board_cfg = leaderboard.BoardConfig.from_env(
            api_base=cfg.predict_api_base,
            api_key=cfg.predict_api_key,
            tz_name=cfg.display_tz,
            state_path_hint=cfg.seen_state_path,
            user_url_template=cfg.user_url_template,
            market_url_template=cfg.market_url_template,
        )
        board = leaderboard.Board(
            board_cfg,
            client,
            # 榜单上的名字和告警卡片共用一份缓存；网页上缺名字的钱包由看板在后台一个个补，
            # 但在途的查询（连告警的一起算）到 4 个就先不起新的，留给告警的名额不被挤掉
            name_of=predict.cached_username,
            lookup_names=lambda addrs: predict.start_username_lookups(addrs, max_inflight=4),
            name_busy=lambda: predict.username_lookups_busy(4),
        )
        admins = cfg.allowed_user_ids
        server = leaderboard.BoardServer(
            board, port=cfg.board_port, secret=board_secret_of(cfg),
            # Telegram 登录的会话每个请求都重新判断：只认 ALLOWED_USER_IDS 里的人（空名单 = 这条路不通）
            is_admin=lambda uid: bool(admins) and uid in admins,
            password=cfg.board_password, telegram_login=bool(admins), ready=ready,
        )
    except Exception:
        LOG.exception("[board] 看板启动失败，这次不开看板（告警照常）")
        return None, None
    ways = []
    if server.password_on:
        ways.append("密码（BOARD_PASSWORD）")
    if cfg.allowed_user_ids:
        ways.append(f"{len(cfg.allowed_user_ids)} 个管理员私聊 /board 拿登录链接")
    LOG.info(
        "[board] 看板已开：端口 %d%s；登录：%s", cfg.board_port,
        "，公网地址 " + cfg.board_public_url if cfg.board_public_url else "，还没有公网地址（Railway 里 Generate Domain）",
        "、".join(ways) or "没有可用的登录方式",
    )
    if not ways:
        LOG.warning("[board] 网页看板只对管理员开放，现在谁都登录不了：设 BOARD_PASSWORD（至少 8 位）直接用密码登录，"
                    "或者设 ALLOWED_USER_IDS 让管理员私聊 bot 发 /board 拿登录链接")
    return board, server


def _log_admins(cfg: Config) -> None:
    """启动时说清楚谁是管理员；名单写错、或者一个管理员都没有，大声报错（bot 照常跑，告警不受影响）。"""
    if cfg.bad_user_ids:
        LOG.error(
            "⚠️ ALLOWED_USER_IDS 里有 %d 项认不出来，已忽略：%s。要填 Telegram 的数字 user_id"
            "（私聊 bot 发 /whoami 可查），多个用逗号隔开，不能填 @用户名 或群的 ID。",
            len(cfg.bad_user_ids),
            "、".join(repr(x if len(x) <= 16 else x[:12] + "…") for x in cfg.bad_user_ids[:5]),
        )
    admins = admin_ids_of(cfg)
    if not admins:
        LOG.error(
            "⚠️ 还没有管理员：主频道的阈值 / 暂停 / 屏蔽、摘要间隔、地址别名现在谁都改不了。"
            "在 Railway Variables 里设 ALLOWED_USER_IDS（管理员的 Telegram 数字 ID，多个用逗号隔开），重新部署后生效。"
        )
    elif not cfg.allowed_user_ids:
        LOG.warning("ALLOWED_USER_IDS 里没有能用的 ID：告警发到私聊（TG_CHAT_ID），就只有这个人是管理员")
    else:
        LOG.info("管理员 %d 个（ALLOWED_USER_IDS）", len(admins))


async def main() -> None:
    # 先读 .env、配好日志，再加载 Config / RuntimeState：LOG_LEVEL 可能就写在 .env 里；
    # 而加载阶段打的 INFO 日志（从磁盘恢复了哪些订阅者、各自阈值多少）在 basicConfig
    # 之前发出去是直接被丢掉的。
    load_dotenv()
    logging.basicConfig(
        level=os.getenv("LOG_LEVEL", "INFO").upper(),
        format="%(asctime)s %(levelname)s %(name)s: %(message)s",
    )
    # httpx 在 INFO 级会把每个请求的完整 URL 打进日志。Telegram 的 URL 里带 bot token
    # （https://api.telegram.org/bot<token>/sendMessage），等于把 token 明文写进
    # Railway 日志；0.1s 一轮的轮询还会每秒多刷 10 行。无论 LOG_LEVEL 设多低都压到 WARNING。
    for noisy in ("httpx", "httpcore"):
        logging.getLogger(noisy).setLevel(logging.WARNING)

    cfg = Config.from_env()
    state = RuntimeState.from_config(cfg)
    _log_admins(cfg)

    LOG.info(
        "启动配置: threshold=%s poll=%ss subscribers=%d",
        cfg.threshold_usdt, cfg.poll_interval_sec, len(state.subscribers),
    )
    if not cfg.bsc_rpc_url:
        LOG.info("链上直连没有开启（BSC_RPC_URL 没填），告警只走 Predict 接口")
    LOG.info(
        "[health] 告警停了%s；外部心跳%s",
        f"超过 {span_text(cfg.health_alert_sec)} 会私聊管理员" if cfg.health_alert_sec > 0 else "不通知（HEALTH_ALERT_MINUTES=0）",
        "已开" if cfg.heartbeat_url else "没开（HEARTBEAT_URL 没填）",
    )

    # 持久化路径自检：试着原子写一个 probe 文件。Railway 没挂 volume 时会失败，
    # 提早报警避免静默丢订阅者/seen/阈值。
    persist_ok = check_persistence_writable(cfg)
    if not persist_ok:
        LOG.error(
            "⚠️⚠️ 持久化路径不可写（%s）。Railway → Settings → Volumes "
            "挂个 1GB 到 /data 才能跨重启留住订阅者/seen/阈值。",
            cfg.runtime_state_path,
        )
    elif leaderboard is not None and leaderboard.storage_is_ephemeral(cfg.runtime_state_path):
        # 能写，但写在容器自己的文件系统里：Railway 每次重新部署都清空
        LOG.error(
            "⚠️⚠️ %s 不在 Volume 上：Railway 每次重新部署都会清空订阅者、阈值和 seen。"
            "在 Railway 里给这个服务挂一个 Volume，挂载路径填 %s。",
            cfg.runtime_state_path, leaderboard.volume_hint(os.path.dirname(cfg.runtime_state_path) or "."),
        )

    stop = asyncio.Event()

    def _stop(*_: Any) -> None:
        stop.set()

    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            asyncio.get_running_loop().add_signal_handler(sig, _stop)
        except NotImplementedError:
            pass

    timeout = httpx.Timeout(cfg.request_timeout_sec)
    # User-Agent 让 Predict 一眼能看出是这个 bot，方便他们排查
    headers = {"User-Agent": "predict-whale-bot/1.0"}

    # http2 需要 h2 包；没装就降级到 http2=False（确保 import 不会失败）
    try:
        import h2  # noqa: F401  # 仅探测是否可用
        use_http2 = True
    except ImportError:
        use_http2 = False
        LOG.info("h2 包未安装，到 Telegram 的连接不启用 HTTP/2（pip install h2）")

    # 两个客户端，各用各的连接池，两边都是长连接复用、握手只在建连时发生一次：
    #
    # - Telegram 走 HTTP/2：一条连接多路复用，getUpdates 长轮询一直挂在上面，连接始终
    #   是热的，告警的 sendMessage 随到随发。
    # - Predict 走 HTTP/1.1：每个在途请求独占一条连接。成交轮询是按固定节拍重叠着发的，
    #   请求之间必须互不牵连，而 HTTP/2 把所有请求压在同一条 TCP 连接上 —— 一个丢包、
    #   一个卡住的请求都会拖住别的应答（实测 httpx 的 HTTP/2 实现里，已经到了的应答
    #   要等排在它前面的请求也收到数据才交得出去），连接静默断掉时在途请求全部陪着超时。
    #   各用各的连接就没有这些问题：慢的、卡的、断的都只影响它自己那一个请求。
    client = httpx.AsyncClient(
        timeout=timeout,
        http2=use_http2,
        limits=httpx.Limits(max_keepalive_connections=20, max_connections=30, keepalive_expiry=60),
        headers=headers,
    )
    predict_client = httpx.AsyncClient(
        timeout=timeout,
        http2=False,
        # 常用的就一两条（轮询），其余是往返变慢时重叠出来的、和一批新钱包并发查显示名用的
        limits=httpx.Limits(max_keepalive_connections=16, max_connections=32, keepalive_expiry=120),
        headers=headers,
    )
    # - 链上直连（设了 BSC_RPC_URL 才有）：一次只有一个请求在途，同样走 HTTP/1.1，单独一个
    #   连接池，节点那头卡住不会占掉 Predict / Telegram 的连接。
    chain_client: Optional[httpx.AsyncClient] = None
    if cfg.bsc_rpc_url:
        chain_client = httpx.AsyncClient(
            timeout=httpx.Timeout(5.0),
            http2=False,
            limits=httpx.Limits(max_keepalive_connections=2, max_connections=4, keepalive_expiry=120),
            headers=headers,
        )
    # - 网页盈亏看板（默认开）：补历史成交、查官方盈亏和市场结算都走这个池子，量不小，
    #   跟告警轮询分开，不抢它的连接。
    board_client: Optional[httpx.AsyncClient] = None
    if cfg.board_enabled and leaderboard is not None:
        board_client = httpx.AsyncClient(
            timeout=httpx.Timeout(20.0),
            http2=False,
            limits=httpx.Limits(max_keepalive_connections=20, max_connections=28, keepalive_expiry=60),
            headers=headers,
        )
    elif cfg.board_enabled:
        LOG.error("[board] 看板模块加载失败，这次不开看板（告警照常）：%s", _LEADERBOARD_IMPORT_ERROR)
    # - 外部心跳（填了 HEARTBEAT_URL 才有）：一分钟一个请求，不和别的连接混在一起
    ping_client: Optional[httpx.AsyncClient] = None
    if cfg.heartbeat_url:
        ping_client = httpx.AsyncClient(timeout=httpx.Timeout(10.0), headers=headers, follow_redirects=True)
    async with client, predict_client, (chain_client or contextlib.nullcontext()), \
            (board_client or contextlib.nullcontext()), (ping_client or contextlib.nullcontext()):
        perf = SpeedStats()  # 各环节耗时的滚动统计，/speed 读它
        tg = Telegram(cfg, client, perf)
        predict = Predict(cfg, predict_client, perf)
        # 上次存盘的钱包显示名读回来：重启后告警卡片和看板马上有名字
        restored = predict.load_usernames(await asyncio.to_thread(load_usernames_file, cfg.username_state_path))
        if restored:
            LOG.info("[username] 从存盘读回 %d 个钱包的显示名", restored)
        feed = ChainFeed(cfg.bsc_rpc_url, chain_client, perf) if chain_client is not None else None
        watch = HealthWatch(cfg, state, tg, perf.health, feed, ping_client)
        # 看板要在监控开始之前建好：它先读上次的存盘、定好要回补哪一段，再接实时成交
        board, board_server = _make_board(cfg, predict, board_client, watch.ready)
        bot = TelegramBot(cfg, state, tg, client, predict, feed, board)

        def _on_chat_unreachable(chat_id: str, reason: str) -> None:
            # Telegram 明确拒收的订阅者（拉黑 / 注销 / 被踢）：打上标记，之后的 fanout
            # 跳过它，不再每单白发一次请求、白打两行错误日志。对方回来发命令会自动恢复。
            if state.mark_unreachable(chat_id):
                LOG.warning(
                    "[subscribers] chat_id=%s 发不进去（%s），暂停给它推送；"
                    "对方再次使用 bot 时自动恢复",
                    chat_id, reason[:120],
                )
                state.persist()

        tg.on_chat_unreachable = _on_chat_unreachable

        def _spawn(name: str, factory: Callable[[], Awaitable[None]]) -> "asyncio.Task[None]":
            return asyncio.create_task(_supervise(name, factory, stop), name=name)

        # 成交大单监控（始终运行，盘口监控已移除）。
        monitor_task = _spawn(
            "monitor_matches", lambda: monitor_matches(cfg, state, predict, tg, stop, feed, board),
        )
        # 网页盈亏看板：后台记账（回补 / 结算 / 官方盈亏 / 存盘）和网页服务
        board_tasks: "List[asyncio.Task[None]]" = []
        if board is not None and board_server is not None:
            board_tasks.append(_spawn("board", lambda: board.run(stop)))
            board_tasks.append(_spawn("board_web", lambda: board_server.run(stop)))
        # 菜单/命令处理任务，与监控任务并行。
        bot_task = _spawn("telegram_bot", lambda: bot.run(stop))
        # 每 N 秒推一次摘要。state.summary_interval_sec=0 时任务空转直到被打开。
        summary_task = _spawn(
            "summary_runner", lambda: summary_runner(cfg, state, tg, stop),
        )
        # 钱包显示名缓存定期存盘
        names_task = _spawn("username_saver", lambda: username_saver(cfg, predict, stop))
        # 告警停久了通知管理员；填了 HEARTBEAT_URL 的话顺带向外部监控报平安
        watch_task = _spawn("health_watch", lambda: watch.run(stop))

        # 启动通知：每个进程只发一次。（不放在 monitor_matches 里 —— 那个任务万一被
        # _supervise 原地重启，不该再往主频道报一遍"已启动"。）
        # 监控任务先起、通知走出站队列（发了就走）：以前是先同步等这条发完再启动监控，
        # Telegram 慢的时候最多拖 100 秒，这期间的成交会因为过期被丢掉。
        tg.enqueue(
            f"{t(state, 'match_started')}\n"
            f"{t(state, 'threshold')}: <b>${fmt_decimal(state.threshold_usdt, 2)} USDT</b>\n"
            f"Mode: <code>matches</code> ｜ Poll: <code>{cfg.poll_interval_sec}s</code>"
            f"{' ｜ Chain: <code>on</code>' if feed is not None else ''}\n"
            f"{t(state, 'open_menu_hint')}",
            silent=True,
            reply_markup=_persistent_keyboard(),
        )

        await stop.wait()

        # 收尾按"丢了有多疼"排序：平台从发停止信号到强杀之间留的时间可能很短，
        # 越重要的越先做。
        # 1) 命令长轮询和摘要任务直接取消，随即把 runtime state 落盘。SIGTERM 抵达时
        #    pending 的 Telegram callback 可能刚把订阅者阈值改完但还没走到 persist()，
        #    这一步保证用户最后一次操作不会因为容器被强杀而丢失。
        bot_task.cancel()
        summary_task.cancel()
        names_task.cancel()
        watch_task.cancel()
        await asyncio.gather(bot_task, summary_task, names_task, watch_task, return_exceptions=True)
        try:
            # 强制同步落盘（不走 persist 的合并写）：telegram_offset 和最后几次改动马上在盘上
            state.flush_now()
            LOG.info("[persist] final flush on shutdown ok")
        except Exception as exc:
            LOG.warning("[persist] final flush on shutdown 失败: %s", exc)

        # 2) 监控任务留一点时间跑完当前这一轮（已经拉回来的成交照常入队、seen 落盘），
        #    超时再强行取消。
        await asyncio.wait({monitor_task}, timeout=SHUTDOWN_MONITOR_GRACE_SEC)
        monitor_task.cancel()
        await asyncio.gather(monitor_task, return_exceptions=True)
        predict.cancel_username_lookups()

        # 3) 已经入队的告警尽量发完；同时看板存一次盘（实时成交这时已经停了，存下来的
        #    "记到哪儿了"是准的，下次启动从这里接着补）。最后才是停止通知。
        #    看板收尾和告警发送互不依赖，并行做，整个收尾才放得进平台的 draining 窗口
        #    （railway.toml 的 drainingSeconds）。
        async def _stop_board() -> None:
            if board_tasks:
                await asyncio.wait(board_tasks, timeout=5.0)
                for task in board_tasks:
                    task.cancel()
                await asyncio.gather(*board_tasks, return_exceptions=True)
            if board is not None:
                await board.close()

        closing = await asyncio.gather(
            tg.flush(SHUTDOWN_FLUSH_SEC),
            _stop_board(),
            asyncio.to_thread(save_usernames_file, cfg.username_state_path, predict.username_snapshot())
            if cfg.username_state_path else asyncio.sleep(0),
            return_exceptions=True,
        )
        # return_exceptions 是为了一步出错不拖累另外两步；错本身要留在日志里（比如看板存盘失败）
        for step, outcome in zip(("发完排队的告警", "看板存盘", "保存钱包显示名"), closing):
            if isinstance(outcome, Exception):
                LOG.warning("退出收尾「%s」出错: %r", step, outcome, exc_info=outcome)
        # 收尾期间如果又有改动（比如发告警时发现某订阅者拉黑了 bot），补一次落盘
        if state.has_unsaved_changes():
            state.flush_now()
        # 停止通知可有可无：最多等 SHUTDOWN_NOTICE_SEC，别让它吃掉被强杀前的最后几秒
        try:
            await asyncio.wait_for(
                tg.send(t(state, "stopped"), silent=True, max_wait=SHUTDOWN_NOTICE_SEC),
                timeout=SHUTDOWN_NOTICE_SEC,
            )
        except Exception as exc:
            LOG.warning("停止通知没发出去（不影响退出）: %r", exc)



if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
    except Exception as exc:
        # 完整堆栈打出来：只有一句异常信息时，Railway 日志里看不出是哪一步、哪个变量出的错
        print(f"启动失败: {exc}", file=sys.stderr)
        traceback.print_exc()
        sys.exit(1)
