#!/usr/bin/env python3
"""
Predict.fun 大额成交 Telegram 监控机器人。

Railway 部署：
  startCommand = "python -u predict_whale_bot.py"

轮询 /v1/orders/matches，成交额超过阈值就推到主告警频道 + 各私聊订阅者。
"""

from __future__ import annotations

import asyncio
import bisect
import dataclasses
import functools
import hashlib
import html
import json
import logging
import os
import random
import re
import signal
import sys
import time
from collections import OrderedDict, deque
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from decimal import Decimal, InvalidOperation, ROUND_DOWN
from itertools import chain
from typing import Any, Awaitable, Callable, Deque, Dict, Iterable, List, Optional, Tuple
from urllib.parse import quote
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

import httpx
from dotenv import load_dotenv


LOG = logging.getLogger("predict_whale_bot")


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


def parse_user_id_list(raw: str) -> "frozenset[int]":
    """解析逗号分隔的 Telegram user_id 列表。空字符串/无效项被忽略。"""
    out: "set[int]" = set()
    for token in (raw or "").split(","):
        token = token.strip()
        if not token:
            continue
        try:
            out.add(int(token))
        except ValueError:
            LOG.warning("ALLOWED_USER_IDS 里有非整数项已忽略: %r", token)
    return frozenset(out)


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
    matches_page_size: int
    matches_max_pages: int
    alert_on_startup: bool
    max_seen_ids: int
    seen_state_path: str
    runtime_state_path: str

    request_timeout_sec: float
    api_max_retries: int
    predict_rate_limit_per_min: int

    market_url_template: str
    tx_url_template: str

    # 仅这些 user.id 才能改阈值。空集合 = 沿用旧行为（只看 chat_id）。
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

        return cls(
            predict_api_base=os.getenv("PREDICT_API_BASE", "https://api.predict.fun").rstrip("/"),
            predict_api_key=os.getenv("PREDICT_API_KEY", "").strip(),

            tg_bot_token=token,
            tg_chat_id=chat_id,

            threshold_usdt=env_decimal("THRESHOLD_USDT", "1000"),
            usdt_wei_decimals=int(os.getenv("USDT_WEI_DECIMALS", "18")),
            # Predict 的 amountFilled / fee.amount / taker.amount 等"份额量"字段
            # 实测是 18 位小数（份额 × 1e18），跟 USDT 一样。
            shares_wei_decimals=int(os.getenv("SHARES_WEI_DECIMALS", "18")),

            # 0.2s 轮询。Predict 控制台"通用"桶实测限速 5000 req/min（约 83 RPS），
            # 0.2s × matches = 5 RPS = 300/min，只占预算 6%，429 风险可忽略。
            # 翻页保险（fetch_new_matches 遇 seen 就停，正常 1 页/轮）+ 偶发
            # /summary 都在余量之内。429 时 get() 自动退避 + 重试。
            # 再压到 0.1s 收益已经很小（延迟主要来自链上撮合 → API 入库），不建议。
            poll_interval_sec=float(os.getenv("POLL_INTERVAL_SEC", "0.2")),
            # 每轮拉 30 条：正常一轮只有个位数新成交，100 条意味着 90%+ 的响应体
            # 都是在重复传已 seen 的旧数据。30 × MATCHES_MAX_PAGES(5) = 150 条/轮
            # 仍能覆盖突发；真追不上时 hit_max 会有 warning。
            matches_page_size=int(os.getenv("MATCHES_PAGE_SIZE", "30")),
            matches_max_pages=int(os.getenv("MATCHES_MAX_PAGES", "5")),
            # 只影响"首次部署 / seen 文件丢失"这一种启动：默认 false = 只 seed 不补推
            # 历史，bot 一打开只推"打开之后"的真实新单，不会一上来就刷一屏旧单。
            # 有 seen 文件的重启续跑不看这个开关，停机期间的新单照常补推。
            alert_on_startup=env_bool("ALERT_ON_STARTUP", False),
            max_seen_ids=int(os.getenv("MAX_SEEN_IDS", "10000")),
            # 默认指向 /data，配合 Railway Volume 才能真正跨重启持久化。
            # /data 没挂载时仍能跑，只是状态文件读写会失败（只 log 警告，不 crash）。
            seen_state_path=os.getenv("SEEN_STATE_PATH", "/data/predict_seen.json").strip(),
            # 用户用 /menu 调过的阈值、Telegram update offset 等运行期状态。
            runtime_state_path=os.getenv("RUNTIME_STATE_PATH", "/data/runtime_state.json").strip(),

            request_timeout_sec=float(os.getenv("REQUEST_TIMEOUT_SEC", "12")),
            api_max_retries=int(os.getenv("API_MAX_RETRIES", "5")),
            # 只用于日志里"占用 X%"的分母，不做客户端限流。控制台"通用"桶
            # 目前是 5000/min；等级升级或申请提额后在这里同步。
            predict_rate_limit_per_min=int(os.getenv("PREDICT_RATE_LIMIT_PER_MIN", "5000")),

            # 默认指向 predict.fun 前端 + BNB Chain 浏览器；末尾带推荐 ref 参数。
            # 自定义请保留 {slug} / {address} 占位符；ref 参数可改也可去掉。
            market_url_template=os.getenv(
                "MARKET_URL_TEMPLATE", "https://predict.fun/zh-cn/market/{slug}?ref=B00EA"
            ).strip(),
            tx_url_template=os.getenv(
                "TX_URL_TEMPLATE", "https://bscscan.com/tx/{hash}"
            ).strip(),

            allowed_user_ids=parse_user_id_list(os.getenv("ALLOWED_USER_IDS", "")),

            default_lang=(os.getenv("LANG_BOT") or os.getenv("LANG", "zh")).strip().lower() or "zh",
            # 用户链接：默认指向 predict.fun 自家的 portfolio 页（带 ref）。
            # 想换 BscScan 钱包页就覆盖成 https://bscscan.com/address/{address}
            user_url_template=os.getenv(
                "USER_URL_TEMPLATE",
                "https://predict.fun/zh-cn/portfolio/{address}?ref=B00EA",
            ).strip(),

            summary_interval_sec=int(os.getenv("SUMMARY_INTERVAL_SEC", "3600")),

            # 默认走上海时区（用户在国内）。海外用户可设 DISPLAY_TZ=America/New_York
            # 等任意 IANA 名；解析失败 get_display_tz 会 fallback 到 UTC + 写 warning。
            display_tz=(os.getenv("DISPLAY_TZ") or "Asia/Shanghai").strip() or "Asia/Shanghai",

            # 默认 120s = 2 分钟。正常延迟中位 ~2s，p95 < 30s，120s 给足宽容；
            # 但 7+ 分钟的事件几乎肯定是回放/补发，过滤掉。设 0 关闭。
            max_alert_age_sec=int(os.getenv("MAX_ALERT_AGE_SEC", "120")),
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
    ) -> None:
        """每笔进入分发的成交都记进滚动窗口；摘要 / 卡片计数读它，读时再按门槛过滤。"""
        slug = market_slug or ""
        mid = market_id or ""
        entry = {
            "title": market_title or "?",
            "slug": slug,
            "mid": mid,
            "value": value,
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
            and m["value"] >= floor
            and not (blocked and m["tok"] in blocked)
        ]
        if not within:
            return None

        total_value = sum((m["value"] for m in within), Decimal("0"))
        max_match = max(within, key=lambda m: m["value"])

        # 按市场聚合
        bucket: Dict[str, Dict[str, Any]] = {}
        for m in within:
            key = m["slug"] or m["mid"] or m["title"]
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
    ) -> Tuple[List[Decimal], List[Decimal]]:
        """扫一遍滚动窗口，返回近 N 小时内 (同一 signer 的成交额, 同一市场的成交额)，升序。

        卡片上的"近 1H 次数"要按每个接收方自己的门槛数。这里不直接给次数，而是给
        排好序的金额列表：每个接收方 bisect 一下就知道 ≥ 自己门槛的有几笔，
        fanout 时不用每人再扫一遍窗口。市场优先按 slug 比对，没有 slug 才按 market_id。
        """
        cutoff = datetime.now(timezone.utc) - timedelta(hours=hours)
        sig = (signer or "").lower()
        slug_l = (slug or "").lower()
        mid = str(market_id or "")
        by_signer: List[Decimal] = []
        by_market: List[Decimal] = []
        for m in chain(self.recent_matches, self.recent_minor):
            if m["ts"] < cutoff:
                continue
            if sig and m["signer"] == sig:
                by_signer.append(m["value"])
            if slug_l:
                if m["slug_l"] == slug_l:
                    by_market.append(m["value"])
            elif mid and m["mid"] == mid:
                by_market.append(m["value"])
        by_signer.sort()
        by_market.sort()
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
                                str(k): str(v)[:80]
                                for k, v in info["blocked_markets"].items()
                            } if isinstance(info.get("blocked_markets"), dict) else {},
                        }
                        if info.get("unreachable"):
                            valid[str(cid)]["unreachable"] = True
                    state.subscribers = valid
                if "blocked_markets" in saved and isinstance(saved["blocked_markets"], dict):
                    state.blocked_markets = {
                        str(k): str(v)[:80] for k, v in saved["blocked_markets"].items()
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
        """把当前阈值 + offset + lang + summary_interval + subscribers + paused 写盘。失败只 log。"""
        if not self._path:
            return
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
        save_runtime_state(self._path, {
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
        })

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

    def set_address_label(self, address: str, label: str) -> str:
        """给一个地址起别名。label 会被裁到 30 字符。返回最终落库的别名。"""
        key = (address or "").strip().lower()
        clean = (label or "").strip()[:30]
        if not key or not clean:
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
        self.market_meta[token] = (title or token)[:80]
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
        display = (title or token)[:80]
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


def save_runtime_state(path: str, data: Dict[str, Any]) -> None:
    if not path:
        return
    tmp = f"{path}.tmp"
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
        os.replace(tmp, path)
    except Exception as exc:
        LOG.warning("保存 runtime state 失败 (%s): %s", path, exc)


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


def save_seen(path: str, seen: "OrderedDict[str, None]") -> None:
    """原子写 seen 列表。失败只 log，不影响监控。"""
    if not path:
        return
    tmp = f"{path}.tmp"
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        # 先在内存里编码好再一次 write（json.dump(obj, f) 是逐元素调 f.write，略慢）。
        payload = json.dumps(list(seen), separators=(",", ":"))
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(payload)
        os.replace(tmp, path)
    except Exception as exc:
        LOG.warning("保存 seen 状态失败 (%s): %s", path, exc)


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
        "test_caption": "🧪 <b>测试推送</b>（不是真实成交）",
        "card_delay_fmt": "延迟 {n}s",
        "card_anon_wallet": "匿名钱包",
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
            "盯 predict.fun 大单成交，超过你设的阈值就推给你。\n\n"
            "👉 <b>直接点 /menu 就够了</b>，里面能改阈值、汇总频率、语言、暂停。\n\n"
            "<b>常用</b>\n"
            "<code>/menu</code>  打开主菜单\n"
            "<code>/summary</code>  立刻看一次摘要\n"
            "<code>/pause</code> · <code>/resume</code>  暂停 / 恢复推送\n"
            "<code>/lang zh|en</code>  中英切换\n"
            "<code>/unsubscribe</code>  退订私聊\n\n"
            "<b>进阶</b>\n"
            "<code>/set_match 100</code>  直接改阈值（USDT；私聊只改你自己）\n"
            "<code>/blocked</code>  屏蔽的市场列表（卡片上点「🚫 屏蔽该市场」加入）\n"
            "<code>/label 0x… 别名</code> · <code>/labels</code> · <code>/unlabel 0x…</code>\n"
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
        "test_caption": "🧪 <b>Test alert</b> (not a real trade)",
        "card_delay_fmt": "delay {n}s",
        "card_anon_wallet": "Anon wallet",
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
            "Watches large trades on predict.fun and pings you when they cross your threshold.\n\n"
            "👉 <b>Just tap /menu</b> — it covers threshold, digest freq, language, pause.\n\n"
            "<b>Common</b>\n"
            "<code>/menu</code>  open main menu\n"
            "<code>/summary</code>  one-shot summary right now\n"
            "<code>/pause</code> · <code>/resume</code>  stop / start alerts\n"
            "<code>/lang zh|en</code>  switch language\n"
            "<code>/unsubscribe</code>  stop DM alerts\n\n"
            "<b>Advanced</b>\n"
            "<code>/set_match 100</code>  set threshold directly (USDT; DM = your own)\n"
            "<code>/blocked</code>  muted markets (tap “🚫 Mute market” on a card to add)\n"
            "<code>/label 0x… name</code> · <code>/labels</code> · <code>/unlabel 0x…</code>\n"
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


class Telegram:
    # 每个 chat 最多积压多少条待发告警。超了丢最旧的：告警讲究实时，一个 chat 被
    # Telegram 限流（群/频道 20 条/分钟）堵住时，与其把几分钟前的旧单排队发完，
    # 不如保证轮到它时发出去的是最新的。30 条 ≈ 群聊限速下 90 秒的量。
    OUTBOX_MAX_PENDING = 30

    def __init__(self, cfg: Config, client: httpx.AsyncClient) -> None:
        self.cfg = cfg
        self.client = client
        self.base = f"https://api.telegram.org/bot{cfg.tg_bot_token}"
        # 按 chat 一把锁：同一 chat 内串行（保消息顺序、共享限流退避），
        # 不同 chat 之间可以真正并行。
        self._chat_locks: Dict[str, asyncio.Lock] = {}
        # 告警出站队列（见 enqueue）：chat → 待发的 (text, reply_markup, silent)，
        # 每个有积压的 chat 一个后台 worker 按顺序发。
        self._outbox: Dict[str, Deque[Tuple[str, Optional[Dict[str, Any]], bool]]] = {}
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

    # ---------- 告警出站队列 ----------

    def enqueue(
        self,
        text: str,
        *,
        silent: bool = False,
        reply_markup: Optional[Dict[str, Any]] = None,
        chat_id: Optional[Any] = None,
    ) -> None:
        """告警专用的"发了就走"：入队立即返回，由该 chat 自己的后台 worker 顺序发送。

        监控循环不再等 Telegram 的应答，所以：
        - 一个 chat 被限流（429 要等几十秒）或网络慢，只堵它自己的队列，
          不会拖住主频道、其它订阅者和下一轮轮询；
        - 同一 chat 内仍然严格按入队顺序发（worker 串行，且和 send() 共用 chat 锁）。
        命令应答这类需要 message_id / 需要"发完再继续"的场景继续用 send()。
        """
        target = str(chat_id) if chat_id is not None else self.cfg.tg_chat_id
        queue = self._outbox.get(target)
        if queue is None:
            queue = self._outbox[target] = deque()
        queue.append((text, reply_markup, silent))
        if len(queue) > self.OUTBOX_MAX_PENDING:
            queue.popleft()
            dropped = self._outbox_dropped.get(target, 0) + 1
            self._outbox_dropped[target] = dropped
            # 1、2、4、8… 次时各提醒一次，持续拥堵也不会刷屏
            if dropped & (dropped - 1) == 0:
                LOG.warning(
                    "[outbox] chat %s 积压超过 %d 条（多半被 Telegram 限流），"
                    "已丢弃最旧的告警，累计丢弃 %d 条",
                    target, self.OUTBOX_MAX_PENDING, dropped,
                )
        if target not in self._outbox_workers:
            self._outbox_workers[target] = asyncio.create_task(self._drain_chat(target))

    async def _drain_chat(self, target: str) -> None:
        """把某个 chat 的出站队列按顺序发完就退出；之后再有新告警会重新起一个。"""
        queue = self._outbox[target]
        try:
            while queue:
                text, reply_markup, silent = queue.popleft()
                try:
                    message_id = await self.send(
                        text, silent=silent, reply_markup=reply_markup, chat_id=target,
                    )
                except Exception:
                    LOG.exception("[outbox] 发给 chat %s 异常（已跳过这条）", target)
                    continue
                if message_id is None:
                    LOG.warning("[outbox] 发给 chat %s 失败（原因见上一条日志）", target)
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
    ) -> Optional[int]:
        """
        发消息。chat_id 可选；不传 → 默认主告警频道（cfg.tg_chat_id）。
        命令应答场景里传入消息源 chat_id，让 bot 在私聊/群里就地回复。
        """
        chunks = chunk_html_safely(text, 3900) or [text]
        last_message_id: Optional[int] = None
        target_chat = str(chat_id) if chat_id is not None else self.cfg.tg_chat_id

        # 同一 chat 串行发送（保顺序 + 避免对单 chat 并发触发 Telegram 限流）。
        async with self._lock_for(target_chat):
            for idx, chunk in enumerate(chunks):
                # 只在同一条消息的分片之间稍等，保证分片顺序；单片消息（绝大多数告警）
                # 发完立刻返回，不再白等 50ms。
                if idx:
                    await asyncio.sleep(0.05)
                # markup 只附在最后一片，否则按钮会被前面的分片覆盖。
                markup = reply_markup if idx == len(chunks) - 1 else None
                last_message_id = await self._send_one(
                    chunk, silent=silent, reply_markup=markup, chat_id=target_chat,
                )

        return last_message_id

    async def _send_one(
        self,
        text: str,
        *,
        silent: bool,
        reply_markup: Optional[Dict[str, Any]] = None,
        chat_id: Optional[str] = None,
    ) -> Optional[int]:
        payload: Dict[str, Any] = {
            "chat_id": chat_id or self.cfg.tg_chat_id,
            "text": text,
            "parse_mode": "HTML",
            "disable_web_page_preview": True,
            "disable_notification": silent,
        }
        if reply_markup is not None:
            payload["reply_markup"] = json.dumps(reply_markup)

        for attempt in range(5):
            try:
                resp = await self.client.post(f"{self.base}/sendMessage", json=payload)
            except Exception as exc:
                LOG.warning("Telegram sendMessage 网络异常: %s", exc)
                await asyncio.sleep(min(2 ** attempt, 10))
                continue

            if resp.status_code == 429:
                retry_after = 1.0
                try:
                    retry_after = float(resp.json().get("parameters", {}).get("retry_after", 1))
                except Exception:
                    pass
                LOG.warning("Telegram 429 限流，等待 %.1fs", retry_after)
                await asyncio.sleep(retry_after + 0.5)
                continue

            if 500 <= resp.status_code < 600:
                LOG.warning("Telegram %s，重试", resp.status_code)
                await asyncio.sleep(min(2 ** attempt, 10))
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
                    fallback_payload = dict(payload)
                    fallback_payload.pop("parse_mode", None)
                    fallback_payload.pop("reply_markup", None)  # markup 也可能挂在解析问题上
                    fallback_payload["text"] = re.sub(r"<[^>]*>", "", payload["text"])
                    try:
                        resp2 = await self.client.post(
                            f"{self.base}/sendMessage", json=fallback_payload
                        )
                        if resp2.status_code < 400:
                            try:
                                return int(resp2.json().get("result", {}).get("message_id"))
                            except Exception:
                                return None
                        LOG.error(
                            "Telegram 纯文本回退也失败: %s %s",
                            resp2.status_code, resp2.text[:300],
                        )
                    except Exception as exc:
                        LOG.error("Telegram 纯文本回退异常: %s", exc)
                    return None

                # 403（被拉黑 / 用户注销 / bot 被踢）和 "chat not found" 是对方那边的
                # 永久状态，重试、下一条再发都只会得到同样的结果。告诉上层别再往这发了。
                if resp.status_code == 403 or (
                    resp.status_code == 400 and "chat not found" in body.lower()
                ):
                    LOG.warning(
                        "Telegram 拒收 chat=%s: %s %s", payload["chat_id"], resp.status_code, body,
                    )
                    if self.on_chat_unreachable is not None:
                        try:
                            self.on_chat_unreachable(str(payload["chat_id"]), body)
                        except Exception:
                            LOG.exception("on_chat_unreachable 回调异常（忽略）")
                    return None

                # 4xx 一般是请求本身的问题（比如格式错误），重试也修不了。
                LOG.error("Telegram sendMessage 失败: %s %s", resp.status_code, body)
                return None

            try:
                return int(resp.json().get("result", {}).get("message_id"))
            except Exception:
                return None

        LOG.error("Telegram sendMessage 多次重试仍失败，丢弃消息")
        return None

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
            resp = await self.client.post(f"{self.base}/editMessageText", json=payload)
            if resp.status_code >= 400:
                # 常见无害报错：消息内容未变（"message is not modified"）— 直接忽略。
                body = resp.text[:300]
                if "message is not modified" not in body:
                    LOG.warning("editMessageText 失败: %s %s", resp.status_code, body)
        except Exception as exc:
            LOG.warning("editMessageText 异常: %s", exc)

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
            resp = await self.client.post(
                f"{self.base}/editMessageReplyMarkup", json=payload
            )
            if resp.status_code >= 400:
                body = resp.text[:300]
                if "message is not modified" not in body:
                    LOG.warning("editMessageReplyMarkup 失败: %s %s", resp.status_code, body)
        except Exception as exc:
            LOG.warning("editMessageReplyMarkup 异常: %s", exc)

    async def answer_callback_query(
        self, callback_query_id: str, text: str = ""
    ) -> None:
        try:
            await self.client.post(
                f"{self.base}/answerCallbackQuery",
                json={"callback_query_id": callback_query_id, "text": text},
            )
        except Exception as exc:
            LOG.warning("answerCallbackQuery 异常: %s", exc)


class Predict:
    # ---- 钱包地址 → Predict 显示名（告警卡片抬头用）----
    # 成交事件里只有地址、没有名字，名字要拿地址另查：官方接口 GET /v1/account/{address}，
    # 跟轮询成交用同一把 API key。不要改去查网站内部的 graphql.predict.fun：它在
    # Cloudflare 防火墙后面，服务器发过去的请求会被 403 拦掉，结果就是卡片上永远只有短地址。
    #
    # 缓存：查到名字的记 24h；没名字的（没设置过资料 / 地址没有钱包）记 1h，
    # 这样对方之后起了名字，1h 内就能跟上。
    _USERNAME_TTL_HIT = 24 * 3600
    _USERNAME_TTL_MISS = 3600
    _USERNAME_CACHE_MAX = 20000
    # 查询排在"发告警"前面等结果，所以单次只等这么久、不重试；
    # 一批告警总共最多等 _USERNAME_WARM_SEC，到点没查完的转后台，这批先按短地址发。
    _USERNAME_TIMEOUT_SEC = 1.5
    _USERNAME_WARM_SEC = 2.0
    # 同时在途的查询数：一批里冒出几十个新钱包时，不把请求一口气全砸出去
    _USERNAME_CONCURRENCY = 8
    # 熔断：连续失败这么多次后歇一会儿。接口挂了的时候不熔断的话，
    # 每一批新钱包的告警都要白等满超时。
    _USERNAME_FAIL_LIMIT = 3
    _USERNAME_COOLDOWN_SEC = 60.0

    def __init__(self, cfg: Config, client: httpx.AsyncClient) -> None:
        self.cfg = cfg
        self.client = client
        self.headers: Dict[str, str] = (
            {"x-api-key": cfg.predict_api_key} if cfg.predict_api_key else {}
        )
        # 滑动窗口：API 请求时间戳，用来周期性报实际 req/min
        self._request_log: "deque[float]" = deque()
        self._rate_log_last = 0.0
        # address_lower → (name, fetched_at_monotonic)。按写入顺序淘汰，限 _USERNAME_CACHE_MAX 条
        self._username_cache: Dict[str, Tuple[str, float]] = {}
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
            try:
                resp = await self.client.get(
                    f"{self.cfg.predict_api_base}/v1/account/{address}",
                    headers=self.headers,
                    timeout=httpx.Timeout(self._USERNAME_TIMEOUT_SEC),
                )
            except Exception as exc:
                LOG.warning("[username] 查询 %s 网络异常: %r", short_addr(address), exc)
                self._username_failed()
                return stale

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
        return name

    def _username_task_done(self, key: str, task: "asyncio.Task[str]") -> None:
        self._username_tasks.pop(key, None)
        if not task.cancelled() and task.exception() is not None:
            LOG.warning("[username] 查询 %s 意外出错: %r", key[:10], task.exception())

    async def warm_usernames(self, addresses: Iterable[str]) -> None:
        """分发一批告警之前，把还没缓存的地址并发查一遍，最多等 _USERNAME_WARM_SEC。

        dispatch 只读缓存（cached_username）、不 await，所以名字要赶在分发前进缓存。
        到点还没查完的不再等：这一批先按短地址发出去，查询留在后台跑完，
        同一个钱包下次再成交就有名字了。永远不抛异常（取消除外）。
        """
        now = time.monotonic()
        if now < self._username_paused_until:
            return
        waiting: List["asyncio.Task[str]"] = []
        for address in addresses:
            key = str(address or "").lower()
            if not key or self._fresh_username(key, now) is not None:
                continue
            task = self._username_tasks.get(key)
            if task is None:
                task = asyncio.create_task(self.resolve_username(address))
                self._username_tasks[key] = task
                task.add_done_callback(functools.partial(self._username_task_done, key))
            waiting.append(task)
        if waiting:
            await asyncio.wait(waiting, timeout=self._USERNAME_WARM_SEC)

    def cancel_username_lookups(self) -> None:
        """收尾用：不会再有告警要用名字了，还在后台跑的查询直接取消。"""
        for task in list(self._username_tasks.values()):
            task.cancel()

    def cached_username(self, address: str) -> str:
        """同步读显示名缓存，永远不发请求（过期的旧名字也照用，总比短地址强）。
        dispatch 热路径用这个，不会被接口拖慢；缓存由 monitor_matches 在分发前
        调 warm_usernames 预热。"""
        if not address:
            return ""
        cached = self._username_cache.get(address.lower())
        return cached[0] if cached else ""

    def _record_request(self) -> None:
        """记录一次 API 调用，每 5 分钟把窗口内总数 + 平均 RPS 写一条日志。"""
        now = time.monotonic()
        self._request_log.append(now)
        # 只保留最近 60 秒
        cutoff = now - 60
        while self._request_log and self._request_log[0] < cutoff:
            self._request_log.popleft()
        # 每 300 秒报一次
        if now - self._rate_log_last >= 300:
            self._rate_log_last = now
            count_60s = len(self._request_log)
            limit = max(1, self.cfg.predict_rate_limit_per_min)
            pct = count_60s * 100 // limit
            LOG.info(
                "[predict-api] 最近 60s = %d 次调用（限速 %d/min，占用 %d%%）",
                count_60s, limit, pct,
            )

    async def get(self, path: str, params: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
        """
        统一的 Predict API GET：429 / 5xx / 网络错误一律指数退避重试。
        - 429：尊重 Retry-After header，否则按 2^attempt（带 jitter）退
        - 5xx：指数退避 + jitter
        - 网络异常：同上
        - 4xx（非 429）：直接抛
        - 重试上限由 API_MAX_RETRIES 控制（默认 5）
        """
        url = f"{self.cfg.predict_api_base}{path}"
        last_exc: Optional[BaseException] = None
        max_attempts = max(1, self.cfg.api_max_retries)

        for attempt in range(max_attempts):
            # 每次真实发出的请求都计数（含 429/5xx/网络异常后的重试），
            # 否则日志里的 req/min 在限流或抖动期间会明显偏低。
            self._record_request()
            try:
                resp = await self.client.get(url, params=params, headers=self.headers)
            except (httpx.TimeoutException, httpx.NetworkError, httpx.HTTPError) as exc:
                last_exc = exc
                delay = min(30.0, 2 ** attempt + random.random())
                LOG.warning(
                    "Predict API %s 网络异常 (attempt=%d/%d): %s — %.1fs 后重试",
                    path, attempt + 1, max_attempts, exc, delay,
                )
                await asyncio.sleep(delay)
                continue

            if resp.status_code == 429:
                retry_after_raw = resp.headers.get("Retry-After")
                try:
                    delay = float(retry_after_raw) if retry_after_raw else min(30.0, 2 ** attempt)
                except ValueError:
                    delay = min(30.0, 2 ** attempt)
                LOG.warning(
                    "Predict API %s 429 限流 (attempt=%d/%d) — %.1fs 后重试",
                    path, attempt + 1, max_attempts, delay,
                )
                await asyncio.sleep(delay + 0.5)
                continue

            if 500 <= resp.status_code < 600:
                delay = min(30.0, 2 ** attempt + random.random())
                LOG.warning(
                    "Predict API %s %s (attempt=%d/%d) — %.1fs 后重试",
                    path, resp.status_code, attempt + 1, max_attempts, delay,
                )
                await asyncio.sleep(delay)
                continue

            resp.raise_for_status()

            data = resp.json()

            if isinstance(data, dict) and data.get("success") is False:
                raise RuntimeError(f"Predict API 返回失败: {data}")

            if not isinstance(data, dict):
                raise RuntimeError(f"Predict API 返回格式不是 dict: {type(data)}")

            return data

        raise RuntimeError(
            f"Predict API {path} 重试 {max_attempts} 次仍失败"
        ) from last_exc

    async def fetch_new_matches(
        self,
        seen_ids: "OrderedDict[str, None]",
        page_size: int,
        max_pages: int,
    ) -> Tuple[List[Tuple[str, Dict[str, Any]]], bool]:
        """
        从最新往旧翻页拉取成交，遇到已 seen 的事件即停止。

        不传 minValueUsdtWei：实测 Predict 这个参数是按"成交份额数"过滤的，
        会把"低份额 × 高单价"的真大单（如 100 shares × $50 = $5000）一并丢掉。
        因此服务端不过滤，全部交给客户端按 notional value 过滤。

        "遇到 seen 即停"指的是停止往后翻页，而不是停止看当前这一页：同一页里排在
        已 seen 成交后面的，仍可能是晚一拍才入库的新成交（同一区块的多笔成交分批
        写库、executedAt 并列时排序不稳定等）。整页反正已经拉回来了，全部过一遍
        不花任何额外请求，却能避免这类成交被永久漏掉。

        seen_ids 直接以只读方式做成员判断（O(1)），不复制。
        返回 (接口原始顺序即时间倒序的 (event_id, event) 列表, 是否翻满 max_pages 仍未追上)。
        event_id 在这里算好一次，调用方直接复用，避免重复 sha256。
        """
        out: List[Tuple[str, Dict[str, Any]]] = []
        after: Optional[str] = None

        for _ in range(max(1, max_pages)):
            params: Dict[str, Any] = {"first": page_size}
            if after:
                params["after"] = after

            data = await self.get("/v1/orders/matches", params=params)
            rows = data.get("data") or data.get("matches") or []
            if not rows:
                return out, False

            caught_up = False
            for ev in rows:
                if not isinstance(ev, dict):
                    continue  # 防御：一条畸形记录不该让整轮轮询抛异常、之后每轮都卡在它上面
                eid = stable_event_id(ev)
                if eid in seen_ids:
                    caught_up = True
                    continue
                out.append((eid, ev))

            # 这一页里已经出现处理过的成交，或者不到一页（到尽头了）→ 不用再往后翻
            if caught_up or len(rows) < page_size:
                return out, False

            page_info = data.get("pageInfo") or {}
            after = (
                data.get("cursor")
                or data.get("nextCursor")
                or page_info.get("endCursor")
            )
            if not after:
                return out, False

        return out, True

def market_title_of(m: Dict[str, Any]) -> str:
    mid = m.get("id") or m.get("marketId") or "?"
    return str(
        m.get("title") or m.get("question") or m.get("name") or f"Market {mid}"
    )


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
        label = (title or token)[:40]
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


class TelegramBot:
    """Telegram 命令/菜单处理。长轮询 getUpdates，运行期改 RuntimeState 的阈值。"""

    def __init__(
        self,
        cfg: Config,
        state: RuntimeState,
        tg: Telegram,
        client: httpx.AsyncClient,
        predict: "Predict",
    ) -> None:
        self.cfg = cfg
        self.state = state
        self.tg = tg
        self.client = client
        self.predict = predict
        self.base = tg.base
        # 命令可以来自任何 chat（私聊 / 群 / 主告警频道）；回复就地。
        # 主告警频道（cfg.tg_chat_id）只用作告警目的地。
        self._main_chat_id = str(cfg.tg_chat_id)
        # 写入类命令（改阈值/测试推送/改摘要间隔）只有这些 user_id 能用。
        # 空集合 = 不限制（兼容老部署，但强烈建议设置 ALLOWED_USER_IDS）。
        self._admin_user_ids = cfg.allowed_user_ids

    def _is_admin(self, user_id: Any) -> bool:
        """是否允许执行写操作。空白名单时回退为"所有人都可"。"""
        if not self._admin_user_ids:
            return True
        try:
            return int(user_id) in self._admin_user_ids
        except (TypeError, ValueError):
            return False

    def _t(self, chat_id: Any, key: str) -> str:
        """按"这个 chat 自己的语言"取翻译：主频道 = 全局语言，私聊 = 订阅者各自的语言。"""
        return tr(self.state.get_lang_for(chat_id), key)

    async def run(self, stop: asyncio.Event) -> None:
        LOG.info("Telegram 命令机器人启动，主告警 chat_id=%s（命令接受来自任意 chat）", self._main_chat_id)

        await self._prepare()

        # 从持久化的 runtime state 恢复 offset，避免重启后重新处理 24h 内的旧命令。
        offset = self.state.telegram_offset
        if offset:
            LOG.info("Telegram 长轮询从 offset=%d 续跑", offset)
        long_poll_timeout = 25
        # 长轮询要求 HTTP 超时大于 polling timeout
        http_timeout = httpx.Timeout(long_poll_timeout + 10)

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
                await asyncio.sleep(3)
                continue

            if not payload.get("ok"):
                code = payload.get("error_code")
                desc = payload.get("description", "")
                if code == 409:
                    LOG.warning(
                        "Telegram getUpdates 冲突 409：另一个实例占着轮询，或 webhook 还在生效。"
                        "正在重新尝试 deleteWebhook。详情：%s",
                        desc,
                    )
                    await self._delete_webhook()
                elif code == 401:
                    LOG.error("Telegram token 无效（401），命令机器人退出。检查 TG_BOT_TOKEN。")
                    return
                else:
                    LOG.warning("Telegram getUpdates 错误 %s: %s", code, desc)
                try:
                    await asyncio.wait_for(stop.wait(), timeout=3)
                except asyncio.TimeoutError:
                    pass
                continue

            updates = payload.get("result") or []
            for update in updates:
                offset = int(update.get("update_id", 0)) + 1
                # 先把 offset 记进内存再处理：进程在处理中途被停掉（部署时的 SIGTERM）时，
                # 退出前的最后一次 persist 会带上它，重启后不会把这条 update 再执行一遍
                # ——"暂停/恢复""屏蔽"这类开关型按钮重放一次就等于被悄悄翻回去了。
                self.state.telegram_offset = offset
                try:
                    await self._handle_update(update)
                except Exception:
                    LOG.exception("处理 Telegram update 出错")

            # 处理完一批就把 offset 落盘（即便没有 update 也无所谓，文件 atomic write 很便宜）。
            if updates:
                self.state.persist()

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
                await self.tg.send("⛔ 仅管理员可改全局阈值。", chat_id=src)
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
                f"⛔ 仅管理员可执行此命令。当前 user_id=<code>{user_id}</code>。",
                chat_id=src,
            )
            LOG.warning("非管理员尝试 %s: user=%s id=%s", cmd, user_label, user_id)
            return
        if cmd in main_chat_admin_cmds and is_main and not is_admin:
            await self.tg.send(
                f"⛔ 仅管理员可在主频道执行此命令。私聊 bot 调你自己的不需要管理员权限。",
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
                _menu_text(self.state, chat_id=chat_id),
                reply_markup=_persistent_keyboard(),
                chat_id=src,
            )
        elif cmd == "/whoami":
            scope = "全局（主告警频道）" if is_main else "私聊订阅"
            my_threshold = self.state.get_threshold_for(chat_id)
            await self.tg.send(
                f"你的 Telegram user_id：<code>{user_id}</code>\n"
                f"用户名：<code>{html.escape(str(user_label))}</code>\n"
                f"管理员权限：<b>{'✅ 是' if is_admin else '❌ 否'}</b>\n"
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
                await self.tg.send("⛔ 仅管理员", chat_id=src)
                return
            await self._send_subscriber_list(reply_chat_id=src)
        elif cmd == "/label":
            await self._handle_label(arg, reply_chat_id=src)
        elif cmd == "/unlabel":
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
                await self.tg.answer_callback_query(cb_id, "⛔ admin only")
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
                await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可改汇总频率")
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
                await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可改全局显示")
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
                await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可暂停全局推送")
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
                await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可改全局屏蔽")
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
                await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可改全局屏蔽")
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
                await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可改全局屏蔽")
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
            await self.tg.answer_callback_query(cb_id, "⛔ 仅管理员可改全局阈值")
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
        """/label 0xabc... 我的别名 — 任何用户都能维护这张共享别名表。"""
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


def event_value_usdt(event: Dict[str, Any], cfg: Config) -> Decimal:
    """
    解出本笔成交的 USDT 总额。优先级：
    (1) API 直接给的 valueUsdt / notionalUsdt / valueUsdtWei 等字段
    (2) 链上 OrderFilled 同名字段：takerAmountFilled（当 takerAssetId=0）
        或 makerAmountFilled（当 makerAssetId=0）— 0 在 Predict 的 ConditionalTokens
        语义里是 collateral（USDT）
    (3) 其它直接的 USDT 金额字段：collateralAmount / usdtAmount / usdAmount
    (4) 都没有 → 返回 0 + 写 warning，让 alert 显示 "-"，**禁止再用
        amountFilled × priceExecuted 兜底**：实测 priceExecuted 不是 per-share
        价格，会算出离谱的天文数字。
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

    # (4) 兜底：amount × priceExecuted。曾经因为某些市场算出 6.88e16 的天文数字
    # 被禁用，但禁用后没有 valueUsdt / takerAmountFilled 的事件会被静默过滤掉，
    # 整个 bot 沉默。这里加一道"合理范围"护栏：
    #  - 单笔 < 1B USDT 才用兜底（trump-china 那种 6.88e16 会被拦下）
    #  - 第一次用兜底 LOG 一条 INFO 方便排查，之后降为 DEBUG（否则每笔成交一行）
    # 价格用 PRICE_WEI_FLOOR 解码：1¢ 以下的价格 wei 值 < 1e16，按 to_decimal 的默认
    # 下限会被当成"没编码的整数"原样返回，amount × price 直接变成 1e15+ 量级 ——
    # 上面那种天文数字正是这个量级。修正后低价（冷门 / 长尾）市场的大单能正常算出金额。
    amount = to_decimal(event.get("amountFilled") or taker.get("amount"), cfg.shares_wei_decimals)
    price = to_decimal(
        event.get("priceExecuted") or taker.get("price"),
        cfg.usdt_wei_decimals,
        wei_floor=PRICE_WEI_FLOOR,
    )
    if amount > 0 and price > 0:
        fallback_notional = amount * price
        if 0 < fallback_notional < Decimal("1000000000"):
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
        return notional / amount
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
    signer_values: List[Decimal]  # 近 1H 同一钱包的历史成交额，升序（不含本笔）
    market_values: List[Decimal]  # 近 1H 同一市场的历史成交额，升序（不含本笔）
    _rendered: Dict[Tuple[Any, ...], Tuple[str, Optional[Dict[str, Any]]]] = field(
        default_factory=dict, repr=False,
    )

    @staticmethod
    def _count(values: List[Decimal], threshold: Optional[Decimal]) -> int:
        """历史里 ≥ 门槛的笔数，再 +1 算上当前这笔（它此刻还没进滚动窗口）。"""
        if threshold is None:
            return len(values) + 1
        return len(values) - bisect.bisect_left(values, threshold) + 1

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

        底部按钮：查看市场 / 查看钱包 / 交易哈希，第二行屏蔽该市场。
        threshold：接收方自己的门槛，"近 1H 次数"只数 ≥ 它的成交（即它实际收到过的）。
        返回的 markup 会被多个接收方共用，调用方不要原地修改。
        """
        signer_n = self._count(self.signer_values, threshold)
        market_n = self._count(self.market_values, threshold)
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

    raw_title = str(
        market.get("title")
        or market.get("question")
        or market.get("name")
        or event.get("marketTitle")
        or ""
    )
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
    if parent_clean:
        market_block = f"📊 <b>{normalize_text(parent_clean)}</b>\n" + (
            f"{title_safe} — {outcome_safe}" if has_outcome else title_safe
        )
    else:
        market_block = f"📊 <b>{title_safe}</b>" + (
            f"\n{outcome_safe}" if has_outcome else ""
        )

    amount = to_decimal(event.get("amountFilled") or taker.get("amount"), cfg.shares_wei_decimals)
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
        state.remember_market(block_token, (parent_clean or raw_title or "").strip())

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
) -> Tuple[bool, int]:
    """
    分发一笔成交告警：主频道（过全局阈值）+ 私聊订阅者（按各自门槛）。

    只做"定接收方 → 渲染 → 入队"，全程同步、不等 Telegram 应答：真正的发送由
    Telegram.enqueue 的每 chat 后台 worker 完成，所以这里不会被任何一个慢 / 被限流
    的 chat 拖住，监控循环可以马上回去拉下一轮。
    notional 由调用方在过滤阶段算好传入，避免重复解析。
    返回 (是否入了主频道的队, 入了几个订阅者的队)。
    """
    signer = extract_signer(ev)
    market = _market_of(ev)
    mid = str(market.get("id") or ev.get("marketId") or "")
    slug = _market_slug_of(market)
    # 市场屏蔽 token：主频道和每个订阅者各自判断是否屏蔽了这个市场。
    block_token = market_block_token(mid, slug)

    # 主告警频道：过全局阈值才发；state.paused 时全局静默；屏蔽的市场跳过
    to_main = (
        notional >= state.threshold_usdt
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
        if notional < sub_threshold:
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
        if to_main:
            text, markup = card.render(
                state.lang,
                name_mode=state.get_name_display_for(state.main_chat_id),
                threshold=state.threshold_usdt,
            )
            tg.enqueue(text, reply_markup=markup)
        for sub_chat_id, sub_lang, sub_mode, sub_threshold in subs:
            text, markup = card.render(sub_lang, name_mode=sub_mode, threshold=sub_threshold)
            tg.enqueue(text, reply_markup=markup, chat_id=sub_chat_id)

    # 记入滚动窗口（摘要 + 之后卡片上的近 1H 次数），不影响告警发送。
    # 必须放在渲染之后：卡片上的次数是"历史 + 本笔"，本笔此刻还不能在窗口里。
    if notional > 0:
        try:
            state.add_match_for_summary(
                market_title=market_title_of(market),
                market_slug=slug,
                market_id=mid,
                value=notional,
                signer=signer,
                timestamp=(
                    parse_iso_ts(ev.get("executedAt") or ev.get("createdAt"))
                    or datetime.now(timezone.utc)
                ),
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


async def _sleep_or_stop(stop: asyncio.Event, seconds: float) -> None:
    """睡 seconds 秒，stop 置位就提前醒。seconds <= 0 时也让出一次事件循环。"""
    if seconds <= 0:
        await asyncio.sleep(0)
        return
    try:
        await asyncio.wait_for(stop.wait(), timeout=seconds)
    except asyncio.TimeoutError:
        pass


async def monitor_matches(
    cfg: Config,
    state: RuntimeState,
    predict: Predict,
    tg: Telegram,
    stop: asyncio.Event,
) -> None:
    # seen 至少要装得下"一轮最多能拉回来的条数"的两倍：每轮都会把拉回来的整页过一遍，
    # 页里的旧成交必须还在 seen 里，否则会被当成新成交反复推送。默认的 10000 远大于
    # 这个下限，这里只是防 MAX_SEEN_IDS 被配得比一页还小。
    seen_cap = max(cfg.max_seen_ids, 2 * cfg.matches_page_size * cfg.matches_max_pages)
    seen: "OrderedDict[str, None]" = load_seen(cfg.seen_state_path, seen_cap)
    # 从磁盘加载到了 seen，说明这是重启续跑（不是空白首次部署）。续跑场景下
    # 历史事件已经在 seen 里了，"新事件"自然就是上次保存之后才发生的，可以直接告警。
    resumed_from_disk = bool(seen)
    startup = True
    raw_logged = False  # 只对第一笔事件记一次原始字段，便于调试解码
    seen_dirty = False
    last_seen_save = time.monotonic()
    consecutive_errors = 0
    heartbeat = dict.fromkeys(("polls", "new", "filtered", "main", "subs"), 0)
    heartbeat_since = time.monotonic()

    while not stop.is_set():
        round_started = time.monotonic()
        backoff = 0.0
        try:
            # 首次启动且 seen 为空时，只拉一页 seed，避免 fetch_new_matches 因为
            # 没有"已知"事件而连翻 max_pages 把全站历史都拉下来。
            seeding = startup and not resumed_from_disk
            max_pages = 1 if seeding else cfg.matches_max_pages

            fetched, hit_max = await predict.fetch_new_matches(
                seen_ids=seen,
                page_size=cfg.matches_page_size,
                max_pages=max_pages,
            )

            # seed 那一轮只拉一页、必然"翻满"，不算追不上
            if hit_max and not seeding:
                LOG.warning(
                    "fetch_new_matches 翻满 %d 页仍未追上 seen — "
                    "成交速率高于轮询能力，考虑减小 POLL_INTERVAL_SEC 或增大 MATCHES_MAX_PAGES",
                    max_pages,
                )

            # 每次会话第一笔成交，把完整 JSON 写到日志（截断 4000 字符）。
            # 这样金额编码、tx 哈希字段、用户名字段任何位置改了，都能从日志一眼看出。
            if fetched and not raw_logged:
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
                    to_decimal(ev0.get("amountFilled") or taker0.get("amount"), cfg.shares_wei_decimals),
                    to_decimal(
                        ev0.get("priceExecuted") or taker0.get("price"),
                        cfg.usdt_wei_decimals, wei_floor=PRICE_WEI_FLOOR,
                    ),
                    event_value_usdt(ev0, cfg),
                )
                raw_logged = True

            # 关键：所有拉到的事件先记 seen（不管金额大小）。否则低于阈值的小单
            # 永远不进 seen，会被下一轮重复拉取、重复解析、重复打日志——
            # 行情清淡时等于每轮都在做无用功，还可能虚假触发 hit_max。
            # 接口按时间倒序返回，这里反过来按"旧 → 新"处理：seen 的淘汰顺序、
            # 后面的发送顺序都跟成交的先后一致。
            fetched_n = len(fetched)
            new_events: List[Dict[str, Any]] = []
            for eid, ev in reversed(fetched):
                if eid in seen:
                    continue
                seen[eid] = None
                new_events.append(ev)
            new_n = len(new_events)
            if new_n:
                seen_dirty = True

            while len(seen) > seen_cap:
                seen.popitem(last=False)

            # 客户端按 notional value 过滤。门槛取"全局 + 所有订阅者中最低值"，
            # 让每个订阅者都能拿到 ≥ 自己门槛的成交。后续在分发处再按各自门槛二次筛。
            # notional 在这里算一次，随事件一路传到 _dispatch_match，不再重复解析。
            # 绝大多数轮次没有新成交，那时连最低门槛都不用算。
            min_threshold = state.threshold_usdt
            fresh: List[Tuple[Dict[str, Any], Decimal]] = []
            if new_events:
                for _cid, _info in state.subscribers.items():
                    # Telegram 已拒收的订阅者、主频道残留的订阅条目都不会被分发，
                    # 不参与拉低门槛
                    if _info.get("unreachable") or _cid == state.main_chat_id:
                        continue
                    try:
                        sub_th = Decimal(str(_info.get("threshold_usdt", "0")))
                        if sub_th > 0 and sub_th < min_threshold:
                            min_threshold = sub_th
                    except (InvalidOperation, ValueError, TypeError):
                        continue
                for ev in new_events:
                    try:
                        notional = event_value_usdt(ev, cfg)
                    except Exception:
                        # 单笔解码异常不能连累同一批的其它成交（它们已经进了 seen，
                        # 这一轮不处理就再也不会被处理）
                        LOG.exception("[matches] 成交金额解码异常，跳过这一笔")
                        continue
                    if notional >= min_threshold:
                        fresh.append((ev, notional))
            filtered_n = len(fresh)

            # 实时性过滤：丢掉 executedAt 距 now 超过 max_alert_age_sec 的事件。
            # 触发场景：bot 重启回放、Predict API 滞后追溯、用户切阈值后 fanout 才命中
            # 旧单 —— 这些都不算"实时"，推出去会让用户看到 "延迟 7 分钟" 这种过时告警。
            # 仍把它们留在 seen 里（避免下一轮再重复评估），只是不发。
            if fresh and cfg.max_alert_age_sec > 0:
                now_utc = datetime.now(timezone.utc)
                limit_sec = cfg.max_alert_age_sec
                fresh_realtime: List[Tuple[Dict[str, Any], Decimal]] = []
                stale_n = 0
                for ev, notional in fresh:
                    ts = parse_iso_ts(ev.get("executedAt") or ev.get("createdAt"))
                    if ts is not None and (now_utc - ts).total_seconds() > limit_sec:
                        stale_n += 1
                        continue
                    fresh_realtime.append((ev, notional))
                if stale_n:
                    LOG.info(
                        "[matches] 丢弃 %d 个过时事件（>%ds 旧），保留 %d 个实时",
                        stale_n, limit_sec, len(fresh_realtime),
                    )
                fresh = fresh_realtime

            # 决定本轮要不要真发告警：
            # - 不是 startup（已经跑过几轮）→ 永远发
            # - startup + 有 seen 文件（重启续跑）→ "fresh" 是上次保存后的新单 → 发
            # - startup + 无 seen 文件（首次部署 / 状态丢失）→ 默认静默 seed，
            #   除非显式 ALERT_ON_STARTUP=true 让用户主动选择补推历史
            should_alert = (not seeding) or cfg.alert_on_startup

            sent_main = 0
            sent_subs = 0

            if fresh and not should_alert:
                LOG.info(
                    "首次启动（无 seen 文件），已记录 %d 条历史成交但不告警，等下一轮新单",
                    len(fresh),
                )
            elif fresh:
                # 分发前把这批成交的钱包显示名查进缓存：dispatch 只读缓存、不 await。
                # 最多等 Predict._USERNAME_WARM_SEC；查不到 / 没查完的自然退回短地址。
                # 名字只是锦上添花，这一步出任何岔子都不能挡住发告警。
                unique_signers = {extract_signer(ev) for ev, _ in fresh}
                unique_signers.discard("")
                if unique_signers:
                    try:
                        await predict.warm_usernames(unique_signers)
                    except Exception:
                        LOG.exception("[username] 预热用户名缓存异常，这一批按短地址发")

                # fresh 已经是"旧 → 新"，按成交先后入队。
                for ev, notional in fresh:
                    try:
                        to_main, to_subs = _dispatch_match(
                            ev, cfg, state, tg, predict, notional,
                        )
                        sent_main += int(to_main)
                        sent_subs += to_subs
                    except Exception:
                        LOG.exception(
                            "[matches] 单笔事件分发异常 tx=%s — 继续下一笔",
                            extract_tx_hash(ev)[:16],
                        )

            # 每轮统计存进 state.last_iter_stats 便于排障。日志则只在"有过阈值的
            # 成交"时逐轮打 INFO；其余轮次（0.2s 一轮，绝大多数什么都没发生）汇总成
            # 每分钟一行心跳，不再每秒刷 5 行。要逐轮看就把 LOG_LEVEL 调成 DEBUG。
            state.last_iter_stats = {
                "ts": datetime.now(timezone.utc).isoformat(),
                "fetched": fetched_n,
                "new": new_n,
                "filtered": filtered_n,
                "min_threshold": str(min_threshold),
                "fresh": len(fresh),
                "subs_count": len(state.subscribers),
                "sent_main": sent_main,
                "sent_subs": sent_subs,
                "global_threshold": str(state.threshold_usdt),
            }
            LOG.log(
                logging.INFO if fresh else logging.DEBUG,
                "[matches] fetched=%d new=%d filtered=%d(min_th=$%s) fresh=%d"
                " → 入队 main=%d subs=%d/%d",
                fetched_n, new_n, filtered_n, min_threshold, len(fresh),
                sent_main, sent_subs, len(state.subscribers),
            )
            heartbeat["polls"] += 1
            heartbeat["new"] += new_n
            heartbeat["filtered"] += filtered_n
            heartbeat["main"] += sent_main
            heartbeat["subs"] += sent_subs
            now_mono = time.monotonic()
            if now_mono - heartbeat_since >= MONITOR_HEARTBEAT_SEC:
                LOG.info(
                    "[matches] 心跳：近 %.0fs 轮询 %d 次，新成交 %d 条，"
                    "过阈值 %d 条 → 入队 main=%d subs=%d；待发 %d 条",
                    now_mono - heartbeat_since,
                    heartbeat["polls"], heartbeat["new"],
                    heartbeat["filtered"], heartbeat["main"], heartbeat["subs"],
                    tg.pending_alerts(),
                )
                heartbeat = dict.fromkeys(heartbeat, 0)
                heartbeat_since = now_mono

            startup = False

            # seen 落盘放到线程池：文件可到几百 KB，同步写会卡住整个事件循环
            # （包括 Telegram 应答和 fanout）。节流规则见 SEEN_SAVE_INTERVAL_SEC。
            if seen_dirty and (
                filtered_n or now_mono - last_seen_save >= SEEN_SAVE_INTERVAL_SEC
            ):
                await asyncio.to_thread(save_seen, cfg.seen_state_path, seen)
                seen_dirty = False
                last_seen_save = time.monotonic()

            consecutive_errors = 0

        except Exception:
            # 监控异常只记日志，不再往 Telegram 推"中断/恢复"提醒
            # （用户反馈是噪音；API 抖动靠 get() 的退避重试自愈即可）。
            # 连续失败时退避拉长到最多 30s：API key 失效这类"重试也没用"的错误，
            # 不至于每秒打一屏 traceback、每秒白发一次请求。
            consecutive_errors += 1
            backoff = min(30.0, float(2 ** min(consecutive_errors - 1, 5)))
            LOG.exception(
                "监控成交大单出错（连续第 %d 次，%.0fs 后重试）", consecutive_errors, backoff,
            )

        if backoff:
            await _sleep_or_stop(stop, backoff)
        else:
            # 固定周期：从本轮开始时刻算，扣掉这一轮已经花掉的时间。以前是"干完活再睡
            # 满一个 interval"，实际周期 = interval + 请求耗时，达不到配置的轮询频率。
            await _sleep_or_stop(
                stop, cfg.poll_interval_sec - (time.monotonic() - round_started),
            )

    # 走到这里是 stop 置位后的正常收尾（被 cancel 不会到这）：把攒着的 seen 写掉。
    if seen_dirty:
        save_seen(cfg.seen_state_path, seen)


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
    # Railway 日志；0.2s 一轮的轮询还会每秒多刷 5 行。无论 LOG_LEVEL 设多低都压到 WARNING。
    for noisy in ("httpx", "httpcore"):
        logging.getLogger(noisy).setLevel(logging.WARNING)

    cfg = Config.from_env()
    state = RuntimeState.from_config(cfg)

    LOG.info(
        "启动配置: threshold=%s poll=%ss subscribers=%d",
        cfg.threshold_usdt, cfg.poll_interval_sec, len(state.subscribers),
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

    stop = asyncio.Event()

    def _stop(*_: Any) -> None:
        stop.set()

    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            asyncio.get_running_loop().add_signal_handler(sig, _stop)
        except NotImplementedError:
            pass

    timeout = httpx.Timeout(cfg.request_timeout_sec)
    # 速度优化：
    # 1) HTTP/2 复用 TCP+TLS 连接 → 节省每次握手 ~50-150ms（Predict 服务端支持
    #    时自动启用，不支持时无声回退到 HTTP/1.1）
    # 2) 连接池：matches 轮询 + getUpdates 长轮询并发，
    #    保 20 条空闲连接随时可用，避免连接重建
    transport_limits = httpx.Limits(
        max_keepalive_connections=20,
        max_connections=30,
        keepalive_expiry=60,
    )

    # http2 需要 h2 包；没装就降级到 http2=False（确保 import 不会失败）
    try:
        import h2  # noqa: F401  # 仅探测是否可用
        use_http2 = True
    except ImportError:
        use_http2 = False
        LOG.info("h2 包未安装，HTTP/2 不启用（pip install h2 可省每次 ~50-150ms 握手）")

    async with httpx.AsyncClient(
        timeout=timeout,
        http2=use_http2,
        limits=transport_limits,
        # User-Agent 让 Predict 一眼能看出是这个 bot，方便他们排查
        headers={"User-Agent": "predict-whale-bot/1.0"},
    ) as client:
        tg = Telegram(cfg, client)
        predict = Predict(cfg, client)
        bot = TelegramBot(cfg, state, tg, client, predict)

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

        # 启动通知：每个进程只发一次。（不放在 monitor_matches 里 —— 那个任务万一被
        # _supervise 原地重启，不该再往主频道报一遍"已启动"。）
        await tg.send(
            f"{t(state, 'match_started')}\n"
            f"{t(state, 'threshold')}: <b>${fmt_decimal(state.threshold_usdt, 2)} USDT</b>\n"
            f"Mode: <code>matches</code> ｜ Poll: <code>{cfg.poll_interval_sec}s</code>\n"
            f"{t(state, 'open_menu_hint')}",
            silent=True,
            reply_markup=_persistent_keyboard(),
        )

        def _spawn(name: str, factory: Callable[[], Awaitable[None]]) -> "asyncio.Task[None]":
            return asyncio.create_task(_supervise(name, factory, stop), name=name)

        # 成交大单监控（始终运行，盘口监控已移除）。
        monitor_task = _spawn(
            "monitor_matches", lambda: monitor_matches(cfg, state, predict, tg, stop),
        )
        # 菜单/命令处理任务，与监控任务并行。
        bot_task = _spawn("telegram_bot", lambda: bot.run(stop))
        # 每 N 秒推一次摘要。state.summary_interval_sec=0 时任务空转直到被打开。
        summary_task = _spawn(
            "summary_runner", lambda: summary_runner(cfg, state, tg, stop),
        )

        await stop.wait()

        # 收尾按"丢了有多疼"排序：平台从发停止信号到强杀之间留的时间可能很短，
        # 越重要的越先做。
        # 1) 命令长轮询和摘要任务直接取消，随即把 runtime state 落盘。SIGTERM 抵达时
        #    pending 的 Telegram callback 可能刚把订阅者阈值改完但还没走到 persist()，
        #    这一步保证用户最后一次操作不会因为容器被强杀而丢失。
        bot_task.cancel()
        summary_task.cancel()
        await asyncio.gather(bot_task, summary_task, return_exceptions=True)
        try:
            state.persist()
            LOG.info("[persist] final flush on shutdown ok")
        except Exception as exc:
            LOG.warning("[persist] final flush on shutdown 失败: %s", exc)

        # 2) 监控任务留一点时间跑完当前这一轮（已经拉回来的成交照常入队、seen 落盘），
        #    超时再强行取消。
        await asyncio.wait({monitor_task}, timeout=SHUTDOWN_MONITOR_GRACE_SEC)
        monitor_task.cancel()
        await asyncio.gather(monitor_task, return_exceptions=True)
        predict.cancel_username_lookups()

        # 3) 已经入队的告警尽量发完，最后才是停止通知。
        await tg.flush(SHUTDOWN_FLUSH_SEC)
        await tg.send(t(state, "stopped"), silent=True)



if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
    except Exception as exc:
        print(f"启动失败: {exc}", file=sys.stderr)
        sys.exit(1)
