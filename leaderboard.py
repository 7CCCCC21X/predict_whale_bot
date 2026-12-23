"""
Predict 每日盈亏榜：记账、结算、官方盈亏，外加一个网页看板。

predict_whale_bot.py 的 main() 建一个 Board 交给成交监控，监控每拉到一条新成交就调
Board.ingest_live() 记一笔；网页由 BoardServer 在 PORT 上提供。这个模块不 import
predict_whale_bot（那边是当 __main__ 跑的，反过来 import 会再加载出一份），用到的东西都由
main() 传进来。

口径（网页底部也写着）
- 当日盈亏：Predict 官方的累计盈亏曲线（GET /v1/account/{address}/pnl，就是 predict.fun
  个人主页上那条线）在当天 0 点到现在之间的变化，日子按 DISPLAY_TZ 算。曲线按小时出点、
  最后一个点是"现在"，所以要过了 1 点才有一个稳定的"0 点"读数；在那之前、以及还没轮到刷新
  的钱包，显示按成交和结算自己算的估算值（页面上带 ≈）。
- 胜率：当天结算的市场里（按结算时间算日子），这个钱包赚钱的市场占比。一个市场里不管
  买卖了几次、买的哪一边，合起来算一个结果：现金进出 + 结算时手里份额的兑付。
- 市场类型：按成交额看这个钱包当天主要在哪类市场交易。

异常地址（网页上的第二页）
- 提前下注：在一档不超过 1 小时的涨跌盘（比如黄金 15 分钟）开盘前 1 小时以上，主动吃单买入。
  正常交易几乎都在窗口开始前后几分钟，提前几小时扫单、还专挑这类盘的地址值得看一眼。记账时
  每个（钱包, 市场）只记一次，结算时按买入价反推"不知道结果的人赢这一单的概率"，用来算
  这么多单赢这么多次有多巧（Hoeffding 上界，偏保守）。
- 对倒成交：每笔撮合里吃单方和每个挂单方之间是一腿。记下两人在每个市场里的敞口（一对 Yes+No
  算零），一腿把敞口往回倒的那部分记成对倒，两边各记各的现金：倒回去这腿的现金 + 当初开出这部分
  敞口时的现金（价格可能很极端，0.999 对 0.001 来回倒等于挪钱，所以两头都按实价算）。两人在
  一个市场里停手一小时（按成交时间），之前的敞口就不再往回配。自己和自己成交整笔算对倒。
  对倒占自己成交额七成以上、对手也是这样（或者自成交为主）的钱包列出来，互相对倒的归成一伙。
  2026-12 的数据里有两伙各 6 个钱包，一阵一阵地铸造一对份额、几秒后合并，一天各刷 55–63 万美元
  （各自那边的成交额加起来，99% 是对倒）；做市商的成交里来回倒手的只占两三成，对手成百上千，不会列进来。
- 查地址：按需拉一个地址最近 72 小时的全部成交（/v1/orders/matches?signerAddress=），
  逐个市场算账（结算结果只认市场对象里的两边状态，不认这个钱包自己那一腿，否则只买了输的
  那边的市场会看起来"还没结算"），再看下单时刻是不是卡着固定钟点、对手是不是总是同一个，
  和每个对手来回倒手了多少、隔多久倒回去；对手自己的对倒占比取看板今天和昨天的账，用来分
  "互相对倒"和"对着做市商来回做短线"。

网页只对管理员开放：bot 在私聊里发一个 15 分钟有效的签名登录链接，点开后换成 7 天的签名
cookie；每次请求都重新核对这个人还在不在管理员名单里。

为什么盈亏不全用自己算的：做市商常常先把 1 USDT 拆成一对 Yes/No 再分别卖掉，拆分不经过
撮合、成交里看不到；bot 启动前买的持仓也看不到成本。按成交算对多数钱包够准，对这些钱包会
偏，所以排名用的是官方数，自己算的只用来挑"该刷新谁"、算胜率和分类型的盈亏。

数据量（2026-12 实测）：成交约 4 万条/小时、4 千多个钱包/小时，九成是 5 分钟的加密涨跌市场。
"""

from __future__ import annotations

import asyncio
import base64
import bisect
import contextlib
import gc
import gzip
import hashlib
import heapq
import hmac
import itertools
import json
import logging
import math
import os
import re
import sys
import threading
import time
from collections import OrderedDict, deque
from datetime import datetime, timedelta, timezone
from typing import Any, Awaitable, Callable, Deque, Dict, Iterable, List, NamedTuple, Optional, Tuple
from urllib.parse import parse_qs, quote, unquote, urlsplit
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

import httpx

LOG = logging.getLogger("predict_whale_bot.board")

WEI = 10 ** 18
MATCHES_PAGE_MAX = 150

# ---------------------------------------------------------------- 市场类型

GROUP_NAMES = {
    "crypto": "加密", "finance": "金融", "sports": "体育",
    "esports": "电竞", "politics": "政治", "other": "其它",
}
GROUP_ORDER = ("crypto", "finance", "sports", "esports", "politics", "other")
# 分类第一层标签 → 大类
_TAG_GROUPS = {
    "crypto": "crypto", "finance": "finance", "stocks": "finance", "economy": "finance",
    "sports": "sports", "esports": "esports", "politics": "politics", "elections": "politics",
}
# 涨跌系列："btc-updown-5m"、"000660-ks-updown-1d"
_SERIES_RE = re.compile(r"^(?P<sym>.+)-updown-(?P<n>\d+)(?P<u>[mhdw])$")
_SERIES_UNITS = {"m": ("分钟", 60), "h": ("小时", 3600), "d": ("天", 86400), "w": ("周", 604800)}
_SYMBOL_NAMES = {"cl": "原油", "xau": "黄金", "xag": "白银", "hsi": "恒指", "000001": "上证"}
# 系列市场的分类 slug 末尾是这一档开始的 unix 秒：btc-updown-5m-1796782800
_SLUG_TS_RE = re.compile(r"-(\d{9,11})$")
_VARIANT_SUBS = {
    "SPORTS_NBA": "NBA", "SPORTS_NFL": "NFL", "SPORTS_NHL": "NHL", "SPORTS_MLB": "MLB",
    "ESPORTS_CS2": "CS2", "ESPORTS_LOL": "LoL", "ESPORTS_DOTA2": "Dota 2",
    "ESPORTS_VALORANT": "Valorant",
}
_SPORT_NAMES = {
    "soccer": "足球", "basketball": "篮球", "hockey": "冰球", "tennis": "网球",
    "baseball": "棒球", "football": "橄榄球", "cricket": "板球", "boxing": "拳击",
    "golf": "高尔夫", "olympics": "奥运",
}


# 英文界面（Telegram 里语言切成 en 的 chat）显示类型时，把上面这些中文词换掉
_EN_WORDS = {
    "分钟": "m", "小时": "h", "天": "d", "周": "w",
    "原油": "Oil", "黄金": "Gold", "白银": "Silver", "恒指": "HSI", "上证": "SSE",
    "足球": "Soccer", "篮球": "Basketball", "冰球": "Hockey", "网球": "Tennis", "棒球": "Baseball",
    "橄榄球": "Football", "板球": "Cricket", "拳击": "Boxing", "高尔夫": "Golf", "奥运": "Olympics",
    "加密": "Crypto", "金融": "Finance", "体育": "Sports", "电竞": "Esports", "政治": "Politics", "其它": "Other",
}


def label_en(label: str) -> str:
    """'BTC 5分钟' → 'BTC 5m'，'黄金 1天' → 'Gold 1d'，'体育' → 'Sports'。"""
    for zh, en in _EN_WORDS.items():
        if zh in label:
            label = label.replace(zh, en)
    return label


def classify_tags(tags: Any) -> Optional[Tuple[str, str]]:
    """分类标签（level 1 大类 / 2 项目 / 3 联赛）→ (大类, 细分)。没有可用标签返回 None。"""
    if not isinstance(tags, list):
        return None
    by_level: Dict[int, List[str]] = {}
    for tag in tags:
        if not isinstance(tag, dict):
            continue
        name = " ".join(str(tag.get("name") or "").split())
        level = tag.get("level")
        if name and isinstance(level, int):
            by_level.setdefault(level, []).append(name)
    top = (by_level.get(1) or [""])[0]
    if not top:
        return None
    group = _TAG_GROUPS.get(top.lower(), "other")
    sub = (by_level.get(3) or by_level.get(2) or [""])[0]
    sub = _SPORT_NAMES.get(sub.lower(), sub)
    return group, sub[:40]


def classify_market(market: Dict[str, Any], tags: Any = None) -> Tuple[str, str, bool]:
    """成交里带的市场对象 →（大类, 细分, 还要不要查分类标签）。

    涨跌系列从 seriesSlug 就能看出品种和周期（BTC 5分钟），不用查；体育 / 电竞 / 其它要查
    一次分类的标签才知道联赛和大类，查到之前先按 marketVariant 粗分。"""
    variant = str(market.get("marketVariant") or "")
    series = _SERIES_RE.match(str(market.get("seriesSlug") or ""))
    if series:
        sym = series["sym"]
        unit, _ = _SERIES_UNITS[series["u"]]
        sub = f"{_SYMBOL_NAMES.get(sym, sym.upper())} {series['n']}{unit}"
        if variant == "CRYPTO_UP_DOWN":
            return "crypto", sub, False
        if variant == "UP_DOWN":
            return "finance", sub, False
        tagged = classify_tags(tags)
        return (tagged[0] if tagged else "other"), sub, tags is None
    tagged = classify_tags(tags)
    if tagged:
        return tagged[0], tagged[1], False
    need = tags is None
    if variant.startswith("ESPORTS"):
        return "esports", _VARIANT_SUBS.get(variant) or variant.partition("_")[2].title(), need
    if variant.startswith("SPORTS"):
        return "sports", _VARIANT_SUBS.get(variant, ""), need
    if variant == "CRYPTO_UP_DOWN":
        return "crypto", "", need
    if variant == "UP_DOWN":
        return "finance", "", need
    return "other", "", need


def series_window(market: Dict[str, Any]) -> Optional[Tuple[float, float]]:
    """涨跌系列市场这一档的（开始, 结束）时刻（epoch 秒），结算就在结束后一两秒。不是系列市场返回 None。"""
    series = _SERIES_RE.match(str(market.get("seriesSlug") or ""))
    stamp = _SLUG_TS_RE.search(str(market.get("categorySlug") or ""))
    if not series or not stamp:
        return None
    _, unit_sec = _SERIES_UNITS[series["u"]]
    start = float(stamp.group(1))
    return start, start + int(series["n"]) * unit_sec


def series_window_end(market: Dict[str, Any]) -> Optional[float]:
    window = series_window(market)
    return window[1] if window else None


def series_meta(
    market: Dict[str, Any],
    slug: str = "",
    *,
    now: Optional[float] = None,
) -> Optional[Dict[str, Any]]:
    """涨跌系列市场 → 上一轮 / 下一轮 / 当前轮与邻近轮次导航信息；非系列市场返回 None。"""
    cslug = str(slug or market.get("categorySlug") or "").strip()
    sslug = str(market.get("seriesSlug") or "").strip()
    stamp = _SLUG_TS_RE.search(cslug)
    if not sslug and stamp:
        cand = cslug[:stamp.start()]
        if _SERIES_RE.match(cand):
            sslug = cand
    window = series_window({"seriesSlug": sslug, "categorySlug": cslug})
    if not window or not stamp:
        return None
    w_start, w_end = window
    step = int(round(w_end - w_start))
    if step <= 0:
        return None
    prefix = cslug[:stamp.start()]
    now_ts = time.time() if now is None else float(now)
    cur_start = int(now_ts // step) * step
    start_i = int(round(w_start))
    _, sub_label, _ = classify_market({"seriesSlug": sslug, "marketVariant": market.get("marketVariant")})
    offsets = (-2, -1, 0, 1, 2, 3) if start_i == cur_start else (-2, -1, 0, 1, 2)
    rounds = [
        {"slug": f"{prefix}-{start_i + k * step}", "start": float(start_i + k * step), "end": float(start_i + (k + 1) * step)}
        for k in offsets
    ]
    return {
        "slug": sslug,
        "prefix": prefix,
        "label": sub_label or sslug,
        "step": step,
        "window_start": float(start_i),
        "window_end": float(start_i + step),
        "prev_slug": f"{prefix}-{start_i - step}",
        "next_slug": f"{prefix}-{start_i + step}",
        "current_slug": f"{prefix}-{cur_start}",
        "current_start": float(cur_start),
        "rounds": rounds,
    }


def _cat_start_ts(cat_data: Any) -> Optional[float]:
    """从分类详情里取开赛 / 开盘时刻：优先 startsAt，其次金融盘口的 tradingSession.opensAt。"""
    if not isinstance(cat_data, dict):
        return None
    ts = epoch_of(cat_data.get("startsAt"))
    if ts is not None and ts > 0:
        return ts
    sess = cat_data.get("tradingSession")
    if isinstance(sess, dict):
        ts = epoch_of(sess.get("opensAt"))
        if ts is not None and ts > 0:
            return ts
    return None


def market_live_from(
    market: Dict[str, Any],
    *,
    group: str = "",
    created: float = 0.0,
    cat_starts_at: Optional[float] = None,
) -> Optional[float]:
    """返回市场从「盘前」切入「盘中 / 开赛」的分界时刻（epoch 秒）；无固定开赛/开盘时间的市场返回 None。

    优先级：
    1. 涨跌系列（CRYPTO_UP_DOWN / UP_DOWN）：series_window 推出的窗口开盘时刻；
    2. 市场对象自带的 speedBump.liveFrom（Predict 官方切入滚球/盘中延迟的精确时刻）；
    3. 体育 / 电竞 / 金融分类的 startsAt 或 tradingSession.opensAt（排除开盘即上架、无盘前概念的长期盘口）。"""
    window = series_window(market)
    if window:
        return window[0]
    sb = market.get("speedBump")
    if isinstance(sb, dict):
        lf = epoch_of(sb.get("liveFrom"))
        if lf is not None and lf > 0:
            return lf
    if cat_starts_at is not None and cat_starts_at > 0:
        variant = str(market.get("marketVariant") or "")
        is_timed_cat = group in ("sports", "esports", "finance") or variant.startswith(("SPORTS", "ESPORTS"))
        c_ts = created if created > 0 else (epoch_of(market.get("createdAt")) or 0.0)
        if is_timed_cat and (c_ts <= 0.0 or cat_starts_at > c_ts + 300.0):
            return cat_starts_at
    return None


def market_live_kind(market: Dict[str, Any], *, group: str = "") -> str:
    """盘前/盘中分界时刻的展示标签类型：'window'（开盘）、'match'（开赛）或 'live'（盘中起点）。"""
    if series_window(market) or group == "finance":
        return "window"
    variant = str(market.get("marketVariant") or "")
    if group in ("sports", "esports") or variant.startswith(("SPORTS", "ESPORTS")):
        return "match"
    return "live"


# ---------------------------------------------------------------- 成交拆账

def num(value: Any) -> float:
    """接口里的数量 / 价格：不带小数点的整数串是 wei（÷1e18），带小数点的是普通小数。
    接口文档写的就是 wei 字符串；这里不按大小猜（1¢ 以下的价格、0.01 份以下的数量按大小猜会猜错）。"""
    if value is None or isinstance(value, bool):
        return 0.0
    if isinstance(value, int):
        return value / WEI
    if isinstance(value, float):
        return value if math.isfinite(value) else 0.0
    s = str(value).strip()
    if not s:
        return 0.0
    try:
        out = float(s) if ("." in s or "e" in s or "E" in s) else int(s) / WEI
    except (ValueError, OverflowError):
        return 0.0
    return out if math.isfinite(out) else 0.0


def epoch_of(raw: Any) -> Optional[float]:
    """'2026-12-09T02:21:24.000Z' → epoch 秒。"""
    if not raw:
        return None
    try:
        ts = datetime.fromisoformat(str(raw).strip().replace("Z", "+00:00"))
    except ValueError:
        return None
    if ts.tzinfo is None:
        ts = ts.replace(tzinfo=timezone.utc)
    return ts.timestamp()


def _token_of(part: Any) -> str:
    if not isinstance(part, dict):
        return ""
    outcome = part.get("outcome") if isinstance(part.get("outcome"), dict) else part
    return str(outcome.get("onChainId") or outcome.get("positionId") or "").strip()


# 一个参与方在这笔撮合里的成交：(钱包小写, 原写法, outcome token, 份额变化, 现金变化, 成交额)
Fill = Tuple[str, str, str, float, float, float]


def _party_fill(part: Dict[str, Any], token: str, shares: float, cash: float) -> Fill:
    buy = str(part.get("quoteType") or "").lower() in ("bid", "buy")
    fee = part.get("fee") if isinstance(part.get("fee"), dict) else {}
    fee_amount = num(fee.get("amount"))
    in_shares = str(fee.get("type") or "").upper() == "SHARES"
    # 买入的手续费扣在到手的份额上（type=SHARES），卖出的扣在到手的 USDT 上（COLLATERAL）
    d_shares = (shares if buy else -shares) - (fee_amount if in_shares else 0.0)
    d_cash = (-cash if buy else cash) - (0.0 if in_shares else fee_amount)
    signer = str(part.get("signer") or "").strip()
    return signer.lower(), signer, token, d_shares, d_cash, cash


def match_fills(ev: Dict[str, Any]) -> Optional[List[Fill]]:
    """一条撮合（一笔链上交易）拆成每个参与方各自的成交；格式不对返回 None。

    挂单方按自己的价格成交。吃单方的成交价要从挂单方反推：同一个选项就是挂单价；对家是
    另一个选项时（两边都买 = 铸造一对份额，两边都卖 = 合并换回 USDT），吃单方的价格是
    1 − 挂单价。吃单方的份额是各挂单份额之和。"""
    taker = ev.get("taker")
    makers = ev.get("makers")
    if not isinstance(taker, dict) or not isinstance(makers, list) or not makers:
        return None
    t_token = _token_of(taker)
    if not t_token:
        return None
    out: List[Fill] = []
    t_shares = 0.0
    t_cash = 0.0
    for maker in makers:
        token = _token_of(maker)
        shares = num(maker.get("amount")) if isinstance(maker, dict) else 0.0
        price = num(maker.get("price")) if isinstance(maker, dict) else -1.0
        if not token or shares <= 0 or not 0.0 <= price <= 1.0:
            return None
        out.append(_party_fill(maker, token, shares, shares * price))
        t_shares += shares
        t_cash += shares * (price if token == t_token else 1.0 - price)
    out.append(_party_fill(taker, t_token, t_shares, t_cash))
    return out


def row_key(ev: Dict[str, Any]) -> str:
    """一条撮合的去重键。settlementId 实测每条唯一；没有就退回交易哈希 + 吃单的订单哈希。"""
    sid = ev.get("settlementId")
    if sid:
        return str(sid)
    taker = ev.get("taker") if isinstance(ev.get("taker"), dict) else {}
    tx = ev.get("transactionHash") or ""
    order = taker.get("hash") or ""
    return f"{tx}:{order}" if (tx or order) else ""


# ---------------------------------------------------------------- 查地址

CLOCK_GRID_SEC = 300.0        # "整点下单"：开始下单的时刻落在整 5 分钟之后 CLOCK_SEC 秒以内
CLOCK_SEC = 15.0
BURST_GAP_SEC = 5.0           # 同一个市场里相隔不到 5 秒的吃单算一次下单（一次扫好几档）
ONE_CP_SHARE = 0.9            # 九成以上的成交都和同一个对手做
WASH_PARTNERS_SHOW = 8        # 查地址时列出对倒金额最大的几个对手


def _clean_title(market: Dict[str, Any]) -> str:
    return " ".join(str(market.get("question") or market.get("title") or "").split())[:160]


def _median(values: List[float]) -> float:
    vals = sorted(values)
    if not vals:
        return 0.0
    mid = len(vals) // 2
    return vals[mid] if len(vals) % 2 else (vals[mid - 1] + vals[mid]) / 2


def _dur_zh(sec: float) -> str:
    if sec < 90:
        return f"{max(0, round(sec))} 秒"
    if sec < 5400:
        return f"{round(sec / 60)} 分钟"
    return f"{sec / 3600:.1f} 小时"


def _short(addr: str) -> str:
    return f"{addr[:6]}…{addr[-4:]}" if len(addr) > 12 else addr


def _wash_round_trips(legs: List[Tuple[float, int, str, str, float, float]]) -> Tuple[Dict[str, List[Any]], Dict[int, float]]:
    """查地址用的对倒账，算法和 Board._wash_legs 一样，只是站在这一个钱包这边：和同一个对手在同一个市场里的
    敞口往回倒的那部分记成对倒。legs = (时间, 市场, 对手, 这个钱包这一腿的选项, 份额变化, 现金)。
    返回 对手 → [对倒金额, 倒回去几次, 每次倒回去隔了多久（先开的先平）, 市场集合]，和每个市场的对倒金额。"""
    part: Dict[str, List[Any]] = {}
    per_market: Dict[int, float] = {}
    pairs: Dict[Tuple[str, int], List[Any]] = {}     # (对手, 市场) → [敞口, 最后成交, 开仓现金, 还开着的几笔 [份额, 时间]]
    tok0: Dict[int, str] = {}
    for ts, mid, partner, token, d, cash in sorted(legs, key=lambda leg: leg[0]):
        d_exp = d if token == tok0.setdefault(mid, token) else -d
        if d_exp == 0.0:
            continue
        key = (partner, mid)
        e = pairs.get(key)
        if e is not None and ts - e[1] > WASH_PAIR_TTL_SEC:
            e = None            # 停手超过一小时：和看板一样，之前的敞口不再往回配
        if e is None:
            pairs[key] = [d_exp, ts, cash, deque([[abs(d_exp), ts]])]
            continue
        net = e[0]
        if net * d_exp < 0.0:
            back = min(abs(d_exp), abs(net))
            f_leg, f_open = back / abs(d_exp), back / abs(net)
            amount = f_leg * cash + f_open * e[2]
            e[2] -= f_open * e[2]
            lots = e[3]
            age = 0.0
            need = back
            while need > 1e-9 and lots:
                take = min(lots[0][0], need)
                age += take * (ts - lots[0][1])
                need -= take
                lots[0][0] -= take
                if lots[0][0] <= 1e-9:
                    lots.popleft()
            if amount > 0.0:
                p = part.get(partner)
                if p is None:
                    p = part[partner] = [0.0, 0, [], set()]
                p[0] += amount
                p[1] += 1
                p[2].append(age / back)
                p[3].add(mid)
                per_market[mid] = per_market.get(mid, 0.0) + amount
            if f_leg < 1.0:     # 倒过了头：多出来的部分反方向重新开
                e[2] += (1.0 - f_leg) * cash
                lots.append([abs(d_exp) - back, ts])
        else:
            e[2] += cash
            e[3].append([abs(d_exp), ts])
        net += d_exp
        if abs(net) < 1e-6:
            del pairs[key]
        else:
            e[0] = net
            if ts > e[1]:
                e[1] = ts
    return part, per_market


def wash_flag(w: Dict[str, Any]) -> Optional[Dict[str, str]]:
    """查地址的对倒结论。w = WalletProfile.result 返回的 "wash"。对手带上看板记的账（partners[i]["board"]，
    对手自己的成交里对倒占多少）以后，才分得清"互相对倒"和"对着做市商来回做短线"。"""
    if w["total"] < WASH_MIN_VOL or w["share"] < WASH_SHARE:
        return None
    parts = []
    if w["pairs"] > 0:
        parts.append(f"和 {w['partner_count']} 个对手在同一个市场里买进又卖回给同一个人 {w['trips']:,} 次，"
                     f"中位 {_dur_zh(w['cycle_sec'] or 0)}就倒回去")
    if w["self"] > 0:
        parts.append(f"自己和自己成交 ${w['self']:,.0f}")
    detail = f"${w['total']:,.0f}（占成交额 {w['share'] * 100:.0f}%）是对倒：" + "；".join(parts)
    if w["self"] >= 0.5 * w["total"]:
        return {"code": "wash", "title": "对倒成交", "detail": detail}
    known = [p for p in w["partners"] if p["wash"] >= WASH_EDGE_MIN and p.get("board")]
    heavy = [p for p in known if p["board"]["share"] >= WASH_SHARE]
    if heavy:
        p = heavy[0]
        return {"code": "wash", "title": "对倒成交",
                "detail": detail + f"。对手 {_short(p['addr'])} 自己的成交里也有 {p['board']['share'] * 100:.0f}% 是对倒"
                                   "（看板今天和昨天的账），是互相倒手"}
    if known:
        p = known[0]
        return {"code": "wash_mm", "title": "来回倒手",
                "detail": detail + f"。不过主要对手 {_short(p['addr'])} 自己的成交里对倒只占 {p['board']['share'] * 100:.0f}%"
                                   "（看板今天和昨天的账），更像是对着做市商来回做短线，不一定是对倒"}
    return {"code": "wash_maybe", "title": "疑似对倒",
            "detail": detail + "。看板上没有对手今天和昨天的账，分不清是互相对倒还是对着做市商来回做短线"}


def _went_short(steps: List[Tuple[float, str, float]]) -> bool:
    """按时间先后累计份额（成交时间只精确到秒，同一秒的合在一起看），有没有哪一刻卖出的比看得到的买进多。"""
    net: Dict[str, float] = {}
    steps = sorted(steps, key=lambda x: x[0])
    for i, (ts, token, d) in enumerate(steps):
        net[token] = net.get(token, 0.0) + d
        if (i + 1 == len(steps) or steps[i + 1][0] != ts) and min(net.values()) < -0.01:
            return True
    return False


class WalletProfile:
    """一个钱包最近的成交（/v1/orders/matches?signerAddress= 的原始记录）→ 逐个市场的账和异常特征。
    先 add 记账，再 result 出结果；中间可以看 need、补查更早的成交再 add，每笔成交只解析一次。

    结算结果直接用成交记录里各选项的状态（WON / LOST）：拉的时候已经结算的市场才有。

    窗口之前就有的仓位，只看窗口里的成交会把盈亏算反（0.40 买的在窗口里 0.90 卖掉，该方赢了：现金 +0.90、
    份额 -1，算出来是亏）。所以早于窗口建的市场要把更早的买卖补回来（add(earlier=True)）；补不到、又看得出
    卖出的比买进的多的，成本不知道，标 partial，不算盈亏和胜负。历史全的市场里卖得多是拆分了份额再卖的，
    公式本来就对，照算。"""

    def __init__(self, wallet: str) -> None:
        self.wallet = wallet.lower()
        self.markets: Dict[int, Dict[str, Any]] = {}
        self.counter: Dict[str, float] = {}
        self.counter_disp: Dict[str, str] = {}
        self.taker_fills: List[Tuple[int, float]] = []
        self.wash_legs: List[Tuple[float, int, str, str, float, float]] = []
        self.wash_disp: Dict[str, str] = {}
        self.self_wash = self.vol = self.taker_vol = 0.0
        self.n = 0
        self.seen: "set[str]" = set()
        self.first_ts: Optional[float] = None
        self.last_ts: Optional[float] = None

    @staticmethod
    def _leg(x: Dict[str, Any], ts: float, fill: Fill, is_taker: bool) -> None:
        """一腿记进这个市场的账：现金、份额、买入均价、提前多久。"""
        _, _, token, d_shares, d_cash, v = fill
        x["cash"] += d_cash
        x["shares"][token] = x["shares"].get(token, 0.0) + d_shares
        x["steps"].append((ts, token, d_shares))
        if d_shares > 0:
            b = x["buy"].setdefault(token, [0.0, 0.0])
            b[0] += d_shares
            b[1] += v
            if is_taker and x["window"]:
                lead = x["window"][0] - ts
                x["lead"] = lead if x["lead"] is None else max(x["lead"], lead)

    def _incomplete(self, known_from: float, full: Iterable[int]) -> List[Tuple[bool, float, int]]:
        """已结算、但 known_from 之前可能还有没看到的买卖的市场：(看得出缺成本, 成交额, 市场)。"""
        full = set(full)
        return [(_went_short(x["steps"]), x["vol"], mid) for mid, x in self.markets.items()
                if x["created"] < known_from and mid not in full and "WON" in x["status"].values()]

    def need(self, known_from: float) -> List[int]:
        """该去补查的市场：看得出缺成本的在前，成交额大的在前。"""
        return [mid for short, vol, mid in sorted(self._incomplete(known_from, ()), reverse=True)]

    def add(self, rows: Iterable[Dict[str, Any]], earlier: bool = False) -> None:
        """记账。earlier：窗口之前的成交，只用来补已有市场的成本，不算进笔数、成交额、下单节奏和对倒。"""
        wallet, markets, seen = self.wallet, self.markets, self.seen
        counter, counter_disp = self.counter, self.counter_disp
        taker_fills, wash_legs, wash_disp = self.taker_fills, self.wash_legs, self.wash_disp
        for ev in rows:
            if not isinstance(ev, dict):
                continue
            key = row_key(ev)
            if key:
                if key in seen:
                    continue
                seen.add(key)
            ts = epoch_of(ev.get("executedAt"))
            market = ev.get("market") if isinstance(ev.get("market"), dict) else None
            fills = match_fills(ev)
            if ts is None or market is None or market.get("id") is None or fills is None:
                continue
            mine = [i for i, f in enumerate(fills) if f[0] == wallet]
            if not mine:
                continue
            mid = int(market["id"])
            x = markets.get(mid)
            if earlier:
                if x is not None:
                    for i in mine:
                        self._leg(x, ts, fills[i], i == len(fills) - 1)
                continue
            self.n += 1
            self.first_ts = ts if self.first_ts is None else min(self.first_ts, ts)
            self.last_ts = ts if self.last_ts is None else max(self.last_ts, ts)
            if x is None:
                group, sub, _ = classify_market(market)
                x = markets[mid] = {
                    "title": _clean_title(market), "slug": str(market.get("categorySlug") or ""),
                    "window": series_window(market), "group": group, "sub": sub or GROUP_NAMES.get(group, "其它"),
                    "cash": 0.0, "shares": {}, "names": {}, "status": {}, "vol": 0.0, "first": ts, "last": ts,
                    "buy": {}, "lead": None, "taker": 0, "maker": 0, "self": 0.0, "steps": [],
                    "created": epoch_of(market.get("createdAt")) or 0.0,
                }
            # 结算状态只认市场对象里的（两个选项都有）。不能拿这个钱包自己那一腿的状态凑：只买了输的那边的
            # 市场会看不到"WON"，被当成没结算，名单里就只剩赢的了
            outcomes = [o for o in (market.get("outcomes") or []) if isinstance(o, dict) and _token_of(o)]
            if outcomes and all(o.get("status") for o in outcomes):
                x["status"] = {_token_of(o): str(o["status"]).upper() for o in outcomes}
            for o in outcomes:
                x["names"][_token_of(o)] = str(o.get("name") or "")
            x["first"], x["last"] = min(x["first"], ts), max(x["last"], ts)
            makers = ev.get("makers") if isinstance(ev.get("makers"), list) else []
            taker = ev.get("taker") if isinstance(ev.get("taker"), dict) else {}
            parts = [*makers, taker]            # 和 match_fills 的顺序一样：挂单方…，吃单方
            taker_at = len(fills) - 1
            for i in mine:
                token, v = fills[i][2], fills[i][5]
                outcome = parts[i].get("outcome") if isinstance(parts[i].get("outcome"), dict) else {}
                if outcome.get("name") and token not in x["names"]:
                    x["names"][token] = str(outcome["name"])
                self._leg(x, ts, fills[i], i == taker_at)
                x["vol"] += v
                self.vol += v
                if i == taker_at:
                    x["taker"] += 1
                    self.taker_vol += v
                    taker_fills.append((mid, ts))
                    for mk in makers:
                        other = str(mk.get("signer") or "")
                        if other and other.lower() != wallet:
                            counter[other.lower()] = counter.get(other.lower(), 0.0) + num(mk.get("amount")) * num(mk.get("price"))
                            counter_disp[other.lower()] = other
                else:
                    x["maker"] += 1
                    other = str(taker.get("signer") or "")
                    if other and other.lower() != wallet:
                        counter[other.lower()] = counter.get(other.lower(), 0.0) + v
                        counter_disp[other.lower()] = other
            # 对倒的腿：吃单方和每个挂单方之间，只看和这个钱包有关的（同 Board._wash_legs）
            t_wallet, t_disp, t_token, t_d, _, _ = fills[taker_at]
            if taker_at >= 1 and t_wallet and t_token:
                for j in range(taker_at):
                    mk_wallet, mk_disp, mk_token, mk_d, _, mk_vol = fills[j]
                    shares = abs(mk_d)
                    if shares <= 0.0 or not mk_wallet or wallet not in (mk_wallet, t_wallet):
                        continue
                    t_cash = mk_vol if mk_token == t_token else max(0.0, shares - mk_vol)
                    if mk_wallet == t_wallet:
                        self.self_wash += t_cash + mk_vol
                        x["self"] += t_cash + mk_vol
                    elif mk_wallet == wallet:
                        wash_legs.append((ts, mid, t_wallet, mk_token, mk_d, mk_vol))
                        wash_disp[t_wallet] = t_disp
                    else:
                        wash_legs.append((ts, mid, mk_wallet, t_token, shares if t_d > 0 else -shares, t_cash))
                        wash_disp[mk_wallet] = mk_disp

    def result(self, known_from: float = 0.0, full: Iterable[int] = ()) -> Dict[str, Any]:
        """known_from：从这个时刻起的成交是全的（0 = 历史是全的）；full：单独把历史查全了的市场。"""
        markets, counter, counter_disp = self.markets, self.counter, self.counter_disp
        taker_fills, wash_legs, wash_disp = self.taker_fills, self.wash_legs, self.wash_disp
        n, vol, taker_vol, self_wash = self.n, self.vol, self.taker_vol, self.self_wash
        first_ts, last_ts = self.first_ts, self.last_ts
        w_part, w_market = _wash_round_trips(wash_legs)
        pair_wash = sum((p[0] for p in w_part.values()), 0.0)
        wash_total = pair_wash + self_wash
        cycles = [c for p in w_part.values() for c in p[2]]
        wash = {
            "total": round(wash_total, 2), "share": round(min(1.0, wash_total / vol), 4) if vol > 0 else 0.0,
            "self": round(self_wash, 2), "pairs": round(pair_wash, 2), "trips": sum(p[1] for p in w_part.values()),
            "cycle_sec": round(_median(cycles)) if cycles else None, "partner_count": len(w_part),
            "rules": {"share": WASH_SHARE, "min_vol": WASH_MIN_VOL},
            "markets": sum(1 for mid, x in markets.items() if w_market.get(mid, 0.0) + x["self"] > 0.0),
            "partners": [{"addr": wash_disp.get(q, q), "wash": round(p[0], 2), "trips": p[1], "cycle_sec": round(_median(p[2])),
                          "markets": len(p[3]), "share": round(p[0] / pair_wash, 4) if pair_wash > 0 else 0.0}
                         for q, p in sorted(w_part.items(), key=lambda kv: -kv[1][0])[:WASH_PARTNERS_SHOW]],
        }

        # 逐个市场结账
        windows: List[Dict[str, Any]] = []
        wins = losses = 0
        unknown = {mid for short, _, mid in self._incomplete(known_from, full) if short}
        pnl = 0.0
        early_leads: List[float] = []
        e_n = e_rn = e_rw = 0
        e_pnl = e_p = e_cost = e_sh = 0.0
        series_vol: Dict[str, float] = {}
        for mid, x in markets.items():
            series_vol[x["sub"]] = series_vol.get(x["sub"], 0.0) + x["vol"]
            won = [t for t, st in x["status"].items() if st == "WON"]
            result: Optional[float] = None
            if won and mid not in unknown:
                share = 1.0 / len(won)
                result = x["cash"] + sum(q * (share if t in won else 0.0) for t, q in x["shares"].items())
                if result > RESULT_FLAT:
                    wins += 1
                elif result < -RESULT_FLAT:
                    losses += 1
                pnl += result
            w = x["window"]
            early = (w is not None and x["lead"] is not None and x["lead"] >= EARLY_LEAD_SEC
                     and w[1] - w[0] <= EARLY_MAX_WINDOW_SEC)
            if early:
                e_n += 1
                early_leads.append(x["lead"])
                for b in x["buy"].values():
                    e_sh += b[0]
                    e_cost += b[1]
                if result is not None:
                    tokens = set(x["status"]) | set(x["shares"]) | set(x["names"])
                    p_win = null_win_prob(x["cash"], x["shares"], sorted(tokens))
                    if p_win is not None:
                        e_rn += 1
                        e_p += p_win
                        e_pnl += result
                        if result > RESULT_FLAT:
                            e_rw += 1
            held = [x["names"].get(t) or "?" for t, q in x["shares"].items() if q > 0.01]
            buys = [b for b in x["buy"].values() if b[0] > 0]
            windows.append({
                "mid": mid, "title": x["title"], "slug": x["slug"], "s": x["sub"], "g": x["group"],
                "start": w[0] if w else None, "end": w[1] if w else None,
                "lead": round(x["lead"]) if x["lead"] is not None else None, "early": early,
                "first": x["first"], "last": x["last"], "held": held,
                "avg_buy": round(sum(b[1] for b in buys) / sum(b[0] for b in buys), 4) if buys else None,
                "vol": round(x["vol"], 2), "status": "WON" if result is not None and result > RESULT_FLAT else
                ("LOST" if result is not None and result < -RESULT_FLAT else ("FLAT" if result is not None else None)),
                "pnl": None if result is None else round(result, 2), "partial": mid in unknown,
                "role": "taker" if not x["maker"] else ("maker" if not x["taker"] else "both"),
                "wash": round(w_market.get(mid, 0.0) + x["self"], 2),
            })
        windows.sort(key=lambda r: -r["first"])

        # 下单节奏：同一个市场里相隔不到 BURST_GAP_SEC 的吃单算一次下单，看开始的时刻
        bursts = clock = 0
        last_fill: Dict[int, float] = {}
        for mid, ts in sorted(taker_fills, key=lambda t: t[1]):
            prev = last_fill.get(mid)
            if prev is None or ts - prev > BURST_GAP_SEC:
                bursts += 1
                if ts % CLOCK_GRID_SEC <= CLOCK_SEC:
                    clock += 1
            last_fill[mid] = ts

        flags: List[Dict[str, str]] = []
        luck = binom_tail(e_rn, e_p / e_rn, e_rw) if e_rn else 1.0
        if e_n >= EARLY_MIN_WINDOWS:
            detail = (f"{e_n} 个短涨跌盘在开盘前就主动买进（中位提前 {_median(early_leads) / 3600:.1f} 小时）"
                      f"；已结算 {e_rn} 个，赢 {e_rw} 个，估算盈亏 {'+' if e_pnl >= 0 else '-'}${abs(e_pnl):,.0f}")
            if e_rn and luck <= LUCK_FLAG:
                detail += f"；按买入价算预期只赢 {e_p:.1f} 个，这么走运的概率不到 {_odds(luck)}"
            flags.append({"code": "early", "title": "提前下注", "detail": detail})
        if bursts >= 5 and clock / bursts >= 0.8:
            flags.append({"code": "clock", "title": "定时下单",
                          "detail": f"{bursts} 次主动下单里 {clock} 次在整 5 分钟后 {CLOCK_SEC:.0f} 秒内开始（多半是程序）"})
        w_flag = wash_flag(wash)
        if w_flag:
            flags.append(w_flag)
        top_cp = max(counter.items(), key=lambda kv: kv[1]) if counter else None
        cp_total = sum(counter.values())
        one_cp = None
        if top_cp and cp_total > 0:
            one_cp = {"addr": counter_disp.get(top_cp[0], top_cp[0]), "share": round(top_cp[1] / cp_total, 4),
                      "vol": round(top_cp[1], 2)}
            if n >= 10 and one_cp["share"] >= ONE_CP_SHARE:
                flags.append({"code": "one_cp", "title": "几乎只和一个对手成交",
                              "detail": f"{one_cp['share'] * 100:.0f}% 的成交对手是同一个钱包"
                                        "（远期窗口里常常只有一家做市商挂单，单看这一条不说明问题）"})
        top_series = sorted(series_vol.items(), key=lambda kv: -kv[1])[:4]
        return {
            "n": n, "from": first_ts, "to": last_ts, "vol": round(vol, 2),
            "taker_share": round(taker_vol / vol, 4) if vol > 0 else 0.0,
            "markets": len(markets), "wins": wins, "losses": losses, "pnl": round(pnl, 2),
            "partial": len(unknown),
            "early": {"n": e_n, "settled": e_rn, "wins": e_rw, "pnl": round(e_pnl, 2), "expected": round(e_p, 2),
                      "luck": luck, "median_lead": round(_median(early_leads)),
                      "avg_price": round(e_cost / e_sh, 4) if e_sh > 0 else None},
            "bursts": bursts, "clock": clock, "counterparty": one_cp,
            "series": [{"s": k, "vol": round(v, 2), "share": round(v / vol, 4) if vol > 0 else 0.0} for k, v in top_series],
            "flags": flags, "windows": windows[:80], "wash": wash,
        }


def _back_to(created: List[float], known: float, per_sec: float) -> Optional[float]:
    """补窗口之前的买卖，整段往前翻到哪个时刻最省请求（None = 直接一个市场查一次更省）。
    created 是要补的市场的创建时间：翻到那时就补齐了；翻得越早补齐的越多，但按这个钱包的成交密度，页数也越多。"""
    created = sorted(created, reverse=True)
    cost, back = min((1 + per_sec * (known - t) / MATCHES_PAGE_MAX + len(created) - 1 - i, t) for i, t in enumerate(created))
    return back if cost < len(created) else None


def profile_matches(wallet: str, rows: Iterable[Dict[str, Any]]) -> Dict[str, Any]:
    prof = WalletProfile(wallet)
    prof.add(rows)
    return prof.result()


def _odds(p: float) -> str:
    """0.0004 → '万分之四'这种说法不好懂，统一说成"1/2,500"。"""
    if p <= 0:
        return "1/10^12"
    inv = 1.0 / p
    if inv >= 1e12:
        return "1/10^12"
    return f"1/{inv:,.0f}"


# ---------------------------------------------------------------- 日子

class DayClock:
    """按显示时区切日子。日期用 'YYYY-MM-DD' 字符串。"""

    def __init__(self, tz_name: str) -> None:
        try:
            self.tz = ZoneInfo(tz_name) if tz_name and tz_name.upper() != "UTC" else timezone.utc
            self.tz_name = tz_name if self.tz is not timezone.utc else "UTC"
        except (ZoneInfoNotFoundError, ValueError):
            LOG.warning("[board] DISPLAY_TZ=%r 无法解析，榜单按 UTC 切日子", tz_name)
            self.tz, self.tz_name = timezone.utc, "UTC"
        self._cache: Dict[int, str] = {}

    def day(self, ts: float) -> str:
        # 现实里的时区偏移都是 15 分钟的整数倍，同一个 15 分钟段里日期不会变
        bucket = int(ts // 900)
        hit = self._cache.get(bucket)
        if hit is None:
            if len(self._cache) > 20000:
                self._cache.clear()
            hit = datetime.fromtimestamp(bucket * 900, self.tz).strftime("%Y-%m-%d")
            self._cache[bucket] = hit
        return hit

    def midnight(self, day: str) -> float:
        d = datetime.strptime(day, "%Y-%m-%d")
        return d.replace(tzinfo=self.tz).timestamp()

    @staticmethod
    def shift(day: str, days: int) -> str:
        return (datetime.strptime(day, "%Y-%m-%d") + timedelta(days=days)).strftime("%Y-%m-%d")

    def local(self, ts: float) -> datetime:
        return datetime.fromtimestamp(ts, self.tz)


# ---------------------------------------------------------------- 市场持有者分析

_MARKET_SLUG_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,200}$")
_MARKET_ID_RE = re.compile(r"^\d{1,12}$")
_PREDICT_URL_RE = re.compile(r"(?:https?://)?(?:[A-Za-z0-9-]+\.)*predict\.fun/[^\s<>\"'\]\）\】\)，。]+", re.I)


def parse_market_input(raw: str) -> Optional[Tuple[str, str, Optional[int]]]:
    """解析用户输入的市场链接 / slug / 数字市场 ID → ('slug'|'id', 值, 可选 market_id)。

    只接受 predict.fun（及其子域）的链接，不接受任意外部网址；兼容从 Telegram/分享文案里连文字一起粘贴。"""
    s = (raw or "").strip()
    if not s:
        return None
    low = s.lower()
    url_cand = ""
    if "://" in s or low.startswith(("predict.fun/", "www.predict.fun/")):
        # 若整段里夹了其它文字（比如从 Telegram 转发复制的标题 + 链接），抽出 predict.fun 链接
        m = _PREDICT_URL_RE.search(s)
        url_cand = m.group(0) if (m and any(ch.isspace() for ch in s)) else s
    else:
        m = _PREDICT_URL_RE.search(s)
        if m:
            url_cand = m.group(0)
    if url_cand:
        url_cand = url_cand.rstrip(".,;:!?)】）】\"'")
        url = url_cand if "://" in url_cand else "https://" + url_cand
        try:
            parts = urlsplit(url)
        except ValueError:
            return None
        host = (parts.hostname or "").lower()
        if parts.scheme not in ("http", "https") or (host != "predict.fun" and not host.endswith(".predict.fun")):
            return None
        segs = [unquote(seg).strip() for seg in parts.path.split("/") if seg]
        slug = ""
        for i, seg in enumerate(segs):
            if seg.lower() in ("market", "markets", "event", "events") and i + 1 < len(segs):
                slug = segs[i + 1]
                break
        if not slug or not _MARKET_SLUG_RE.fullmatch(slug):
            return None
        qs = parse_qs(parts.query, keep_blank_values=False)
        opt_mid: Optional[int] = None
        for k in ("marketId", "market_id", "mid", "market"):
            val = (qs.get(k) or [""])[0].strip()
            if _MARKET_ID_RE.fullmatch(val) and int(val) > 0:
                opt_mid = int(val)
                break
        return "slug", slug, opt_mid
    if "/" in s or any(ch.isspace() for ch in s):
        return None
    bare = s.lstrip("#")
    if _MARKET_ID_RE.fullmatch(bare) and int(bare) > 0:
        return "id", bare, int(bare)
    if _MARKET_SLUG_RE.fullmatch(s):
        return "slug", s, None
    return None


def _plain_float(value: Any) -> Optional[float]:
    """普通十进制美元/价格字段（如 valueUsd / pnlUsd / averageBuyPriceUsd，不是 wei）。"""
    if value is None or isinstance(value, bool):
        return None
    if isinstance(value, (int, float)):
        out = float(value)
        return out if math.isfinite(out) else None
    s = str(value).strip().replace(",", "")
    if s.startswith("$"):
        s = s[1:]
    if not s:
        return None
    try:
        out = float(s)
    except (ValueError, OverflowError):
        return None
    return out if math.isfinite(out) else None


def _first_float(*values: Any) -> Optional[float]:
    for v in values:
        f = _plain_float(v)
        if f is not None:
            return f
    return None


# Predict.fun 体育赛事把让分盘/大小球/半场/角球/精确比分等拆成带 parentSlug 的子分类，
# 命名遵循 {parent_slug}-{suffix}；解析任意主分类或子分类时自动合并展示。
_SPORTS_CHILD_SUFFIXES: Tuple[str, ...] = (
    "-more-markets",
    "-halftime-result",
    "-second-half-result",
    "-first-to-score",
    "-total-corners",
    "-exact-score",
    "-player-props",
)

# MarketType -> (分组 key, 中文分组名, 排序权重)
_MARKET_TYPE_GROUPS: Dict[str, Tuple[str, str, int]] = {
    "SPORTS_MONEYLINE": ("moneyline", "胜负盘", 10),
    "SPORTS_SPREADS": ("spreads", "让分盘", 20),
    "SPORTS_SPREAD": ("spreads", "让分盘", 20),
    "SPORTS_MAP_HANDICAP": ("spreads", "地图让分", 20),
    "SPORTS_ROUND_HANDICAP": ("spreads", "回合让分", 20),
    "SPORTS_CHILD_MONEYLINE": ("games", "单局胜负", 25),
    "SPORTS_TOTALS": ("totals", "总进球 / 总分", 30),
    "SPORTS_ROUND_TOTALS": ("totals", "总回合数", 30),
    "SPORTS_TEAM_TOTALS": ("team_totals", "球队总分", 35),
    "SPORTS_BOTH_TEAMS_TO_SCORE": ("btts", "双方均进球", 40),
    "SPORTS_HALFTIME_RESULT": ("halftime", "半场结果", 50),
    "SPORTS_HALF": ("halftime", "半场结果", 50),
    "SPORTS_FIRST_HALF_TOTALS": ("halftime", "半场盘口", 50),
    "SPORTS_FIRST_HALF_TEAM_TOTALS": ("halftime", "半场盘口", 50),
    "SPORTS_BOTH_TEAMS_TO_SCORE_FIRST_HALF": ("halftime", "半场盘口", 50),
    "SPORTS_SECOND_HALF_RESULT": ("second_half", "下半场", 55),
    "SPORTS_SECOND_HALF_TOTALS": ("second_half", "下半场", 55),
    "SPORTS_SECOND_HALF_TEAM_TOTALS": ("second_half", "下半场", 55),
    "SPORTS_BOTH_TEAMS_TO_SCORE_SECOND_HALF": ("second_half", "下半场", 55),
    "SPORTS_FIRST_TO_SCORE": ("first_score", "首先进球", 60),
    "SPORTS_FIRST_BLOOD_GAME": ("props", "单局事件", 65),
    "SPORTS_KILL_OVER_UNDER_GAME": ("props", "击杀大小", 66),
    "SPORTS_TOTAL_CORNERS": ("corners", "角球", 70),
    "SPORTS_TEAM_TOTAL_CORNERS": ("corners", "角球", 70),
    "SPORTS_CORNERS_ODD_EVEN": ("corners", "角球", 70),
    "SPORTS_FIRST_HALF_TOTAL_CORNERS": ("corners", "角球", 70),
    "SPORTS_SECOND_HALF_TOTAL_CORNERS": ("corners", "角球", 70),
    "SPORTS_FIRST_CORNER": ("corners", "角球", 70),
    "SPORTS_TEAM_TO_ADVANCE": ("special", "晋级 / 加时", 75),
    "SPORTS_EXTRA_TIME": ("special", "晋级 / 加时", 75),
    "SPORTS_PENALTY_SHOOTOUT": ("special", "晋级 / 加时", 75),
    "SPORTS_RACE_TO_POINTS": ("special", "赛程特殊", 76),
    "SPORTS_ODD_EVEN": ("special", "单双", 77),
    "SPORTS_EXACT_SCORE": ("exact_score", "精确比分", 80),
    "SPORTS_PLAYER_GOALS": ("players", "球员数据", 85),
    "SPORTS_PLAYER_ASSISTS": ("players", "球员数据", 85),
    "SPORTS_PLAYER_GOALS_PLUS_ASSISTS": ("players", "球员数据", 85),
    "SPORTS_PLAYER_SHOTS": ("players", "球员数据", 85),
    "SPORTS_PLAYER_SHOTS_ON_TARGET": ("players", "球员数据", 85),
    "SPORTS_PLAYER_GOALKEEPER_SAVES": ("players", "球员数据", 85),
    "SPORTS_ANYTIME_TOUCHDOWNS": ("players", "球员数据", 85),
}

_VARIANT_GROUPS: Dict[str, Tuple[str, str, int]] = {
    "SPORTS_HALFTIME_RESULT": ("halftime", "半场结果", 50),
    "SPORTS_SECOND_HALF_RESULT": ("second_half", "下半场", 55),
    "SPORTS_FIRST_TO_SCORE": ("first_score", "首先进球", 60),
    "SPORTS_TOTAL_CORNERS": ("corners", "角球", 70),
    "SPORTS_EXACT_SCORE": ("exact_score", "精确比分", 80),
    "SPORTS_PROPS": ("props", "更多盘口", 90),
}

_SUFFIX_GROUPS: Dict[str, Tuple[str, str, int]] = {
    "-halftime-result": ("halftime", "半场结果", 50),
    "-second-half-result": ("second_half", "下半场", 55),
    "-first-to-score": ("first_score", "首先进球", 60),
    "-total-corners": ("corners", "角球", 70),
    "-exact-score": ("exact_score", "精确比分", 80),
    "-player-props": ("players", "球员数据", 85),
    "-more-markets": ("props", "更多盘口", 90),
}

_SPREAD_TYPES = frozenset(("SPORTS_SPREADS", "SPORTS_SPREAD", "SPORTS_MAP_HANDICAP", "SPORTS_ROUND_HANDICAP"))


def _is_sports_fixture_cat(cat: Optional[Dict[str, Any]]) -> bool:
    """判断分类是否为体育/电竞单场赛事（可能挂载让分、大小球、角球等关联子分类）。"""
    if not isinstance(cat, dict):
        return False
    if str(cat.get("parentSlug") or "").strip():
        return True
    var = str(cat.get("marketVariant") or "").upper()
    if var.startswith(("SPORTS_", "ESPORTS_")):
        return True
    vd = cat.get("variantDetails")
    if isinstance(vd, dict) and isinstance(vd.get("sports"), dict):
        return True
    if isinstance(cat.get("teams"), list) and cat["teams"]:
        return True
    slug = str(cat.get("slug") or "").strip().lower()
    return any(slug.endswith(suf) for suf in _SPORTS_CHILD_SUFFIXES)


def _parent_slug_of_cat(cat: Dict[str, Any]) -> str:
    """提取赛事主分类 slug：优先 parentSlug，否则剥离已知子分类后缀。"""
    ps = str(cat.get("parentSlug") or "").strip()
    if ps:
        return ps
    slug = str(cat.get("slug") or "").strip()
    low = slug.lower()
    for suf in _SPORTS_CHILD_SUFFIXES:
        if low.endswith(suf) and len(slug) > len(suf):
            return slug[:-len(suf)]
    return slug


def _sports_line(item: Dict[str, Any]) -> Optional[float]:
    vd = item.get("variantDetails")
    if isinstance(vd, dict) and isinstance(vd.get("sports"), dict):
        return _plain_float(vd["sports"].get("line"))
    return None


def _sub_market_group(item: Dict[str, Any], cat_variant: str = "", cat_slug: str = "") -> Tuple[str, str, int]:
    """返回子市场所属盘口分组 (key, 中文标签, 排序权重)；非体育盘口返回 ('', '', 100)。"""
    mt = str(item.get("marketType") or "").upper()
    if mt in _MARKET_TYPE_GROUPS:
        return _MARKET_TYPE_GROUPS[mt]
    cv = str(cat_variant or item.get("marketVariant") or "").upper()
    if cv in _VARIANT_GROUPS:
        return _VARIANT_GROUPS[cv]
    low_slug = str(cat_slug or item.get("categorySlug") or "").lower()
    for suf, info in _SUFFIX_GROUPS.items():
        if low_slug.endswith(suf):
            return info
    if cv.startswith(("SPORTS_", "ESPORTS_")):
        return ("moneyline", "胜负盘", 10)
    return ("", "", 100)


def _clean_sub_title(title: str, group_key: str) -> str:
    s = " ".join(title.split())
    if group_key == "corners":
        s = re.sub(r"^Total\s+Corners\s*:\s*", "", s, flags=re.I)
    elif group_key == "spreads":
        s = re.sub(r"^Spread\s*:\s*", "", s, flags=re.I)
    return s[:120] or title[:120]


_SIGNED_NUM_RE = re.compile(r"[+-]\s*\d+(?:\.\d+)?")


def _format_spread_outcomes(mkt: Dict[str, Any], outcomes: List[Dict[str, Any]]) -> None:
    """让分盘接口的选项名常只有队名缩写（如 FIO / BOL），补上 -1.5 / +1.5 方便一眼分辨哪边让球。"""
    mt = str(mkt.get("marketType") or "").upper()
    if mt not in _SPREAD_TYPES or len(outcomes) != 2:
        return
    line = _sports_line(mkt)
    if line is None or line == 0:
        return
    a_tag = f"{line:+g}"
    b_tag = f"{-line:+g}"
    n0 = outcomes[0]["name"]
    n1 = outcomes[1]["name"]
    if not _SIGNED_NUM_RE.search(n0):
        outcomes[0]["name"] = f"{n0} {a_tag}"[:80]
    if not _SIGNED_NUM_RE.search(n1):
        outcomes[1]["name"] = f"{n1} {b_tag}"[:80]


def _sort_sub_markets(sub_markets: List[Dict[str, Any]], team_groups: List[List[str]]) -> List[Dict[str, Any]]:
    """按官方盘口顺序整理子市场：大组顺序 -> 让分按主队(深到浅)+客队(浅到深) -> 大小球/角球按盘口升序。"""
    team_rank: Dict[str, int] = {}
    for idx, aliases in enumerate(team_groups):
        for a in aliases:
            k = a.strip().lower()
            if k and k not in team_rank:
                team_rank[k] = idx

    def _key(pair: Tuple[int, Dict[str, Any]]) -> Tuple[Any, ...]:
        orig_idx, sm = pair
        g_ord = int(sm.get("group_order") or 100)
        gk = sm.get("group") or ""
        line = sm.get("line")
        if gk == "spreads" and isinstance(line, (int, float)):
            outs = sm.get("outcomes") or []
            t0 = str(outs[0] if outs else "").strip().lower()
            t_idx = team_rank.get(t0)
            if t_idx is None:
                # 退化按标题匹配队名顺序
                low_t = str(sm.get("title") or "").lower()
                for tk, ti in team_rank.items():
                    if tk and tk in low_t:
                        t_idx = ti
                        break
            if t_idx is None:
                t_idx = 0 if orig_idx % 2 == 0 else 1
            # 主队从 -5.5 到 -1.5（line 升序），客队从 -1.5 到 -5.5（-line 升序），与官方横向条一致
            line_key = float(line) if t_idx == 0 else -float(line)
            return (g_ord, t_idx, line_key, orig_idx)
        if gk in ("totals", "corners", "team_totals") and isinstance(line, (int, float)):
            return (g_ord, 0, float(line), orig_idx)
        return (g_ord, 0, 0.0, orig_idx)

    return [sm for _, sm in sorted(enumerate(sub_markets), key=_key)]


MARKET_DEFAULT_METRICS: Tuple[str, ...] = ("all", "1d", "7d")
MARKET_MAX_METRICS = 6
_METRIC_H_RE = re.compile(r"^(\d+)h$")
_METRIC_D_RE = re.compile(r"^(\d+)d$")


def parse_pnl_metrics(raw: Any) -> List[str]:
    """解析自定义盈亏统计周期列表（支持 all / 1d / 1h..24h / 2d..3650d），去重且最多 6 项。"""
    if raw is None:
        return list(MARKET_DEFAULT_METRICS)
    if isinstance(raw, str):
        tokens = [x.strip().lower() for x in raw.split(",") if x.strip()]
    elif isinstance(raw, (list, tuple)):
        tokens = [str(x).strip().lower() for x in raw if str(x).strip()]
    else:
        return list(MARKET_DEFAULT_METRICS)
    out: List[str] = []
    seen: "set[str]" = set()
    for tok in tokens:
        norm = ""
        if tok == "all":
            norm = "all"
        elif tok == "1d":
            norm = "1d"
        else:
            mh = _METRIC_H_RE.fullmatch(tok)
            if mh:
                n = int(mh.group(1))
                if 1 <= n <= 24:
                    norm = f"{n}h"
            else:
                md = _METRIC_D_RE.fullmatch(tok)
                if md:
                    n = int(md.group(1))
                    if n == 1:
                        norm = "1d"
                    elif 2 <= n <= 3650:
                        norm = f"{n}d"
        if norm and norm not in seen:
            seen.add(norm)
            out.append(norm)
            if len(out) >= MARKET_MAX_METRICS:
                break
    return out or list(MARKET_DEFAULT_METRICS)


def pnl_metric_tiers(metrics: Iterable[str]) -> "set[str]":
    """根据需要的盈亏周期决定最少要拉哪些官方曲线档位：1d（小时）/ 30d（日线）/ all（全历史）。"""
    tiers: "set[str]" = set()
    for m in metrics:
        if m == "1d" or m.endswith("h"):
            tiers.add("1d")
        elif m.endswith("d"):
            n = int(m[:-1])
            if n <= 30:
                tiers.add("30d")
            else:
                tiers.add("all")
    if not tiers:
        tiers.add("1d")
    return tiers


def missed_metrics(pnls: Dict[str, Optional[float]], failed: "set[str]") -> List[str]:
    """哪些周期没有数、而且是因为接口没给出结果（failed = 没查到的档位）。总盈亏哪个档位查到了都能给。"""
    return [m for m, v in pnls.items()
            if v is None and (failed - {"pos"} if m == "all" else failed & pnl_metric_tiers([m]))]


def parse_pnl_points(points: Any) -> List[Tuple[int, float]]:
    """/v1/account/{addr}/pnl 的 points → 按时间升序、去重后的 [(unix_sec, cumulative_pnl), ...]。"""
    if not isinstance(points, list):
        return []
    by_x: Dict[int, float] = {}
    for p in points:
        if not isinstance(p, dict):
            continue
        x, y = p.get("x"), p.get("y")
        if isinstance(x, bool) or isinstance(y, bool):
            continue
        if isinstance(x, (int, float)) and isinstance(y, (int, float)):
            yf = float(y)
            if math.isfinite(float(x)) and math.isfinite(yf):
                by_x[int(x)] = yf
    return sorted(by_x.items())


def pnl_from_1d_pts(
    pts: List[Tuple[int, float]], clock: DayClock, fetched_at: float, stored_mid: Optional[Dict[int, float]] = None,
) -> Tuple[Optional[float], Optional[float]]:
    if not pts:
        return None, None
    live_y = pts[-1][1]
    xs = [x for x, _ in pts]
    mid_today = int(clock.midnight(clock.day(fetched_at)))
    base = stored_mid.get(mid_today) if stored_mid else None
    if base is None:
        if mid_today < xs[0]:
            base = 0.0 if len(pts) < 24 else pts[0][1]
        else:
            i = bisect.bisect_right(xs, mid_today) - 1
            if i < len(xs) - 1:
                base = pts[i][1]
            else:
                # 00:00–01:00 之间 0 点桶就是"现在"，退回前一小时（23:00）做基线
                base = pts[i - 1][1] if len(pts) >= 2 else 0.0
    return live_y, live_y - base


def pnl_from_1d(
    points: Any, clock: DayClock, fetched_at: float, stored_mid: Optional[Dict[int, float]] = None,
) -> Tuple[Optional[float], Optional[float]]:
    """/pnl?period=1d 曲线 → (总盈亏, 当天盈亏)。日子按 clock 时区 0 点切，与主看板同口径。"""
    return pnl_from_1d_pts(parse_pnl_points(points), clock, fetched_at, stored_mid)


def pnl_from_hours_pts(
    pts: List[Tuple[int, float]], hours: int, fetched_at: float, xs: Optional[List[int]] = None,
) -> Tuple[Optional[float], Optional[float]]:
    """/pnl?period=1d 小时曲线 → (总盈亏, 近 N 小时滚动盈亏)，1 <= hours <= 24。
    xs 可传入预先算好的横坐标列表（同一曲线算多个周期时省得反复重建）。"""
    if not pts:
        return None, None
    live_y = pts[-1][1]
    if xs is None:
        xs = [x for x, _ in pts]
    target = fetched_at - hours * 3600
    if target < xs[0]:
        base = 0.0 if (len(pts) < 24 and xs[0] > fetched_at - 22 * 3600) else pts[0][1]
    else:
        i = bisect.bisect_right(xs, target) - 1
        if i == len(xs) - 1 and len(pts) >= 2:
            base = pts[i - 1][1]
        else:
            base = pts[max(0, i)][1]
    return live_y, live_y - base


def pnl_from_days_pts(
    pts: List[Tuple[int, float]], days: int, fetched_at: float, *, window_days: Optional[int],
    xs: Optional[List[int]] = None,
) -> Tuple[Optional[float], Optional[float]]:
    """/pnl?period=7d|30d|all 日线曲线 → (总盈亏, 近 N 天滚动盈亏)。xs 同上，可预先算好传入。"""
    if not pts:
        return None, None
    live_y = pts[-1][1]
    if xs is None:
        xs = [x for x, _ in pts]
    target = fetched_at - days * 86400
    if target < xs[0]:
        if window_days is None or (len(pts) < window_days and xs[0] > fetched_at - (window_days - 1) * 86400):
            base = 0.0
        else:
            base = pts[0][1]
    else:
        i = bisect.bisect_right(xs, target) - 1
        base = pts[max(0, i)][1]
    return live_y, live_y - base


def pnl_from_7d(points: Any, fetched_at: float) -> Tuple[Optional[float], Optional[float]]:
    """/pnl?period=7d 曲线 → (总盈亏, 近 7 天盈亏)。"""
    return pnl_from_days_pts(parse_pnl_points(points), 7, fetched_at, window_days=7)


def aggregate_market_matches(
    rows: Iterable[Dict[str, Any]],
    outcome_tokens: List[str],
    live_from: Optional[float] = None,
) -> Dict[str, Any]:
    """把单个市场的撮合成交聚合成各钱包的净份额、成交额、最新价及盘前/盘中成交拆分。

    二元市场里若某边份额为负（通常是先链上拆分 1 USDT → 1 Yes + 1 No 再卖出一边），
    按最小拆分额 k = max(0, -min(s0, s1)) 补正到两边 (s0 + k, s1 + k)；双边同时为正时
    保留双边持仓（如同时持有两边的套利/刷分钱包）。未结算市场随后还会用 /v1/positions 核准。"""
    tokens = [t for t in outcome_tokens if t]
    seen_tok = set(tokens)
    wallets: Dict[str, Dict[str, Any]] = {}
    names: Dict[str, str] = {}
    last_ts: Dict[str, float] = {}
    last_prices: Dict[str, float] = {}
    seen_keys: "set[str]" = set()
    match_count = 0
    resolved_live_from: Optional[float] = live_from
    match_vols: List[Tuple[float, float]] = []

    for ev in rows:
        if not isinstance(ev, dict):
            continue
        key = row_key(ev)
        if key:
            if key in seen_keys:
                continue
            seen_keys.add(key)
        fills = match_fills(ev)
        if not fills:
            continue
        match_count += 1
        ts = epoch_of(ev.get("executedAt")) or 0.0
        market = ev.get("market") if isinstance(ev.get("market"), dict) else {}
        if resolved_live_from is None and market:
            lf = market_live_from(market)
            if lf is not None:
                resolved_live_from = lf
        if ts > 0.0:
            t_tok = fills[-1][2]
            match_usd = fills[-1][5] + sum(f[5] for f in fills[:-1] if f[2] != t_tok)
            match_vols.append((ts, match_usd))
        for o in market.get("outcomes") or []:
            if isinstance(o, dict):
                t = _token_of(o)
                if t:
                    if t not in seen_tok:
                        tokens.append(t)
                        seen_tok.add(t)
                    if o.get("name") and t not in names:
                        names[t] = str(o["name"])
        for part in [*(ev.get("makers") or []), ev.get("taker")]:
            if not isinstance(part, dict):
                continue
            outc = part.get("outcome") if isinstance(part.get("outcome"), dict) else {}
            t = _token_of(part)
            if t:
                if t not in seen_tok:
                    tokens.append(t)
                    seen_tok.add(t)
                if outc.get("name") and t not in names:
                    names[t] = str(outc["name"])
        for mk in ev.get("makers") or []:
            if not isinstance(mk, dict):
                continue
            t = _token_of(mk)
            p = num(mk.get("price"))
            if t and 0.0 <= p <= 1.0 and ts >= last_ts.get(t, -1.0):
                last_ts[t] = ts
                last_prices[t] = p
        for wallet, disp, token, d_shares, _, cash in fills:
            if not wallet or not token:
                continue
            w = wallets.get(wallet)
            if w is None:
                w = wallets[wallet] = {"disp": disp, "raw": {}, "vol": 0.0, "trades": 0}
            w["raw"][token] = w["raw"].get(token, 0.0) + d_shares
            w["vol"] += cash
            w["trades"] += 1

    if len(tokens) == 2:
        t0, t1 = tokens[0], tokens[1]
        if t0 in last_prices and t1 not in last_prices:
            last_prices[t1] = max(0.0, min(1.0, 1.0 - last_prices[t0]))
        elif t1 in last_prices and t0 not in last_prices:
            last_prices[t0] = max(0.0, min(1.0, 1.0 - last_prices[t1]))

    for w in wallets.values():
        raw = w["raw"]
        if len(tokens) == 2:
            t0, t1 = tokens[0], tokens[1]
            s0, s1 = raw.get(t0, 0.0), raw.get(t1, 0.0)
            k = max(0.0, -min(s0, s1))
            w["est"] = {t0: s0 + k, t1: s1 + k}
        else:
            w["est"] = {t: max(0.0, raw.get(t, 0.0)) for t in tokens}

    pre_vol = 0.0
    live_vol = 0.0
    pre_trades = 0
    live_trades = 0
    if resolved_live_from is not None:
        for ts, vol in match_vols:
            if ts < resolved_live_from:
                pre_vol += vol
                pre_trades += 1
            else:
                live_vol += vol
                live_trades += 1

    return {
        "wallets": wallets,
        "last_prices": last_prices,
        "match_count": match_count,
        "names": names,
        "tokens": tokens,
        "live_from": resolved_live_from,
        "pre_vol": round(pre_vol, 2),
        "live_vol": round(live_vol, 2),
        "pre_trades": pre_trades,
        "live_trades": live_trades,
    }


def summarize_side_holders(
    holders: List[Dict[str, Any]], shares_total: float, metrics: Optional[List[str]] = None,
) -> Dict[str, Any]:
    """汇总一边已统计持有者各盈亏周期的合计、盈亏人数、中位数与份额覆盖率。"""
    shares_covered = sum(float(h.get("shares") or 0.0) for h in holders)
    out: Dict[str, Any] = {
        "count": len(holders),
        "shares_covered": round(shares_covered, 2),
        "shares_coverage": round(min(1.0, shares_covered / shares_total), 4) if shares_total > 0 else 0.0,
    }
    for key in ("pnl_all", "pnl_1d", "pnl_7d"):
        vals = [float(h[key]) for h in holders if h.get(key) is not None]
        out[f"{key}_count"] = len(vals)
        out[f"{key}_sum"] = round(sum(vals), 2) if vals else None
        out[f"{key}_median"] = round(_median(vals), 2) if vals else None
        out[f"{key}_pos"] = sum(1 for v in vals if v > RESULT_FLAT)
        out[f"{key}_neg"] = sum(1 for v in vals if v < -RESULT_FLAT)
    m_out: Dict[str, Dict[str, Any]] = {}
    for m in (metrics or list(MARKET_DEFAULT_METRICS)):
        vals = [float(h["pnls"][m]) for h in holders if isinstance(h.get("pnls"), dict) and h["pnls"].get(m) is not None]
        m_out[m] = {
            "count": len(vals),
            "sum": round(sum(vals), 2) if vals else None,
            "median": round(_median(vals), 2) if vals else None,
            "pos": sum(1 for v in vals if v > RESULT_FLAT),
            "neg": sum(1 for v in vals if v < -RESULT_FLAT),
        }
    out["metrics"] = m_out
    return out


# ---------------------------------------------------------------- 账本里的东西

class Market:
    """一个出现过成交的市场。wallets = 在这个市场里还有没结的账的钱包。"""

    __slots__ = (
        "id", "title", "slug", "variant", "series", "created", "group", "sub",
        "need_tags", "window_end", "first_obs", "next_check", "checks",
        "payouts", "resolved_at", "booked", "wallets", "window_start", "tok0", "live_from", "vol",
    )

    def __init__(self, mid: int) -> None:
        self.id = mid
        self.title = ""
        self.slug = ""
        self.variant = ""
        self.series = ""
        self.created = 0.0
        self.group = "other"
        self.sub = ""
        self.need_tags = False
        self.window_end: Optional[float] = None
        self.first_obs = 0.0
        self.next_check = 0.0
        self.checks = 0
        self.payouts: Optional[Dict[str, float]] = None
        self.resolved_at = 0.0
        self.booked = False
        self.wallets: "set[str]" = set()
        self.window_start: Optional[float] = None
        # 这个市场里见到的第一个选项 token：算两人之间的敞口时它记正、另一个记负（不存盘，重启后重新取）
        self.tok0: Optional[str] = None
        # 盘前 → 盘中 / 开赛分界时刻（epoch 秒）；无固定开赛/开盘时间的市场为 None
        self.live_from: Optional[float] = None
        # 还挂着账的各钱包在这个市场的成交额合计（= 这些持仓的 vol 之和）。入账时顺手累加，
        # "热门市场"直接读它；不存盘，读状态文件时从持仓重算（见 _load_state）
        self.vol = 0.0

    def dump(self) -> List[Any]:
        return [
            self.id, self.title, self.slug, self.variant, self.series, self.created,
            self.group, self.sub, self.need_tags, self.window_end, self.first_obs,
            self.next_check, self.checks, self.payouts, self.resolved_at, self.window_start,
            self.live_from,
        ]

    @classmethod
    def load(cls, raw: List[Any]) -> "Market":
        m = cls(int(raw[0]))
        (m.title, m.slug, m.variant, m.series, m.created, m.group, m.sub, m.need_tags,
         m.window_end, m.first_obs, m.next_check, m.checks, m.payouts, m.resolved_at) = raw[1:15]
        if len(raw) > 15:
            m.window_start = raw[15]
        else:   # 老版本存的状态：从 slug 推
            window = series_window({"seriesSlug": m.series, "categorySlug": m.slug})
            m.window_start = window[0] if window else None
        if len(raw) > 16:
            m.live_from = raw[16]
        else:
            m.live_from = m.window_start
        return m


class Pos:
    """一个钱包在一个市场里还没结的账：现金净额（买为负、卖为正）和各选项的份额。
    份额可以是负的：卖出的比账上买进的多，多半是先拆分了一对份额再卖（拆分不经过撮合）。
    二元市场里"卖空一个选项"和"拆一对、卖掉这个、留着另一个"的盈亏一模一样，所以照记不误。"""

    __slots__ = ("cash", "shares", "vol", "n", "first", "early")

    def __init__(self, first: float) -> None:
        self.cash = 0.0
        self.shares: Dict[str, float] = {}
        self.vol = 0.0
        self.n = 0
        self.first = first
        self.early = 0.0    # 这个钱包在开盘前多久主动买进过（秒，取最早那次）；0 = 没有


# 钱包一天的统计（list 省内存）：成交额、笔数、估算盈亏、赚 / 亏 / 持平的市场数、分类型、结算结果
VOL, NUM, PNL, WIN, LOSS, FLAT, SUBS, RES = range(8)
# SUBS：细分 id → [成交额, 估算盈亏, 赚, 亏, 笔数, 盘前成交额, 盘中成交额]
SUB_VOL, SUB_PNL, SUB_WIN, SUB_LOSS, SUB_NUM, SUB_PRE, SUB_LIVE = range(7)
# RES：(结算时刻, 市场 id, 结果, 成交额)，只留结果绝对值最大的 RESULTS_KEEP 个（"今天赚得 / 亏得最多的市场"）。
# 全留的话做市机器人一天几百个市场，几万个钱包的结果能占上百 MB，存盘也慢
RESULTS_KEEP = 10


def _new_sub() -> List[Any]:
    return [0.0, 0.0, 0, 0, 0, 0.0, 0.0]


def _load_sub(raw: List[Any]) -> List[Any]:
    return [
        float(raw[0]),
        float(raw[1]),
        int(raw[2]),
        int(raw[3]),
        int(raw[4]),
        float(raw[5]) if len(raw) > 5 else 0.0,
        float(raw[6]) if len(raw) > 6 else 0.0,
    ]


def _new_day_stat() -> List[Any]:
    return [0.0, 0, 0.0, 0, 0, 0, {}, []]


# ---- 异常地址：提前下注
# 5 分钟、15 分钟这种短的涨跌盘，正常人在这一档开盘前后才下单：开盘前几个小时谁也不知道那时的价格
# 会往哪走。有人在开盘前一小时以上主动吃单买进（还经常是定时、一次扫掉好几档挂单），又老是赢，
# 就值得看一眼：示例地址 0xE9f2… 每天北京时间 1 点到 2 点，提前整 5 个小时买进黄金 15 分钟盘。
# 只记"主动吃单的买入"：挂单被别人吃掉的是做市商在远期窗口上报价，不算。
EARLY_LEAD_SEC = 3600.0          # 开盘前至少这么久
EARLY_MAX_WINDOW_SEC = 3600.0    # 只看一档不超过 1 小时的涨跌盘
EARLY_EXAMPLES = 8               # 每个钱包每天留最近几个窗口当证据
EARLY_MIN_WINDOWS = 3            # 至少这么多个窗口提前下注才列进"异常地址"
EARLY_MIN_VOL = 50.0             # 而且提前下注的金额合计至少这么多（美元）
LUCK_FLAG = 1e-3                 # 按买入价算，这么走运的概率低于这个就在证据里点出来
INSPECT_HOURS = 72.0             # 查地址拉最近多少小时的成交
INSPECT_PAGES = 20               # 最多拉多少页（一页 150 条）；做市商一天能有上万条，拉不全就标出来
# 窗口之前就买了的仓位，只看窗口里的成交算出来的盈亏是错的（正负都能反过来）。所以已结算、又早于窗口的市场，
# 要把窗口之前的买卖补回来：整段往前翻几页（市场多的时候省请求），还缺的再一个市场查一次
INSPECT_BACK_PAGES = 6
INSPECT_BACK_MARKETS = 40
INSPECT_TTL_SEC = 300.0
INSPECT_PER_10MIN = 30           # 10 分钟里最多查这么多个地址
# 钱包一天的统计里第 9 项（有提前下注才有）：
# 提前下注的窗口数、金额、提前时长之和（秒）、其中已结算的窗口数、赚的窗口数、估算盈亏、
# 按买入价算的"预期赢的窗口数"、最近几个窗口 [开盘时刻, 提前秒数, 市场 id]、细分 id → 窗口数
EARLY = 8
E_N, E_VOL, E_LEAD, E_RN, E_RW, E_RPNL, E_RP, E_EX, E_SUBS = range(9)


def _new_early() -> List[Any]:
    return [0, 0.0, 0.0, 0, 0, 0.0, 0.0, [], {}]


def _early_of(row: List[Any]) -> List[Any]:
    if len(row) <= EARLY:
        row.append(_new_early())
    elif row[EARLY] is None:     # 只有对倒、没有提前下注的钱包，这一格是 None
        row[EARLY] = _new_early()
    return row[EARLY]


def _load_early(raw: List[Any], sub_map: Optional[List[int]]) -> List[Any]:
    """存盘里读回来的"提前下注"统计（JSON 里字典的键变成了字符串；快照里的细分编号要换成现在的）。"""
    e = _new_early()
    for i in (E_N, E_RN, E_RW):
        e[i] = int(raw[i])
    for i in (E_VOL, E_LEAD, E_RPNL, E_RP):
        e[i] = float(raw[i])
    e[E_EX] = [list(x) for x in raw[E_EX]][-EARLY_EXAMPLES:]
    for k, v in (raw[E_SUBS] or {}).items():
        sid = int(k)
        if sub_map is not None:
            if not 0 <= sid < len(sub_map):
                continue
            sid = sub_map[sid]
        e[E_SUBS][sid] = e[E_SUBS].get(sid, 0) + int(v)
    return e


# ---- 异常地址：对倒成交
# 对倒 = 同一拨人自己跟自己成交、刷成交量：成交额是真的，持仓却没变。两种：
# - 自成交：吃单方和挂单方是同一个钱包；
# - 两个钱包之间来回倒手：同一个市场里 A 从 B 买进又卖回给 B，或者 A、B 一起铸造一对份额、过几秒又
#   一起合并回去。A 对 B 的敞口（持有的份额，Yes 和 No 各一份算零）倒回原点的那部分成交算对倒。
# 2026-12 实测一天：两伙各 6 个钱包，伙内一阵一阵地铸造一对份额、几秒后合并（集中在十来个小时里），每伙一天
# 刷 55–63 万美元成交、手续费各花两千多，各自 99% 的成交都是这么来的。做市商之间也常来回成交，但只占它们成交额的两三成、对手成百上千；
# 散户从唯一的做市商买了又卖回去，自己这边也可能是 100%，但做市商那边不是。所以只列"对倒占自己成交额
# 七成以上、而且对倒的对手也是这样"的钱包（自成交为主的不用看对手）。
WASH_SHARE = 0.7                  # 对倒占自己成交额至少这么多
WASH_MIN_VOL = 200.0              # 而且对倒金额至少这么多（美元，自己这边）
WASH_EDGE_MIN = 50.0              # 两个钱包之间对倒至少这么多，才算互为对倒对手、归成一伙
WASH_PAIR_TTL_SEC = 3600.0        # 两人在一个市场里停手一小时（按成交时间），之前的敞口不再往回配
# 配对必须按成交时间的先后做：敞口是一腿腿抵消的，换个顺序算出来的对倒金额不一样。所以两人之间的每一腿先排队，
# 等"在它之前的成交都记进来了"再按时间顺序拿出来配。回补是一片片补的（片里接口给的是新的在前），补的同时
# 实时成交也在进来，所以回补还没补到的那段之后的腿都先等着；实时成交接口可能晚十来秒才给（晚入库的、
# 往回多拉补进来的），再留 WASH_REORDER_SEC 的余量
WASH_REORDER_SEC = 20.0
WASH_DRAIN_CHUNK = 500            # 一次最多配这么多腿就让出事件循环（2000 腿实测要 6–12ms）
WASH_STALL_SEC = 600.0            # 回补最早那片这么久都没补上（一直拉不下来）：不再等它，免得队越排越长
WASH_EXAMPLES = 8
WASH_PARTNERS_KEEP = 12           # 存快照时每个钱包只留对倒金额最大的几个对手
# 钱包一天的统计里第 10 项（有对倒才有；第 9 项"提前下注"没有时放 None 占位）：
# 对倒金额（按自己这边的现金算，含自成交）、其中自成交、倒回去的腿数、对手 → 对倒金额、
# 细分 id → 对倒金额、最近几个市场 id
WASH = 9
W_VOL, W_SELF, W_N, W_PART, W_SUBS, W_EX = range(6)


def _new_wash() -> List[Any]:
    return [0.0, 0.0, 0, {}, {}, []]


def _wash_of(row: List[Any]) -> List[Any]:
    while len(row) <= EARLY:
        row.append(None)
    if len(row) <= WASH:
        row.append(_new_wash())
    elif row[WASH] is None:
        row[WASH] = _new_wash()
    return row[WASH]


def _load_wash(raw: List[Any], sub_map: Optional[List[int]]) -> List[Any]:
    """存盘里读回来的对倒统计（细分编号同 _load_early）。"""
    w = _new_wash()
    w[W_VOL], w[W_SELF], w[W_N] = float(raw[W_VOL]), float(raw[W_SELF]), int(raw[W_N])
    w[W_PART] = {str(k): float(v) for k, v in (raw[W_PART] or {}).items()}
    for k, v in (raw[W_SUBS] or {}).items():
        sid = int(k)
        if sub_map is not None:
            if not 0 <= sid < len(sub_map):
                continue
            sid = sub_map[sid]
        w[W_SUBS][sid] = w[W_SUBS].get(sid, 0.0) + float(v)
    w[W_EX] = [int(x) for x in raw[W_EX]][-WASH_EXAMPLES:]
    return w


def _row_tail(early: Any, wash: Any, early_load: Callable[[Any], Any], wash_load: Callable[[Any], Any]) -> List[Any]:
    """一天一行统计的后两格（提前下注、对倒）从存盘里读回来：只有对倒时提前下注那格放 None。"""
    e = early_load(early) if early else None
    w = wash_load(wash) if wash else None
    if w is not None:
        return [e, w]
    return [e] if e is not None else []


def null_win_prob(cash: float, shares: Dict[str, float], tokens: Iterable[str]) -> Optional[float]:
    """按这个钱包自己的成交价，它在这个二元市场里"赢"的概率（价格当真实概率时）。

    结果 = 现金 + 结算那边的份额。两边都赚 → 1，两边都亏 → 0。只有一边赚时，取让期望刚好为 0
    的那个概率：只买了一边的钱包就是它的买入均价。不是二元市场返回 None。"""
    toks = list(tokens)
    if len(toks) != 2:
        return None
    a, b = toks
    ra, rb = cash + shares.get(a, 0.0), cash + shares.get(b, 0.0)
    wa, wb = ra > RESULT_FLAT, rb > RESULT_FLAT
    if wa == wb:
        return 1.0 if wa else 0.0
    if wb:
        a, b, ra, rb = b, a, rb, ra
    sa, sb = shares.get(a, 0.0), shares.get(b, 0.0)
    if sa - sb <= 1e-9:
        return None
    q = -(cash + sb) / (sa - sb)
    return min(0.99, max(0.01, q))


def binom_tail(n: int, p: float, k: int) -> float:
    """二项分布 P(X ≥ k)。各个窗口的赢面不一样（Poisson 二项）时，拿平均赢面算的这个值是上界
    （Hoeffding 1956，k 超过均值 1 以上时成立），所以只会把运气说小，不会冤枉人。"""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    p = min(max(p, 1e-9), 1 - 1e-9)
    if k < n * p + 1:
        return 1.0
    lp, lq = math.log(p), math.log1p(-p)
    base = math.lgamma(n + 1)
    terms = [base - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq for j in range(k, n + 1)]
    top = max(terms)
    return min(1.0, math.exp(top) * sum(math.exp(t - top) for t in terms))


# ---------------------------------------------------------------- 限速

class _Bucket:
    """Predict 的一个限速档（成交接口一档、其它接口一档，按 app 计、一分钟一个窗口）。
    看应答头：剩余额度低于 floor 比例，或者撞了 429，就暂停这一档的看板请求到窗口重置。
    额度是和告警轮询、查名字共用的，看板只拿剩下的，宁可慢也不挤它们。"""

    def __init__(self, name: str, floor_share: float) -> None:
        self.name = name
        self.floor_share = floor_share
        self.pause_until = 0.0
        self.limit: Optional[int] = None
        self.remaining: Optional[int] = None
        self._logged = 0.0

    def observe(self, resp: httpx.Response) -> None:
        h = resp.headers

        def _int(key: str) -> Optional[int]:
            try:
                return int(str(h.get(key)).strip()) if h.get(key) is not None else None
            except ValueError:
                return None

        limit, remaining, reset = _int("RateLimit-Limit"), _int("RateLimit-Remaining"), _int("RateLimit-Reset")
        if limit:
            self.limit, self.remaining = limit, remaining
        wait = float(min(reset, 60) if reset is not None else 30) + 1.0
        if resp.status_code == 429:
            self._pause(wait, "撞上限速（429）")
        elif limit and remaining is not None and remaining <= limit * self.floor_share:
            self._pause(wait, f"这一分钟只剩 {remaining}/{limit}")

    def _pause(self, wait: float, why: str) -> None:
        now = time.monotonic()
        self.pause_until = max(self.pause_until, now + wait)
        if now - self._logged > 300:
            self._logged = now
            LOG.info("[board] %s接口额度%s，看板的请求先停 %.0fs，让给告警", self.name, why, wait)


class _Pace:
    """一个看板任务自己的节奏：每分钟最多 rpm 次，所在的限速档暂停时一起等。
    当限速桶余量充裕（> 50%）且设置了 burst > 1 时，允许小规模突发并发，避免并发探测被人为串行化。"""

    def __init__(self, bucket: _Bucket, rpm: float, burst: int = 1) -> None:
        self.bucket = bucket
        self.interval = 60.0 / max(1.0, rpm)
        self.burst = max(1, int(burst))
        self.next_at = 0.0

    def _effective_burst(self) -> int:
        if self.burst <= 1 or self.interval <= 0.0:
            return 1
        lim, rem = self.bucket.limit, self.bucket.remaining
        if lim and rem is not None and rem <= lim * max(self.bucket.floor_share + 0.15, 0.50):
            return 1
        return self.burst

    async def wait(self) -> None:
        while True:
            now = time.monotonic()
            if now < self.bucket.pause_until:
                await asyncio.sleep(min(self.bucket.pause_until - now, 5.0))
                continue
            b = self._effective_burst()
            max_credit = (b - 1) * self.interval
            floor_t = now - max_credit
            if self.next_at <= now:
                self.next_at = max(floor_t, self.next_at) + self.interval
                return
            await asyncio.sleep(min(self.next_at - now, 5.0))


# ---------------------------------------------------------------- 配置

def _env_float(name: str, default: float, lo: float, hi: float) -> float:
    try:
        value = float(os.getenv(name, str(default)))
    except ValueError:
        LOG.warning("[board] %s 不是数字，用默认值 %s", name, default)
        value = default
    return min(hi, max(lo, value))


class BoardConfig:
    def __init__(
        self,
        *,
        api_base: str,
        api_key: str,
        tz_name: str,
        data_dir: str,
        user_url_template: str,
        market_url_template: str,
    ) -> None:
        self.api_base = api_base.rstrip("/")
        self.api_key = api_key
        self.tz_name = tz_name
        self.data_dir = data_dir
        self.user_url_template = user_url_template
        self.market_url_template = market_url_template
        # 启动时最多往回补多少小时的成交（首次部署补到当天 0 点前 2 小时，重启补停机那段）
        self.backfill_hours = _env_float("BOARD_BACKFILL_HOURS", 30.0, 0.0, 72.0)
        # 回补每分钟最多拉多少页（一页 150 条、约 700KB）
        self.backfill_rpm = _env_float("BOARD_BACKFILL_RPM", 300.0, 10.0, 1200.0)
        # 每分钟最多查多少个钱包的官方盈亏
        self.pnl_rpm = _env_float("BOARD_PNL_RPM", 150.0, 5.0, 600.0)
        # 每分钟最多查多少次市场结算（首次部署要补一天的 5 分钟市场，几千个，查得快胜率出得早）
        self.resolve_rpm = _env_float("BOARD_RESOLVE_RPM", 240.0, 5.0, 600.0)
        self.keep_days = int(_env_float("BOARD_KEEP_DAYS", 30, 2, 365))

    @classmethod
    def from_env(
        cls, *, api_base: str, api_key: str, tz_name: str, state_path_hint: str,
        user_url_template: str, market_url_template: str,
    ) -> "BoardConfig":
        data_dir = (os.getenv("BOARD_DATA_DIR") or "").strip()
        if not data_dir:
            base = os.path.dirname(state_path_hint) if state_path_hint else ""
            data_dir = os.path.join(base or ".", "leaderboard")
        return cls(
            api_base=api_base, api_key=api_key, tz_name=tz_name, data_dir=data_dir,
            user_url_template=user_url_template, market_url_template=market_url_template,
        )


# ---------------------------------------------------------------- 看板本体

_ADDR_RE = re.compile(r"0x[0-9a-fA-F]{40}")
_DAY_RE = re.compile(r"\d{4}-\d{2}-\d{2}")
SORTS = ("pnl", "loss", "winrate", "volume")
DAYS_IN_MEMORY = 2            # 今天、昨天的明细放内存，更早的看存盘快照
# 钱包名字（Predict 显示名）：看板自己不查，读 bot 的缓存（name_of），缺的交给 bot 去查（lookup_names）。
# 网页上要显示、缓存里还没有名字的地址先登记（want_names），后台循环按"最近登记的先查"一个个补。
# 在途的查询（连告警的一起算）到 4 个就先不起新的，留给告警；"其它接口"那档额度剩不到三成时
# 和看板别的请求一起停（告警自己的查名字到一成才停）。看板这边再限个速：
# 攒满了一口气能查 NAMES_BURST 个（刚打开网页时一屏 100 行几秒查完），之后每秒补 NAMES_PER_SEC 个。
NAMES_BURST = 150
NAMES_PER_SEC = 3.0
NAMES_WANT_TTL_SEC = 600.0    # 登记后 10 分钟没再被要过就不查了（网页关了）
NAMES_WANT_MAX = 5000
NAMES_RETRY_SEC = 60.0        # 交出去查过、还是没名字的（查询失败 / 被限速），隔这么久再试
NAMES_API_MAX = 250           # /api/names 一次最多问这么多个地址
SNAPSHOT_HOUR = 3             # 本地 3 点给昨天存快照（1 点以后才能拿到 0 点的官方读数，留两小时刷新）
SAVE_EVERY_SEC = 300.0
# 大表分块处理，每块之间让出事件循环，免得拖慢告警。按每块的活儿重不重定大小（目标一块 5ms 上下）：
# 钱包一天的明细编码成 JSON 最重（一个钱包几十个浮点数，浮点数转字符串一个约 0.5µs）
CHUNK = 1000
CHUNK_ROWS = 250
STATE_FILE = "state.jsonl.gz"
BACKFILL_SLICE_SEC = 600      # 回补按 10 分钟一片，一片收齐了再一次性记账
EDGE_KEEP_SEC = 60.0          # 续跑时往前多补这么多秒，靠去重键接上
# 实时入账和回补在启动时刻前后重叠的那一段：落在这段里的成交两边都查重。
# 实时那边拉到的、比这段更早的成交（首轮轮询的旧成交、停机期间的成交）交给回补记，实时不记
LIVE_OVERLAP_SEC = 600.0
RESULT_FLAT = 0.01            # 一个市场的结果绝对值小于 1 分钱算持平
BOOK_MARGIN_SEC = 60.0        # 回补中先结涨跌市场时，结算时刻离"已经记完"的边界至少留这么多秒
WINRATE_MIN = 10              # 胜率榜至少结算过这么多个市场
# 胜率榜还要当天成交额到这么多（美元）：不然前排全是一天几块钱、专买快到期稳赢选项的小钱包
WINRATE_MIN_VOL = 1000.0
# 官方盈亏的刷新间隔：按"今天值得关注"的排名分档
REFRESH_TIERS = ((100, 180.0), (500, 900.0), (3000, 3600.0), (10 ** 9, 4 * 3600.0))
REFRESH_MIN_VOL = 20.0        # 成交额和估算盈亏都不到这个数的钱包不查官方数
PNL_CONCURRENCY = 4
# ---- 市场持有者分析（网页"市场分析"页）----
MARKET_MATCHES_PAGES = 80     # 最多拉 80 页成交（12,000 笔撮合）
MARKET_DEFAULT_TOP = 20       # 默认每边查前 20 名持有者
MARKET_MAX_TOP = 200          # 单次每边最多查 200 名
MARKET_TTL_SEC = 300.0        # 市场分析结果缓存 5 分钟
MARKET_PNL_TTL_SEC = 300.0    # 钱包总盈亏 / 近 7 天盈亏缓存 5 分钟
MARKET_JOB_MAX = 2            # 最多同时跑 2 个市场分析任务
MARKET_STARTS_PER_10MIN = 30  # 10 分钟内最多发起 30 次新市场分析
MARKET_ENRICH_CONCURRENCY = 8 # 并发查持仓与官方盈亏
MARKET_RETRY_DELAYS = (0.5, 1.5)   # 没应答 / 429 / 5xx：隔这么久再试（一共 3 次）
MARKET_DOWN_RUN = 12          # 连着失败这么多次：多半是接口整个不通，先不重试了，免得一直耗着
MARKET_SLOW_SEC = 5.0         # 一次就干等了这么久才失败（接口卡住了）：也不在原地重试
MARKET_AGAIN_SEC = 15.0       # 全部查过一遍后再补查没查到的：连着这么久一个都没补上就算了
MARKET_RETRY_AFTER_SEC = 10.0 # 做完但有没查到的：过这么久再打开，就把没查到的补查一遍
MARKET_DUST_SHARES = 0.01     # 少于 0.01 份不计为持有者
MARKET_ABANDON_SEC = 20.0     # 超过 20 秒没人轮询：分析任务不再派发新钱包，后台官方盈亏刷新也不再给它让路
MARKET_RESOLVE_TIMEOUT_SEC = 12.0  # 解析市场链接（分类 + 市场详情）最多等 12 秒，免得被网页 20 秒连接超时直接掐断
MARKET_RESOLVE_PAUSED_SEC = 1.0    # 限速桶暂停时只给缓存命中留 1 秒，要真发请求就直接回 busy
MARKET_DETAIL_404_TTL_SEC = 60.0   # 市场详情 404 的负缓存
LOCAL_METRICS_TTL_SEC = 30.0  # 热门市场 / 子盘口本地账本汇总缓存 30 秒（子盘口要把那个市场的持仓扫一遍）
MARKET_RESP_TTL_SEC = 10.0      # 市场分析应答缓存最长复用秒数（版本号没变时；状态栏等字段最多滞后这么久）
SNAPSHOT_CACHE_DAYS = 7       # 旧快照缓存几天（近 7 天的异常 / 对倒视图要 5 天快照）
SNAPSHOT_IDLE_SEC = 600.0     # 旧快照 10 分钟没人看就从内存放掉：一天 20~30MB，7 天一直留着要一两百 MB
# 市场分析的盈亏曲线 / 持仓缓存留多久。缓存本身 5 分钟就算过期，但正在展示的分析结果（最多再活 5 分钟）
# 还会读它们，所以多留一轮；再久就没有谁会用到了。没人轮询的分析状态也按这个时间放掉
MARKET_CACHE_KEEP_SEC = MARKET_PNL_TTL_SEC + MARKET_TTL_SEC + 60.0
TRIM_WALLETS_PER_TICK = 200   # 清缓存每轮（30 秒）每个缓存最多放这么多个钱包：释放要占事件循环，分摊开
TITLES_KEEP = 30000           # 已结算市场标题：内存和存盘保留同样多，重启后不会变回 #mid


class Board:
    def __init__(
        self,
        cfg: BoardConfig,
        client: httpx.AsyncClient,
        *,
        name_of: Callable[[str], str] = lambda _addr: "",
        lookup_names: Callable[[Iterable[str]], Any] = lambda _addrs: None,
        name_busy: Callable[[], bool] = lambda: False,
        load_state: bool = True,
        plan: bool = True,
    ) -> None:
        self.cfg = cfg
        self.client = client
        self.headers = {"x-api-key": cfg.api_key} if cfg.api_key else {}
        self.clock = DayClock(cfg.tz_name)
        self.name_of = name_of
        # 起一个查名字的后台查询：返回查询任务（列表）；地址的名字已经新鲜地在缓存里（比如查过、
        # 确实没有）就返回空
        self.lookup_names = lookup_names
        # bot 那边现在起不了低优先级的查询（暂停中 / 在途的满了）
        self.name_busy = name_busy
        self._names_want: "OrderedDict[str, float]" = OrderedDict()   # 要名字的地址（小写）→ 登记到期时刻
        self._names_tried: Dict[str, float] = {}     # 小写地址 → 上次交出去查的时刻
        self._names_tokens = float(NAMES_BURST)
        self._names_refill = time.monotonic()
        self._names_kick = asyncio.Event()
        self._names_running = False
        self.names_stats = {"started": 0, "dropped": 0}
        self.bucket_matches = _Bucket("成交", 0.45)
        self.bucket_other = _Bucket("其它", 0.30)
        self.pace_backfill = _Pace(self.bucket_matches, cfg.backfill_rpm)
        self.pace_pnl = _Pace(self.bucket_other, cfg.pnl_rpm)
        self.pace_resolve = _Pace(self.bucket_other, cfg.resolve_rpm)
        self.pace_tags = _Pace(self.bucket_other, 20)
        # 查地址：管理员在网页上点开或搜一个地址时现拉它最近 3 天的成交，几秒内拉完
        self.pace_inspect = _Pace(self.bucket_matches, 300, burst=6)
        # 市场分析：按需拉单个市场的成交、持仓与持有者盈亏，复用同一套限速保护不挤占告警
        self.pace_market_matches = _Pace(self.bucket_matches, 480, burst=4)
        self.pace_market_other = _Pace(self.bucket_other, 240, burst=6)
        self._market_fail_run = 0         # 市场分析的请求连着失败了几次（成功一次就清零）

        # ---- 账 ----
        self.markets: Dict[int, Market] = {}
        self.pos: Dict[Tuple[str, int], Pos] = {}
        # 对倒：hash((钱包 a, 钱包 b, 市场 id))（a < b）→ [a 对 b 的敞口, 最后一腿的成交时间,
        # 开出这些敞口时 a 花 / 收的现金, b 的]。敞口倒回零就删掉；停手 WASH_PAIR_TTL_SEC 的也删。
        # 键用哈希省内存（不存盘，重启后从头配）
        self.pair_net: Dict[int, List[float]] = {}
        # 排队等着按时间顺序配对的腿（见 WASH_REORDER_SEC 那段），一腿一项的堆：(成交时间, 序号, 市场 id, 细分 id,
        # 哪天, a, b, a 的敞口变化, a 的现金, b 的现金)。里面只放数和字符串：垃圾回收看过一次就不再扫它们
        self._wash_q: List[Tuple[Any, ...]] = []
        self._wash_seq = 0
        self._wash_str: Dict[str, str] = {}   # 排队的腿里同一个地址、日子只留一份字符串（回补时队里有几万腿）
        self._wash_front: Tuple[float, float] = (-math.inf, 0.0)   # 上次看到的回补进度、从什么时候（单调钟）起没动
        self.days: Dict[str, Dict[str, List[Any]]] = {}
        self.sub_keys: List[str] = []
        self.sub_index: Dict[str, int] = {}
        self.names: Dict[str, str] = {}               # 钱包小写 → 原写法（校验和）
        self.titles: "OrderedDict[int, Tuple[str, str, int]]" = OrderedDict()  # 结算过的市场 → (标题, slug, 细分)
        self.cats: Dict[str, Tuple[str, str]] = {}    # 分类 slug → (大类, 细分)
        self.cat_starts: Dict[str, float] = {}        # 分类 slug → startsAt（开赛时刻缓存）
        self.tag_queue: "OrderedDict[str, None]" = OrderedDict()
        # ---- 去重 / 覆盖范围 ----
        self.recent: "OrderedDict[str, float]" = OrderedDict()   # 去重键 → 成交时间
        # 回补和实时入账可能重叠的时间段：落在这些段里的成交入账前查一次重
        self.dedupe_windows: List[Tuple[float, float]] = []
        self.watermark = 0.0              # 实时入账的最新成交时间
        self.live_from = 0.0              # 这次进程从什么时候开始实时入账
        self.prev_live_from = 0.0         # 上次进程的（续跑时用来避开和上次实时入账重叠的回补片）
        self.coverage_from = 0.0          # 从这个时刻起成交是连续记全的
        self.phase_since = 0.0            # 从这个时刻起开始拆分盘前 / 盘中（0 = 全天均有）
        self.backfill_slices: List[Tuple[int, int]] = []
        self.backfill_total = 0
        self.backfill_running = False
        self.booking_ready = False        # 回补没做完之前不结账：同一个市场的成交可能还没补齐
        # ---- 官方盈亏 ----
        self.off_mid: Dict[str, Dict[int, float]] = {}            # 钱包 → {本地 0 点: 累计盈亏}
        self.off_day: Dict[str, Dict[str, Tuple[float, float, bool]]] = {}  # 日 → 钱包 → (盈亏, 截至, 是否终值)
        self.off_due: Dict[str, float] = {}
        self.off_curve: "OrderedDict[str, Tuple[float, List[Tuple[int, float]]]]" = OrderedDict()
        self.candidates: List[str] = []
        self.candidates_at = 0.0
        self.snapshots_done: "set[str]" = set()
        # ---- 杂项 ----
        self.stats = dict.fromkeys(
            ("rows", "live_rows", "backfill_rows", "bad_rows", "dup_rows", "late_rows", "old_live_rows",
             "booked", "skipped_positions", "pnl_fetches", "pnl_errors", "resolve_checks"), 0,
        )
        self.started_at = time.time()
        self._board_cache: Dict[Tuple[Any, ...], Tuple[float, Dict[str, Any]]] = {}
        self._snapshot_cache: "OrderedDict[str, DayData]" = OrderedDict()
        self._snapshot_used: Dict[str, float] = {}    # 那天的快照最后一次被读是什么时候（单调钟），见 _trim_caches
        self._warned: Dict[str, float] = {}
        self._dirty = False
        self._pruned_at = 0.0
        self.off_tried: Dict[str, float] = {}        # 钱包 → 上次去查官方曲线的时刻
        self.final_pending: "set[str]" = set()       # 本地 1~3 点：昨天还缺 0 点终值、要补查的钱包
        self._ondemand: Deque[float] = deque()       # 详情页现查官方数的时刻（限频）
        self._inflight_wallets: "set[str]" = set()
        self._inspect_cache: "OrderedDict[str, Tuple[float, Dict[str, Any]]]" = OrderedDict()
        self._inspect_jobs: Dict[str, "asyncio.Task[None]"] = {}
        self._inspect_starts: Deque[float] = deque()
        # 市场持有者分析缓存与任务
        self._market_cat_cache: "OrderedDict[str, Tuple[float, Dict[str, Any]]]" = OrderedDict()
        self._market_cat_404_cache: "OrderedDict[str, float]" = OrderedDict()
        self._market_siblings_cache: "OrderedDict[str, Tuple[float, Dict[str, Any], List[Dict[str, Any]]]]" = OrderedDict()
        self._market_detail_cache: "OrderedDict[int, Tuple[float, Dict[str, Any]]]" = OrderedDict()
        self._market_stats_cache: "OrderedDict[int, Tuple[float, Dict[str, Any]]]" = OrderedDict()
        self._sub_stats_ver = 0
        self._market_states: "OrderedDict[int, Dict[str, Any]]" = OrderedDict()
        self._market_jobs: Dict[int, "asyncio.Task[None]"] = {}
        self._market_starts: Deque[float] = deque()
        self._pnl1_cache: "OrderedDict[str, Tuple[float, Optional[float], Optional[float], List[Tuple[int, float]]]]" = OrderedDict()
        self._pnl30_cache: "OrderedDict[str, Tuple[float, Optional[float], List[Tuple[int, float]], int]]" = OrderedDict()
        self._pnl_all_cache: "OrderedDict[str, Tuple[float, Optional[float], List[Tuple[int, float]]]]" = OrderedDict()
        self._pnl_404_cache: "OrderedDict[str, float]" = OrderedDict()
        self._pos_cache: "OrderedDict[Tuple[int, str], Tuple[float, Dict[str, Dict[str, Any]], bool]]" = OrderedDict()
        # 市场详情 404 的负缓存（刷新时清掉）
        self._market_detail_404_cache: "OrderedDict[int, float]" = OrderedDict()
        # 三条 PnL 曲线缓存每写一次 +1：市场分析应答缓存键靠它感知「别的任务刚好补到了同一个钱包的盈亏」
        self._pnl_ver = 0
        # 每个钱包按当前曲线缓存算好的各周期盈亏（键里带曲线对象本身、今天和周期列表，曲线一换就重算）
        self._pnl_vals_memo: "OrderedDict[str, Tuple[Any, ...]]" = OrderedDict()
        # 热门市场 / 子盘口本地账本汇总的短缓存
        self._hot_cache: Dict[int, Tuple[float, Dict[str, Any]]] = {}
        self._local_mkt_cache: "OrderedDict[int, Tuple[float, float, float]]" = OrderedDict()
        # 市场分析应答编码好的字节（原文 / gzip）：id(应答) → 缓存条目，条目里持有应答本身，id 不会被复用
        self._resp_enc: "OrderedDict[int, Dict[str, Any]]" = OrderedDict()
        # 同一天的旧快照并发读只读一次（single-flight）
        self._snapshot_loading: Dict[str, "asyncio.Future[DayData]"] = {}
        # 存盘时账本冻结：新成交先排队，结算和回补入账先等一等，存下来的账和"记到哪儿了"才对得上
        self._frozen = False
        self._held: Deque[Dict[str, Any]] = deque(maxlen=100000)
        self._applying = 0
        self._applying_slices: "set[Tuple[int, int]]" = set()   # 正在入账（已经不在待补列表里）的片
        self._slices_applied = 0
        self._save_lock = asyncio.Lock()
        self._sub_lock = threading.Lock()            # 读旧快照的线程也会登记细分
        self.persist_ok = self._prepare_dir()
        # 在 Railway 上却没挂 Volume：能写，但每次重新部署都清空，网页上提示一句
        self.ephemeral = self.persist_ok and storage_is_ephemeral(self.cfg.data_dir)
        if self.ephemeral:
            LOG.warning(
                "[board] 榜单目录 %s 不在 Volume 上：Railway 每次重新部署都会清空，之前几天的榜单和"
                "异常地址的账会丢，重启后还要从头补当天的成交。在 Railway 里给这个服务挂一个 Volume，"
                "挂载路径填 %s", self.cfg.data_dir, volume_hint(self.cfg.data_dir),
            )
        if load_state and self.persist_ok:
            self._load_state()
        if plan:
            # 必须在第一条实时成交进来之前定好回补范围：实时成交会推高 watermark，晚了会被当成续跑
            self.plan_backfill(time.time())

    # ------------------------------------------------------------ 小工具

    def _warn(self, key: str, msg: str, *args: Any) -> None:
        """同一类警告每 5 分钟最多打一次。"""
        now = time.monotonic()
        if now - self._warned.get(key, -1e9) >= 300:
            self._warned[key] = now
            LOG.warning(msg, *args)

    def _sub_id(self, group: str, sub: str) -> int:
        key = f"{group}|{sub}"
        idx = self.sub_index.get(key)
        if idx is None:
            with self._sub_lock:
                idx = self.sub_index.get(key)
                if idx is None:
                    self.sub_keys.append(key)
                    idx = self.sub_index[key] = len(self.sub_keys) - 1
        return idx

    def _day_stats(self, day: str, today: Optional[str] = None) -> Optional[Dict[str, List[Any]]]:
        """这一天的明细表；太老的日子（不在内存窗口里）返回 None。"""
        stats = self.days.get(day)
        if stats is not None:
            return stats
        today = today or self.clock.day(time.time())
        if day < DayClock.shift(today, -(DAYS_IN_MEMORY - 1)) or day > DayClock.shift(today, 1):
            return None
        stats = self.days[day] = {}
        return stats

    async def _get(self, path: str, params: Optional[Dict[str, Any]], bucket: _Bucket) -> Optional[httpx.Response]:
        try:
            resp = await asyncio.wait_for(
                self.client.get(f"{self.cfg.api_base}{path}", params=params, headers=self.headers),
                timeout=20.0,
            )
        except Exception as exc:  # 网络问题：调用方当这次没拿到，过一会儿再试
            self._warn(f"net:{path[:12]}", "[board] 请求 %s 网络异常：%s", path.split("?")[0][:40], type(exc).__name__)
            return None
        bucket.observe(resp)
        return resp

    # ------------------------------------------------------------ 入账

    def ingest_live(self, ev: Dict[str, Any]) -> None:
        """监控每拉到一条新成交就调一次（同步，在事件循环里）。出任何错只记日志，不影响告警。"""
        if self._frozen:
            self._held.append(ev)
            return
        try:
            ts = self._ingest_row(ev, live=True)
            if ts is not None:
                self.stats["live_rows"] += 1
        except Exception:
            LOG.debug("[board] 记账出错", exc_info=True)
            self._warn("ingest", "[board] 有成交记账出错，已跳过（详情见 DEBUG 日志）")

    def _needs_dedupe(self, ts: float) -> bool:
        """这条成交可能被记过两次吗：落在"上次实时入账的末尾"或"这次实时入账的开头"附近的才可能。"""
        return any(lo <= ts <= hi for lo, hi in self.dedupe_windows)

    def _seen_before(self, key: str, ts: float) -> bool:
        if key in self.recent:
            self.stats["dup_rows"] += 1
            return True
        self.recent[key] = ts
        if len(self.recent) > 60000:
            self.recent.popitem(last=False)
        return False

    def _ingest_row(self, ev: Dict[str, Any], *, live: bool) -> Optional[float]:
        if not isinstance(ev, dict):
            return None
        ts = epoch_of(ev.get("executedAt"))
        key = row_key(ev)
        market = ev.get("market") if isinstance(ev.get("market"), dict) else None
        if ts is None or not key or market is None or market.get("id") is None:
            self.stats["bad_rows"] += 1
            return None
        if live and ts < self.live_from - LIVE_OVERLAP_SEC:
            # 启动前十分钟以外的成交：回补会把它记上（回补那边只在重叠段里查重），这里再记就重复了
            self.stats["old_live_rows"] += 1
            return None
        if (live or self._needs_dedupe(ts)) and self._seen_before(key, ts):
            return None
        fills = match_fills(ev)
        if fills is None:
            self.stats["bad_rows"] += 1
            return None
        self._apply(ts, market, fills)
        self.stats["rows"] += 1
        if live and ts > self.watermark:
            self.watermark = ts
        return ts

    def _thaw(self) -> None:
        self._frozen = False
        while self._held and not self._frozen:
            self.ingest_live(self._held.popleft())

    def _market(self, raw: Dict[str, Any], ts: float) -> Market:
        mid = int(raw.get("id"))
        m = self.markets.get(mid)
        if m is None:
            m = self.markets[mid] = Market(mid)
            m.title = " ".join(str(raw.get("question") or raw.get("title") or "").split())[:160]
            m.slug = str(raw.get("categorySlug") or "")
            m.variant = str(raw.get("marketVariant") or "")
            m.series = str(raw.get("seriesSlug") or "")
            m.created = epoch_of(raw.get("createdAt")) or 0.0
            cached = self.cats.get(m.slug)
            group, sub, need = classify_market(raw)
            if need and cached:
                group, sub, need = cached[0], cached[1], False
            m.group, m.sub, m.need_tags = group, sub, need
            if need and m.slug:
                self.tag_queue[m.slug] = None
            window = series_window(raw)
            m.window_start, m.window_end = window if window else (None, None)
            m.live_from = (
                m.window_start
                if m.window_start is not None
                else market_live_from(raw, group=m.group, created=m.created, cat_starts_at=self.cat_starts.get(m.slug))
            )
            if m.live_from is None and m.group in ("sports", "esports") and m.slug and m.slug not in self.cat_starts:
                self.tag_queue[m.slug] = None
            m.first_obs = ts
            # 系列市场到点就查结算；别的市场 10 分钟后第一次查，之后越查越稀
            m.next_check = (m.window_end + 3.0) if m.window_end else ts + 600.0
        else:
            if ts < m.first_obs:
                m.first_obs = ts
            if m.live_from is None:
                lf = market_live_from(raw, group=m.group, created=m.created, cat_starts_at=self.cat_starts.get(m.slug))
                if lf is not None:
                    m.live_from = lf
        return m

    def _apply(self, ts: float, raw_market: Dict[str, Any], fills: List[Fill]) -> None:
        m = self._market(raw_market, ts)
        if m.booked:
            # 结过账的市场又冒出成交（接口晚入库到结算之后，实际几乎不会有）：不再进账
            self.stats["late_rows"] += 1
            return
        day = self.clock.day(ts)
        stats = self._day_stats(day)
        sub_id = self._sub_id(m.group, m.sub) if stats is not None else 0
        # 短涨跌盘开盘前一小时以上的成交：吃单方（match_fills 放在最后一个）是买进的话，记"提前下注"
        lead = 0.0
        if m.window_start and m.window_end and m.window_end - m.window_start <= EARLY_MAX_WINDOW_SEC:
            lead = m.window_start - ts
        phase_slot = -1 if m.live_from is None else (SUB_PRE if ts < m.live_from else SUB_LIVE)
        taker_at = len(fills) - 1
        for i, (wallet, disp, token, d_shares, d_cash, vol) in enumerate(fills):
            if not wallet:
                continue
            key = (wallet, m.id)
            pos = self.pos.get(key)
            if pos is None:
                pos = self.pos[key] = Pos(ts)
                m.wallets.add(wallet)
            pos.cash += d_cash
            pos.shares[token] = pos.shares.get(token, 0.0) + d_shares
            pos.vol += vol
            m.vol += vol
            pos.n += 1
            if ts < pos.first:
                pos.first = ts
            if wallet not in self.names:
                self.names[wallet] = disp
            if stats is not None:
                row = stats.get(wallet)
                if row is None:
                    row = stats[wallet] = _new_day_stat()
                row[VOL] += vol
                row[NUM] += 1
                sub = row[SUBS].get(sub_id)
                if sub is None:
                    sub = row[SUBS][sub_id] = _new_sub()
                sub[SUB_VOL] += vol
                sub[SUB_NUM] += 1
                if phase_slot >= 0:
                    if len(sub) < 7:
                        sub.extend([0.0] * (7 - len(sub)))
                    sub[phase_slot] += vol
            if lead >= EARLY_LEAD_SEC and i == taker_at and d_shares > 0:
                first_early = pos.early <= 0.0
                pos.early = max(pos.early, lead)
                if stats is not None:
                    e = _early_of(stats[wallet])
                    e[E_VOL] += vol
                    if first_early:
                        e[E_N] += 1
                        e[E_LEAD] += lead
                        e[E_SUBS][sub_id] = e[E_SUBS].get(sub_id, 0) + 1
                        ex = e[E_EX]
                        ex.append([m.window_start, round(lead), m.id])
                        if len(ex) > EARLY_EXAMPLES:
                            del ex[0]
        if stats is not None and taker_at >= 1:
            self._wash_legs(ts, m, fills, stats, day, sub_id)
        self._dirty = True

    def _wash_legs(self, ts: float, m: Market, fills: List[Fill], stats: Dict[str, List[Any]], day: str,
                   sub_id: int) -> None:
        """对倒：吃单方和每个挂单方之间的这一腿。自己和自己成交的当场记；两人之间的排进队，
        按成交时间的先后配（_wash_match）。"""
        t_wallet, _, t_token, t_d, _, _ = fills[-1]
        if not t_wallet or not t_token:
            return
        t_sign = 1.0 if t_d > 0 else -1.0
        if m.tok0 is None:
            m.tok0 = t_token
        tok0 = m.tok0
        q = self._wash_q
        same = self._wash_str
        for wallet, _, token, d, _, vol in fills[:-1]:
            shares = abs(d)
            if not wallet or shares <= 0.0:
                continue
            # 吃单方这一腿的现金：同一个选项按挂单价；对家是另一个选项（铸造 / 合并）按 1 − 挂单价
            t_cash = vol if token == t_token else max(0.0, shares - vol)
            if wallet == t_wallet:
                self._wash_record(stats, wallet, "", t_cash + vol, m.id, sub_id)
                continue
            if wallet < t_wallet:
                a, a_tok, a_d, a_cash, b, b_cash = wallet, token, d, vol, t_wallet, t_cash
            else:
                a, a_tok, a_d, a_cash, b, b_cash = t_wallet, t_token, t_sign * shares, t_cash, wallet, vol
            d_exp = a_d if a_tok == tok0 else -a_d
            heapq.heappush(q, (ts, self._wash_seq, m.id, sub_id, same.setdefault(day, day),
                               same.setdefault(a, a), same.setdefault(b, b), d_exp, a_cash, b_cash))
            self._wash_seq += 1
        if len(same) > 50000:
            same.clear()

    def _wash_limit(self, now: float) -> float:
        """排队的腿现在能配到哪儿（不含）：回补还没补到的最早那片之前，并且给实时成交留出晚到的余量。
        最早那片 WASH_STALL_SEC 都没补上（接口一直拉不下来这一段）就不等它了：等它补上，它的腿照样配，
        只是排在后面配。"""
        limit = now - WASH_REORDER_SEC
        frontier = self._backfill_frontier()
        if frontier == -math.inf:
            return limit
        mono = time.monotonic()
        if frontier != self._wash_front[0]:
            self._wash_front = (frontier, mono)
        elif mono - self._wash_front[1] > WASH_STALL_SEC:
            self._warn("washstall", "[board] 回补卡在 %s 那一片超过 %d 分钟：对倒配对先不等它",
                       self.clock.local(frontier).strftime("%m-%d %H:%M"), WASH_STALL_SEC // 60)
            return limit
        return min(limit, frontier)

    def _wash_drain(self, limit: float, budget: int = sys.maxsize) -> int:
        """按成交时间顺序配掉排在 limit 之前的腿，最多 budget 个，返回配了几个。"""
        q = self._wash_q
        days = self.days
        n = 0
        while q and q[0][0] < limit and n < budget:
            ts, _, mid, sub_id, day, a, b, d_exp, a_cash, b_cash = heapq.heappop(q)
            # 那天已经移出内存（排队排得太久，几乎不会有）：敞口照样配，对倒记不上了
            self._wash_match(ts, mid, sub_id, days.get(day), a, b, d_exp, a_cash, b_cash)
            n += 1
        if len(q) < 1000:
            self._wash_str.clear()    # 平时队里只有最近二十秒的几百腿：不用一直攒着地址
        return n

    def wash_flush(self) -> int:
        """不管回补补到哪儿，把排队的腿全按时间顺序配掉。退出前存盘之前用（队不存盘）。"""
        return self._wash_drain(math.inf)

    async def _wash_loop(self, stop: asyncio.Event) -> None:
        """每秒把能配的腿配掉；一次配 WASH_DRAIN_CHUNK 个就让出事件循环（回补补完那一下队里有几万腿）。
        存盘冻结账本时不动。"""
        while not stop.is_set():
            await _sleep_or_stop(stop, 1.0)
            while not self._frozen and self._wash_drain(self._wash_limit(time.time()), WASH_DRAIN_CHUNK) >= WASH_DRAIN_CHUNK:
                await asyncio.sleep(0)

    def _wash_match(self, ts: float, mid: int, sub_id: int, stats: Optional[Dict[str, List[Any]]],
                    a: str, b: str, d_exp: float, a_cash: float, b_cash: float) -> None:
        """两人之间在这个市场的敞口往回倒的那部分记成对倒，金额 = 倒回去的这部分在这一腿的现金 +
        当初开出这部分敞口时的现金（按比例），两边各记各的。价格可能很极端（一边 0.999、一边 0.001
        来回倒，等于把钱从一个钱包挪到另一个），所以两头都按实价算。要按成交时间的先后调。"""
        key = hash((a, b, mid))
        e = self.pair_net.get(key)
        if e is not None and ts - e[1] > WASH_PAIR_TTL_SEC:
            e = None              # 停手一小时以上：之前的敞口不再往回配，从这一腿重新开
        if e is None:
            self.pair_net[key] = [d_exp, ts, a_cash, b_cash]
            return
        net = e[0]
        if net * d_exp < 0.0:
            back = min(abs(d_exp), abs(net))
            f_leg, f_open = back / abs(d_exp), back / abs(net)
            if stats is not None:
                self._wash_record(stats, a, b, f_leg * a_cash + f_open * e[2], mid, sub_id)
                self._wash_record(stats, b, a, f_leg * b_cash + f_open * e[3], mid, sub_id)
            e[2] -= f_open * e[2]
            e[3] -= f_open * e[3]
            if f_leg < 1.0:     # 倒过了头：多出来的部分反方向重新开
                e[2] += (1.0 - f_leg) * a_cash
                e[3] += (1.0 - f_leg) * b_cash
        else:
            e[2] += a_cash
            e[3] += b_cash
        net += d_exp
        if abs(net) < 1e-6:
            del self.pair_net[key]
        else:
            e[0] = net
            if ts > e[1]:
                e[1] = ts

    @staticmethod
    def _wash_record(stats: Dict[str, List[Any]], wallet: str, partner: str, amount: float, mid: int, sub_id: int) -> None:
        """记一笔对倒；partner 为空 = 自成交。"""
        if amount <= 0.0:
            return
        row = stats.get(wallet)
        if row is None:
            row = stats[wallet] = _new_day_stat()
        w = _wash_of(row)
        w[W_VOL] += amount
        w[W_N] += 1
        if partner:
            w[W_PART][partner] = w[W_PART].get(partner, 0.0) + amount
        else:
            w[W_SELF] += amount
        w[W_SUBS][sub_id] = w[W_SUBS].get(sub_id, 0.0) + amount
        ex = w[W_EX]
        if not ex or ex[-1] != mid:
            if mid in ex:
                ex.remove(mid)
            ex.append(mid)
            if len(ex) > WASH_EXAMPLES:
                del ex[0]

    def _sweep_pairs(self, now: float) -> int:
        """删掉停手太久的两人敞口，省内存（配对时自己也会核对停手多久）。按"已经配到哪儿"算：
        回补没补完的那段、还在排队的腿，之后都可能接得上。"""
        horizon = self._wash_limit(now)
        if self._wash_q:
            horizon = min(horizon, self._wash_q[0][0])
        cutoff = horizon - WASH_PAIR_TTL_SEC
        dead = [k for k, e in self.pair_net.items() if e[1] < cutoff]
        for k in dead:
            del self.pair_net[k]
        return len(dead)

    # ------------------------------------------------------------ 结账

    def _market_complete(self, m: Market) -> bool:
        """这个市场的成交是不是从头都记全了。记全了的，卖得比买得多的账（负份额）也照结。"""
        if not self.coverage_from:
            return False
        if m.window_end:
            # 系列市场只在这一档附近交易：第一笔成交离覆盖起点够远，就说明之前没漏
            return m.first_obs - self.coverage_from >= 120.0
        return m.created >= self.coverage_from

    def _book(self, m: Market, payouts: Dict[str, float], resolved_at: float) -> None:
        """市场结算：每个还挂着账的钱包算出这个市场的结果，记到结算那天。"""
        day = self.clock.day(resolved_at)
        stats = self._day_stats(day)
        complete = self._market_complete(m)
        sub_id = self._sub_id(m.group, m.sub)
        for wallet in list(m.wallets):
            pos = self.pos.pop((wallet, m.id), None)
            if pos is None:
                continue
            if not complete and any(q < -1e-6 for q in pos.shares.values()):
                # 没记全的市场里卖得比买得多：分不清是拆分了份额，还是 bot 开始记账之前就有的仓位，不算
                self.stats["skipped_positions"] += 1
                continue
            result = pos.cash + sum(q * payouts.get(tok, 0.0) for tok, q in pos.shares.items())
            if stats is None:
                continue
            row = stats.get(wallet)
            if row is None:
                row = stats[wallet] = _new_day_stat()
            sub = row[SUBS].get(sub_id)
            if sub is None:
                sub = row[SUBS][sub_id] = _new_sub()
            row[PNL] += result
            sub[1] += result
            if result > RESULT_FLAT:
                row[WIN] += 1
                sub[2] += 1
            elif result < -RESULT_FLAT:
                row[LOSS] += 1
                sub[3] += 1
            else:
                row[FLAT] += 1
            if pos.early > 0.0:
                p_win = null_win_prob(pos.cash, pos.shares, payouts)
                if p_win is not None:
                    e = _early_of(row)
                    e[E_RN] += 1
                    e[E_RPNL] += result
                    e[E_RP] += p_win
                    if result > RESULT_FLAT:
                        e[E_RW] += 1
            results = row[RES]
            results.append((resolved_at, m.id, round(result, 4), round(pos.vol, 2)))
            if len(results) > 2 * RESULTS_KEEP:
                results.sort(key=lambda x: -abs(x[2]))
                del results[RESULTS_KEEP:]
        m.wallets.clear()
        m.vol = 0.0
        m.booked = True
        m.payouts = payouts
        m.resolved_at = resolved_at
        self.titles[m.id] = (m.title, m.slug, sub_id)
        self.titles.move_to_end(m.id)
        while len(self.titles) > TITLES_KEEP:
            self.titles.popitem(last=False)
        self.stats["booked"] += 1
        self._dirty = True

    def _backfill_frontier(self) -> float:
        """回补还没记完的片里最早的起点（秒）：在这之前的成交都已经记进来了。"""
        los = [lo for lo, _ in self.backfill_slices]
        los.extend(lo for lo, _ in self._applying_slices)
        return min(los) / 1000.0 if los else -math.inf

    def _can_book(self, m: Market, frontier: Optional[float] = None) -> bool:
        """这个市场现在能不能结账。回补做完了就都能结；回补还在做时，只有涨跌系列市场能先结：
        它的成交都在这一档结束之前，结算时刻落在"已经记完"的那段里，它在覆盖范围里的成交就全记进来了。
        别的市场（体育、政治……）说不准什么时候还有成交，等回补做完再结。
        frontier：调用方一轮里算好的 _backfill_frontier()（几千个市场逐个算要遍历几千遍待补列表）。"""
        if self.booking_ready:
            return True
        if not m.window_end or m.payouts is None:
            return False
        if frontier is None:
            frontier = self._backfill_frontier()
        return max(m.window_end, m.resolved_at) + BOOK_MARGIN_SEC < frontier

    async def _book_ready_markets(self) -> None:
        """已经知道结果、还没记账的市场记上。回补刚做完时一下子有几千个市场、几十万笔持仓要结，
        一口气记完会卡住事件循环一两秒（正好赶上的告警跟着慢），所以每记大约 CHUNK 笔持仓让出一次。
        一个市场总是一次记完：存盘冻结账本时，账里不会有记了一半的市场。"""
        done = 0
        frontier = self._backfill_frontier()
        for m in list(self.markets.values()):
            if self._frozen:
                return   # 正在存盘：剩下的等下一轮（2 秒后）再记
            if m.payouts is None or m.booked or not self._can_book(m, frontier):
                continue
            done += len(m.wallets) + 1
            self._book(m, m.payouts, m.resolved_at)
            if done >= CHUNK:
                done = 0
                await asyncio.sleep(0)
                frontier = self._backfill_frontier()   # 让出的这一下可能又补完了几片

    @staticmethod
    def payouts_of(detail: Dict[str, Any]) -> Optional[Dict[str, float]]:
        """市场详情 → 每个选项的兑付（赢的 1、输的 0、五五开各 0.5）；还没结算返回 None。"""
        if str(detail.get("status") or "").upper() != "RESOLVED":
            return None
        outcomes = [o for o in (detail.get("outcomes") or []) if isinstance(o, dict)]
        won = [o for o in outcomes if str(o.get("status") or "").upper() == "WON"]
        if not won:
            return None
        share = 1.0 / len(won)
        out: Dict[str, float] = {}
        for o in outcomes:
            token = _token_of(o)
            if token:
                out[token] = share if o in won else 0.0
        return out or None

    async def _check_market(self, m: Market) -> None:
        await self.pace_resolve.wait()
        self.stats["resolve_checks"] += 1
        resp = await self._get(f"/v1/markets/{m.id}", None, self.bucket_other)
        now = time.time()
        payouts = None
        if resp is not None and resp.status_code == 200:
            try:
                detail = (resp.json() or {}).get("data") or {}
            except ValueError:
                detail = {}
            payouts = self.payouts_of(detail) if isinstance(detail, dict) else None
            if payouts is not None:
                m.payouts = payouts
                m.resolved_at = epoch_of(detail.get("resolvedAt")) or now
                if not self._frozen and not m.booked and self._can_book(m):
                    self._book(m, payouts, m.resolved_at)
                return
        elif resp is not None and resp.status_code == 404 and not self._frozen:
            # 市场没了：挂着的账没法结，丢掉
            for wallet in list(m.wallets):
                self.pos.pop((wallet, m.id), None)
            m.wallets.clear()
            m.vol = 0.0
            m.booked = True
            return
        m.checks += 1
        if m.window_end:
            step = (10, 20, 30, 60, 120, 300, 600)[min(m.checks - 1, 6)]
        else:
            step = (900, 1800, 3600)[min(m.checks - 1, 2)]
        m.next_check = now + step

    async def _resolve_loop(self, stop: asyncio.Event) -> None:
        inflight: "set[asyncio.Task[None]]" = set()
        while not stop.is_set():
            now = time.time()
            if len(inflight) < 4:
                due = sorted(
                    (m for m in self.markets.values()
                     if m.wallets and not m.booked and m.payouts is None and m.next_check <= now),
                    key=lambda m: m.next_check,
                )[: 8 - len(inflight)]
                for m in due:
                    m.next_check = now + 30.0  # 在途时别被再挑一次
                    task = asyncio.create_task(self._check_market(m))
                    inflight.add(task)
                    task.add_done_callback(inflight.discard)
            await self._book_ready_markets()
            self._prune_markets(now)
            await _sleep_or_stop(stop, 2.0)
        for task in inflight:
            task.cancel()

    def _prune_markets(self, now: float) -> None:
        # 结过账、没人挂账的市场只留一阵（晚到的成交能认出它结过了），之后删掉；一分钟扫一次。
        # 挂了 60 天还没结算的市场（长期政治盘之类）也放弃，免得账越攒越多
        if now - self._pruned_at < 60.0 or self._frozen:
            return
        self._pruned_at = now
        for mid, m in list(self.markets.items()):
            if m.booked and not m.wallets and now - (m.resolved_at or now) > 6 * 3600:
                del self.markets[mid]
            elif not m.booked and m.wallets and now - m.first_obs > 60 * 86400:
                for wallet in m.wallets:
                    self.pos.pop((wallet, mid), None)
                del self.markets[mid]

    # ------------------------------------------------------------ 分类标签

    async def _tags_loop(self, stop: asyncio.Event) -> None:
        while not stop.is_set():
            if not self.tag_queue:
                await _sleep_or_stop(stop, 2.0)
                continue
            slug = next(iter(self.tag_queue))
            await self.pace_tags.wait()
            resp = await self._get(f"/v1/categories/{quote(slug, safe='')}", None, self.bucket_other)
            tags = None
            starts_at: Optional[float] = None
            if resp is not None and resp.status_code == 200:
                try:
                    cat_data = (resp.json() or {}).get("data") or {}
                    tags = cat_data.get("tags")
                    starts_at = _cat_start_ts(cat_data)
                except (ValueError, AttributeError):
                    tags = None
                    starts_at = None
            if resp is None or resp.status_code >= 500 or resp.status_code == 429:
                await _sleep_or_stop(stop, 30.0)
                continue
            self.tag_queue.pop(slug, None)
            tagged = classify_tags(tags) if tags is not None else None
            self.cat_starts[slug] = starts_at if (starts_at is not None and starts_at > 0) else 0.0
            if len(self.cat_starts) > 20000:
                self.cat_starts.pop(next(iter(self.cat_starts)))
            for m in self.markets.values():
                if m.slug == slug:
                    if m.need_tags:
                        group, sub, _ = classify_market(
                            {"marketVariant": m.variant, "seriesSlug": m.series}, tags if tags is not None else [],
                        )
                        m.group, m.sub, m.need_tags = group, sub, False
                    if m.live_from is None and starts_at is not None:
                        lf = market_live_from(
                            {"marketVariant": m.variant, "seriesSlug": m.series, "categorySlug": m.slug},
                            group=m.group, created=m.created, cat_starts_at=starts_at,
                        )
                        if lf is not None:
                            m.live_from = lf
            if tagged:
                self.cats[slug] = tagged
                if len(self.cats) > 20000:
                    self.cats.pop(next(iter(self.cats)))

    # ------------------------------------------------------------ 回补

    def plan_backfill(self, now: float) -> None:
        """定下启动时要补哪段：续跑就从上次实时入账的位置往后补，首次就补到当天 0 点前 2 小时。
        只在启动时调一次（构造函数里），之后再调不做事。

        上次进程留下没补完的片也接着补；但和上次实时入账重叠的那几片（上次刚启动时的
        十分钟左右）不补了：那段里实时记过的成交分不出来，补了会重复记。新片一般最先补完，
        实际很少走到这一步；走到了就把"记全了"的起点挪到这段之后。"""
        if self.live_from:
            return
        limit_from = now - self.cfg.backfill_hours * 3600
        pending = list(self.backfill_slices)
        if self.watermark and self.watermark >= limit_from:
            start = self.watermark - EDGE_KEEP_SEC   # 和上次接上：多补一分钟，靠去重键对齐
            if not self.coverage_from:
                self.coverage_from = start
            self.dedupe_windows.append((start - 1.0, self.watermark + 1.0))
            if self.prev_live_from:
                cut = int((self.prev_live_from - 600.0) * 1000)
                dropped = [s for s in pending if s[1] > cut]
                pending = [s for s in pending if s[1] <= cut]
                if dropped:
                    self.coverage_from = max(self.coverage_from, max(hi for _, hi in dropped) / 1000.0)
                    LOG.warning("[board] 上次回补没做完、又和上次实时入账重叠的 %d 片不补了", len(dropped))
        else:
            if self.watermark:
                LOG.warning(
                    "[board] 停机超过 %.0f 小时，接不上了：没结的账清空，从 %.0f 小时前重新补",
                    self.cfg.backfill_hours, self.cfg.backfill_hours,
                )
            self.pos.clear()
            for m in self.markets.values():
                m.wallets.clear()
                m.vol = 0.0      # 持仓清空了，市场成交额也从头记（这些市场没结账，重新补的成交还会进来）
            pending = []
            start = max(limit_from, self.clock.midnight(self.clock.day(now)) - 2 * 3600)
            self.coverage_from = start
        self.live_from = now
        # 这次实时入账的开头和回补的最新一片重叠（首轮轮询拉到的、入库晚的）
        self.dedupe_windows.append((now - LIVE_OVERLAP_SEC, math.inf))

        def edge(t: float) -> int:
            # 边界落在半秒上：成交时间都是整秒，不会正好压在边界上被两片都算或者都漏
            return int(math.floor(t)) * 1000 + 500

        lo_ms, hi_ms = edge(start), edge(now)
        slices: List[Tuple[int, int]] = []
        hi = hi_ms
        while hi > lo_ms:  # 10 分钟一片
            lo = max(lo_ms, hi - BACKFILL_SLICE_SEC * 1000)
            slices.append((lo, hi))
            hi = lo
        # 顺序：和这次实时入账重叠的最新一两片先补（中途重启的话，剩下的片不会和这次的实时入账
        # 重叠，下次接着补不用丢）；其余从旧到新补，补完一段，这段里结算的涨跌市场当场结账，
        # 没结的持仓不会越攒越多（首次部署补一天多，全攒到最后结要多占几百 MB 内存）
        overlap_ms = (now - LIVE_OVERLAP_SEC) * 1000
        first = [sl for sl in slices if sl[1] > overlap_ms]
        self.backfill_slices = first + sorted(sl for sl in slices + pending if sl not in first)
        self.backfill_total = len(self.backfill_slices)
        if not self.backfill_slices:
            self.booking_ready = True

    async def _fetch_slice(self, lo_ms: int, hi_ms: int) -> Optional[List[Tuple[float, Dict[str, Any], List[Fill]]]]:
        """拉一片时间段里的全部成交，先拆好账、不入账；任何一页失败就整片作废，过会儿重拉。"""
        out: List[Tuple[float, Dict[str, Any], List[Fill]]] = []
        after: Optional[str] = None
        for _ in range(400):
            await self.pace_backfill.wait()
            params: Dict[str, Any] = {"first": MATCHES_PAGE_MAX, "executedAfter": lo_ms, "executedBefore": hi_ms}
            if after:
                params["after"] = after
            resp = await self._get("/v1/orders/matches", params, self.bucket_matches)
            if resp is None or resp.status_code != 200:
                return None
            try:
                body = await asyncio.to_thread(json.loads, resp.content)
            except ValueError:
                return None
            rows = body.get("data") if isinstance(body, dict) else None
            if not isinstance(rows, list):
                return None
            for ev in rows:
                if not isinstance(ev, dict):
                    continue
                ts = epoch_of(ev.get("executedAt"))
                market = ev.get("market")
                fills = match_fills(ev)
                if ts is None or not isinstance(market, dict) or fills is None:
                    self.stats["bad_rows"] += 1
                    continue
                # 市场对象有 3KB 多，只留记账要用的几个字段（含 speedBump 以保留官方开赛/滚球时刻）
                slim = {k: market.get(k) for k in (
                    "id", "question", "title", "categorySlug", "marketVariant", "seriesSlug", "createdAt", "speedBump")}
                out.append((ts, {"settlementId": ev.get("settlementId"), "transactionHash": ev.get("transactionHash"),
                                 "taker": {"hash": (ev.get("taker") or {}).get("hash")}, "market": slim}, fills))
            after = body.get("cursor")
            if not after or len(rows) < MATCHES_PAGE_MAX:
                return out
        return out

    async def _apply_slice(self, sl: Tuple[int, int], rows: List[Tuple[float, Dict[str, Any], List[Fill]]]) -> None:
        """一片入账。分块做、块间让出事件循环（一片几千条，一口气记完要卡几十毫秒）。
        存盘要等入账中的片做完；片先从待补列表里拿掉，万一中途被取消（退出时），宁可少记这一片也不重复记。"""
        while self._frozen:
            await asyncio.sleep(0.05)
        # 接口按时间倒序给：倒过来按先后记（同一秒里的也是），再稳妥地按时间排一遍（已经有序时几乎不花时间）
        rows.reverse()
        rows.sort(key=lambda r: r[0])
        self._applying += 1
        self._applying_slices.add(sl)
        try:
            with contextlib.suppress(ValueError):
                self.backfill_slices.remove(sl)
            for i in range(0, len(rows), CHUNK):
                if i:
                    await asyncio.sleep(0)
                for ts, ev, fills in rows[i:i + CHUNK]:
                    if self._needs_dedupe(ts) and self._seen_before(row_key(ev), ts):
                        continue
                    try:
                        self._apply(ts, ev["market"], fills)
                    except (TypeError, ValueError, KeyError):
                        self.stats["bad_rows"] += 1
                        continue
                    self.stats["rows"] += 1
                    self.stats["backfill_rows"] += 1
            self._dirty = True
            self._slices_applied += 1
            if self._slices_applied % 6 == 0:
                settle_gc()
        finally:
            self._applying -= 1
            self._applying_slices.discard(sl)

    async def _backfill_loop(self, stop: asyncio.Event) -> None:
        if not self.backfill_slices:
            self.booking_ready = True
            return
        self.backfill_running = True
        started = time.monotonic()
        LOG.info(
            "[board] 开始回补成交：%s 到现在，共 %d 片（每片 10 分钟）",
            self.clock.local(min(lo for lo, _ in self.backfill_slices) / 1000).strftime("%m-%d %H:%M"),
            len(self.backfill_slices),
        )
        sem = asyncio.Semaphore(3)

        async def one(sl: Tuple[int, int]) -> None:
            # 自己兜住所有异常：gather 不会替别的片收尾，一片抛出去整个回补重启就会把同一片记两遍
            while not stop.is_set():
                try:
                    async with sem:
                        rows = await self._fetch_slice(*sl)
                except asyncio.CancelledError:
                    raise
                except Exception:
                    LOG.debug("[board] 回补拉取出错", exc_info=True)
                    self._warn("bf-fetch", "[board] 回补拉取出错（详情见 DEBUG 日志），10 秒后重试")
                    rows = None
                if rows is not None:
                    try:
                        await self._apply_slice(sl, rows)
                    except asyncio.CancelledError:
                        raise
                    except Exception:
                        # 已经入了一部分，重来会重复记：这一片剩下的不要了
                        LOG.exception("[board] 回补入账出错，这一片剩下的跳过")
                    return
                await _sleep_or_stop(stop, 10.0)

        try:
            await asyncio.gather(*(one(sl) for sl in list(self.backfill_slices)))
        finally:
            self.backfill_running = False
        if stop.is_set():
            return
        self.booking_ready = True
        LOG.info(
            "[board] 回补完成：%d 条成交，用时 %.0fs；开始结算这段时间里到期的市场",
            self.stats["backfill_rows"], time.monotonic() - started,
        )
        await self._book_ready_markets()
        # 不做完整回收：回补过程中每 6 片已经冻结过一次，这里只收拾最近新建的对象。
        # 完整回收要把几十万个账本对象从头扫一遍，首次部署补一天多的成交时要卡几百毫秒
        settle_gc()

    # ------------------------------------------------------------ 官方盈亏

    def _absorb_series(self, wallet: str, points: List[Dict[str, Any]], fetched_at: float) -> None:
        """一次 /pnl?period=1d 的结果记下来：各个本地 0 点的读数（只记已经稳定的点），
        再算出今天到现在 / 昨天全天的官方盈亏。

        曲线的点按小时，x 是这一小时的开始、y 是那一刻的累计盈亏；最后一个点的 y 是"现在"，
        还会变，所以 0 点那个点要等它不是最后一个点（过了 1 点）才算稳定。"""
        pts = sorted(
            (int(p["x"]), float(p["y"])) for p in points
            if isinstance(p, dict) and isinstance(p.get("x"), (int, float)) and isinstance(p.get("y"), (int, float))
            and math.isfinite(float(p["y"]))
        )
        if not pts:
            # 空曲线：接口说这个地址没有账户。成交里的签名地址不一定就是持仓的账户地址，
            # 当成"盈亏 0"会把真有盈亏的钱包压成 0，所以当没查到，继续显示估算值
            return
        today = self.clock.day(fetched_at)
        mids = {d: int(self.clock.midnight(d)) for d in (DayClock.shift(today, -2), DayClock.shift(today, -1), today)}
        store = self.off_mid.setdefault(wallet, {})
        live_y = pts[-1][1]
        xs = [x for x, _ in pts]
        short = len(pts) < 24  # 曲线比 1 天短：钱包是新近才开始交易的，之前的累计就是 0
        for mid in mids.values():
            if mid > fetched_at:
                continue
            if mid < xs[0]:
                if short:
                    store[mid] = 0.0
                continue
            i = bisect.bisect_right(xs, mid) - 1
            if i >= len(xs) - 1:
                continue  # 落在最后一个点（"现在"）上，还不稳定
            store[mid] = pts[i][1]
        for old in [m for m in store if m < mids[DayClock.shift(today, -2)] - 3 * 86400]:
            del store[old]
        for day, mid in mids.items():
            base = store.get(mid)
            if base is None or day < DayClock.shift(today, -(DAYS_IN_MEMORY - 1)):
                continue
            nxt = DayClock.shift(day, 1)
            if day == today:
                self.off_day.setdefault(day, {})[wallet] = (live_y - base, fetched_at, False)
                continue
            end_mid = int(self.clock.midnight(nxt))
            end = store.get(end_mid)
            if end is not None:
                self.off_day.setdefault(day, {})[wallet] = (end - base, float(end_mid), True)
        # 今天的小时曲线留给详情页画图（只留最近查过的一批钱包）
        mid_today = mids[today]
        curve = [(x, y) for x, y in pts if x >= mid_today]
        self.off_curve[wallet] = (fetched_at, curve)
        self.off_curve.move_to_end(wallet)
        while len(self.off_curve) > 5000:
            self.off_curve.popitem(last=False)
        self._dirty = True

    async def fetch_official(self, wallet: str) -> bool:
        await self.pace_pnl.wait()
        addr = self.names.get(wallet, wallet)
        resp = await self._get(f"/v1/account/{addr}/pnl", {"period": "1d"}, self.bucket_other)
        now = time.time()
        if resp is None:
            self.stats["pnl_errors"] += 1
            return False
        if resp.status_code == 404:
            return True
        if resp.status_code != 200:
            self.stats["pnl_errors"] += 1
            if resp.status_code in (401, 403):
                self._warn("pnl401", "[board] 查官方盈亏被拒（HTTP %s），检查 PREDICT_API_KEY", resp.status_code)
            return False
        try:
            points = ((resp.json() or {}).get("data") or {}).get("points") or []
        except (ValueError, AttributeError):
            self.stats["pnl_errors"] += 1
            return False
        while self._frozen:
            await asyncio.sleep(0.05)
        self._absorb_series(wallet, points if isinstance(points, list) else [], now)
        self.stats["pnl_fetches"] += 1
        return True

    async def _ranked(self, day: str, include: Callable[[List[Any], Any], bool]) -> Tuple[List[str], List[str]]:
        """某天里够格的钱包，分别按"盈亏绝对值"（有官方数用官方数）和成交额从大到小排。
        分块扫、块间让出事件循环；排序只比浮点数（全是 float 时 CPython 走快速比较）。"""
        stats = self.days.get(day) or {}
        off = self.off_day.get(day, {})
        keys = list(stats)
        wallets: List[str] = []
        pnl_key: List[float] = []
        vol_key: List[float] = []
        for i in range(0, len(keys), CHUNK):
            if i:
                await asyncio.sleep(0)
            for w in keys[i:i + CHUNK]:
                row = stats.get(w)
                if row is None:
                    continue
                o = off.get(w)
                if not include(row, o):
                    continue
                wallets.append(w)
                pnl_key.append(-abs(float(o[0] if o is not None else row[PNL])))
                vol_key.append(-float(row[VOL]))
        by_pnl = sorted(range(len(wallets)), key=pnl_key.__getitem__)
        await asyncio.sleep(0)
        by_vol = sorted(range(len(wallets)), key=vol_key.__getitem__)
        await asyncio.sleep(0)
        return [wallets[i] for i in by_pnl], [wallets[i] for i in by_vol]

    async def _rank_candidates(self, now: float) -> List[str]:
        """今天该盯着刷新官方盈亏的钱包，按关注度排：盈亏绝对值大的、成交额大的轮流排在前面。
        本地 1~3 点另外把昨天还没有终值的头部钱包插到最前面，把昨天的 0 点读数补稳。"""
        today = self.clock.day(now)
        merged: List[str] = []
        seen: "set[str]" = set()

        def eligible(row: List[Any], _off: Any) -> bool:
            return row[VOL] >= REFRESH_MIN_VOL or abs(row[PNL]) >= REFRESH_MIN_VOL

        self.final_pending = set()
        if 1 <= self.clock.local(now).hour < SNAPSHOT_HOUR:
            by_pnl, by_vol = await self._ranked(
                DayClock.shift(today, -1), lambda row, off: eligible(row, off) and not (off is not None and off[2]))
            pending = [w for pair in zip(by_pnl, by_vol) for w in pair][:3000]
            for w in pending:
                if w not in seen and len(seen) < 1500:
                    seen.add(w)
                    merged.append(w)
            self.final_pending = set(merged)
        by_pnl, by_vol = await self._ranked(today, eligible)
        for i, (a, b) in enumerate(zip(by_pnl, by_vol)):
            if i and i % CHUNK == 0:
                await asyncio.sleep(0)
            for w in (a, b):
                if w not in seen:
                    seen.add(w)
                    merged.append(w)
        return merged

    async def _official_loop(self, stop: asyncio.Event) -> None:
        inflight: "set[asyncio.Task[bool]]" = set()
        while not stop.is_set():
            if self._market_job_watched(time.time()):
                # 管理员正在做市场分析：后台榜的官方盈亏刷新先让出额度，市场分析完立刻恢复。
                # 只给最近 MARKET_ABANDON_SEC 秒内还有人轮询的任务让路：网页关掉后的残余任务不再卡住官方盈亏
                await _sleep_or_stop(stop, 0.5)
                continue
            now = time.time()
            if now - self.candidates_at >= 30.0:
                self.candidates = await self._rank_candidates(now)
                self.candidates_at = now
            if len(inflight) < PNL_CONCURRENCY:
                room = PNL_CONCURRENCY - len(inflight)
                # 本地 1 点以后，0 点那个点才稳定：昨天的头部钱包在这之后各补查一次（不管失败与否只查一次）
                stable_after = self.clock.midnight(self.clock.day(now)) + 3600 + 60
                finalizing = now >= stable_after and bool(self.final_pending)
                for rank, wallet in enumerate(self.candidates):
                    if room <= 0:
                        break
                    finalize = (finalizing and wallet in self.final_pending
                                and self.off_tried.get(wallet, 0.0) < stable_after)
                    if not finalize and self.off_due.get(wallet, 0.0) > now:
                        continue
                    if wallet in self._inflight_wallets:
                        continue
                    interval = next(sec for cap, sec in REFRESH_TIERS if rank < cap)
                    self.off_due[wallet] = now + interval
                    self.off_tried[wallet] = now
                    self._inflight_wallets.add(wallet)
                    task = asyncio.create_task(self.fetch_official(wallet))
                    inflight.add(task)
                    task.add_done_callback(inflight.discard)
                    task.add_done_callback(lambda _t, w=wallet: self._inflight_wallets.discard(w))
                    room -= 1
            await _sleep_or_stop(stop, 0.5)
        for task in inflight:
            task.cancel()

    # ------------------------------------------------------------ 日终、存盘

    async def _day_file_lines(self, day: str) -> Optional[List[str]]:
        """某天榜单的快照（JSON Lines：第一行表头，后面每行一块钱包）。分块编码、块间让出事件循环。
        结算结果里带上市场标题和细分，老日子的详情页不用再查。"""
        stats = self.days.get(day)
        if stats is None:
            return None
        off = self.off_day.get(day, {})
        keys = list(stats)
        lines: List[str] = []
        for i in range(0, len(keys), CHUNK_ROWS):
            if i:
                await asyncio.sleep(0)
            chunk: Dict[str, Any] = {}
            for wallet in keys[i:i + CHUNK_ROWS]:
                row = stats.get(wallet)
                if row is None or (row[VOL] < 1.0 and not (row[WIN] or row[LOSS] or row[FLAT])):
                    continue
                results = []
                for x in row[RES]:
                    title, slug, sid = self.titles.get(x[1]) or ("", "", -1)
                    results.append([x[0], x[1], x[2], x[3], title, slug, sid])
                wash = row[WASH] if len(row) > WASH else None
                if wash is not None and len(wash[W_PART]) > WASH_PARTNERS_KEEP:
                    top = sorted(wash[W_PART].items(), key=lambda kv: -kv[1])[:WASH_PARTNERS_KEEP]
                    wash = [*wash[:W_PART], dict(top), *wash[W_PART + 1:]]
                chunk[self.names.get(wallet, wallet)] = [
                    row[VOL], row[NUM], row[PNL], row[WIN], row[LOSS], row[FLAT], row[SUBS], results,
                    off.get(wallet), row[EARLY] if len(row) > EARLY else None, wash,
                ]
            if chunk:
                lines.append(_dumps({"rows": chunk}))
        head = {"v": 2, "day": day, "tz": self.clock.tz_name, "saved_at": time.time(),
                "coverage_from": self.coverage_from, "phase_since": self.phase_since, "subs": list(self.sub_keys)}
        return [_dumps(head), *lines]

    @staticmethod
    def _write_lines_gz(path: str, lines: List[str], level: int = 5) -> int:
        """在线程里跑：一行一行压缩写进临时文件（zlib 压缩时放开 GIL），写完原子地换掉旧文件。"""
        tmp = f"{path}.tmp"
        with open(tmp, "wb") as raw:
            with gzip.GzipFile(fileobj=raw, mode="wb", compresslevel=level, mtime=0) as out:
                for line in lines:
                    out.write(line.encode())
                    out.write(b"\n")
            raw.flush()
            os.fsync(raw.fileno())
        os.replace(tmp, path)
        return os.path.getsize(path)

    async def _write_day_file(self, day: str) -> None:
        lines = await self._day_file_lines(day)
        if lines is None:
            return
        try:
            size = await asyncio.to_thread(self._write_lines_gz, self._day_path(day), lines)
            LOG.info("[board] %s 的榜单已存盘（%d KB）", day, size // 1024)
        except OSError as exc:
            self._warn("snap", "[board] 存 %s 的榜单失败：%s", day, exc)
        self._snapshot_cache.pop(day, None)
        self._snapshot_loading.pop(day, None)     # 在途的旧文件读取读完也不进缓存

    async def _housekeeping_loop(self, stop: asyncio.Event) -> None:
        last_save = time.monotonic()
        while not stop.is_set():
            await _sleep_or_stop(stop, 30.0)
            if stop.is_set():
                return
            now = time.time()
            if not self._frozen:
                self._sweep_pairs(now)
            self._trim_caches(now)
            today = self.clock.day(now)
            yday = DayClock.shift(today, -1)
            if (self.persist_ok and self.clock.local(now).hour >= SNAPSHOT_HOUR and yday in self.days
                    and yday not in self.snapshots_done and self.booking_ready):
                await self._write_day_file(yday)
                self.snapshots_done.add(yday)
            old_days = [d for d in self.days if d < yday]
            for day in old_days:
                if self.persist_ok:
                    await self._write_day_file(day)   # 移出内存前把最终版本再存一次
                self.days.pop(day, None)
            for day in [d for d in self.off_day if d < yday]:
                del self.off_day[day]
            if old_days:
                self._prune_wallet_maps()
                settle_gc(full=True)
            self.snapshots_done = {d for d in self.snapshots_done if d >= DayClock.shift(today, -10)}
            if self.persist_ok and time.monotonic() - last_save >= SAVE_EVERY_SEC:
                last_save = time.monotonic()
                await self.save()
                await asyncio.to_thread(self._prune_files, today)
                settle_gc()

    def _trim_caches(self, now: float) -> None:
        """半分钟一次：把不会再用到的缓存放掉。这些缓存都有条数上限，但只按"最久没用"淘汰，
        用过一次的功能会一直占着内存（7 天的旧快照一百多 MB，几千个钱包的全历史盈亏曲线也是上百 MB）。

        释放本身也要时间（一天的快照几十万个小对象，一次放 7 天实测卡事件循环 40 毫秒），所以每轮只放
        一小批：一天快照、一份分析状态、每个缓存最多 TRIM_WALLETS_PER_TICK 个钱包，剩下的留到下一轮。"""
        mono = time.monotonic()
        for day in list(self._snapshot_cache):
            if mono - self._snapshot_used.get(day, 0.0) > SNAPSHOT_IDLE_SEC:
                del self._snapshot_cache[day]
                break
        for day in [d for d in self._snapshot_used if d not in self._snapshot_cache]:
            del self._snapshot_used[day]
        cutoff = now - MARKET_CACHE_KEEP_SEC
        # 分析状态：没在跑、也很久没人轮询了（早过了能复用的时间）。大市场一份有上万个钱包的明细
        for mid, st in list(self._market_states.items()):
            if float(st.get("last_polled_at") or st.get("created_at") or 0.0) >= cutoff:
                continue
            job = self._market_jobs.get(mid)
            if job is not None and not job.done():
                continue
            del self._market_states[mid]
            cached = st.get("_resp_cache")
            if isinstance(cached, dict):
                self._resp_enc.pop(id(cached.get("resp")), None)
            break
        # 盈亏曲线 / 持仓：过了保留时间、而且没有哪份还留着的分析用到它。还在展示的分析每次轮询都从这些
        # 缓存现算各周期盈亏（不看新旧），查得久的分析（几百个钱包、又赶上限速）最早那批会超过保留时间，
        # 这时候删掉页面上的数字就没了，所以用到的一律不动
        in_use: "set[str]" = set()
        for st in self._market_states.values():
            for done in st["enriched_tiers"].values():
                in_use.update(done)
        cap = TRIM_WALLETS_PER_TICK
        for cache in (self._pnl1_cache, self._pnl30_cache, self._pnl_all_cache):
            for wallet in [w for w, v in cache.items() if v[0] < cutoff and w not in in_use][:cap]:
                del cache[wallet]
        for key in [k for k, v in self._pos_cache.items()
                    if v[0] < cutoff and k[0] not in self._market_states][:cap]:
            del self._pos_cache[key]
        for wallet in [w for w, at in self._pnl_404_cache.items() if at < cutoff][:cap]:
            del self._pnl_404_cache[wallet]     # 这个只在 MARKET_PNL_TTL_SEC 内作数，过期的留着没用
        # 算好的各周期盈亏里拿着曲线对象本身：曲线缓存都没有这个钱包了，这份也放掉，曲线才真的释放
        for wallet in [w for w in self._pnl_vals_memo
                       if w not in in_use and w not in self._pnl1_cache
                       and w not in self._pnl30_cache and w not in self._pnl_all_cache][:cap]:
            del self._pnl_vals_memo[wallet]

    def _prune_wallet_maps(self) -> None:
        """一天一次：名字和官方盈亏的缓存只留今天、昨天有成交和还有没结的账的钱包。"""
        keep: "set[str]" = set()
        for stats in self.days.values():
            keep.update(stats)
        keep.update(w for w, _ in self.pos)
        for table in (self.names, self.off_mid, self.off_due, self.off_tried):
            for w in [w for w in table if w not in keep]:
                del table[w]

    def _prune_files(self, today: str) -> None:
        cutoff = DayClock.shift(today, -self.cfg.keep_days)
        folder = os.path.join(self.cfg.data_dir, "days")
        with contextlib.suppress(OSError):
            for name in os.listdir(folder):
                if name.endswith(".json.gz") and name[:10] < cutoff:
                    with contextlib.suppress(OSError):
                        os.remove(os.path.join(folder, name))

    def _day_path(self, day: str) -> str:
        return os.path.join(self.cfg.data_dir, "days", f"{day}.json.gz")

    def _prepare_dir(self) -> bool:
        try:
            os.makedirs(os.path.join(self.cfg.data_dir, "days"), exist_ok=True)
            probe = os.path.join(self.cfg.data_dir, ".probe")
            with open(probe, "w", encoding="utf-8") as f:
                f.write("ok")
            os.remove(probe)
            return True
        except OSError as exc:
            LOG.warning(
                "[board] 榜单目录 %s 不可写（%s）：榜单只放内存，重启后要重新回补；"
                "Railway 上挂个 Volume 到 /data 就能留住", self.cfg.data_dir, exc,
            )
            return False

    async def _state_lines(self) -> List[str]:
        """可续跑状态的 JSON Lines。冻结期间调用：账本里的表这时不会变，直接分块遍历，
        不整表复制（几十万个临时对象会招来一次卡住事件循环的完整垃圾回收）。"""
        meta: Dict[str, Any] = {
            "t": "meta", "v": 2, "saved_at": time.time(), "tz": self.clock.tz_name,
            "coverage_from": self.coverage_from, "phase_since": self.phase_since,
            "watermark": self.watermark, "live_from": self.live_from,
            "edge": [k for k, ts in self.recent.items() if ts >= self.watermark - EDGE_KEEP_SEC],
            "backfill": [list(sl) for sl in self.backfill_slices],
            "snapshots_done": sorted(self.snapshots_done),
        }
        lines: List[str] = []

        async def emit(kind: str, rows: Iterable[Any], conv: Callable[[List[Any]], Any],
                       size: int = CHUNK, **extra: Any) -> None:
            for part in _chunks(rows, size):
                lines.append(_dumps({"t": kind, **extra, "rows": conv(part)}))
                await asyncio.sleep(0)

        await emit("markets", (m for m in self.markets.values() if m.wallets or (m.payouts is not None and not m.booked)),
                   lambda part: [m.dump() for m in part])
        await emit("pos", self.pos.items(),
                   lambda part: [[w, mid, p.cash, p.shares, p.vol, p.n, p.first, p.early] for (w, mid), p in part])
        for day in list(self.days):
            await emit("day", self.days[day].items(), dict, CHUNK_ROWS, day=day)
        await emit("names", self.names.items(), dict, 4 * CHUNK)
        await emit("titles", itertools.islice(self.titles.items(), max(0, len(self.titles) - TITLES_KEEP), None),
                   lambda part: [[mid, *v] for mid, v in part])
        lines.append(_dumps({"t": "cats", "rows": {k: list(v) for k, v in list(self.cats.items())}}))
        if self.cat_starts:
            lines.append(_dumps({"t": "cat_starts", "rows": dict(self.cat_starts)}))
        await emit("off_mid", self.off_mid.items(), dict)
        for day in list(self.off_day):
            await emit("off_day", self.off_day[day].items(), dict, day=day)
        meta["subs"] = list(self.sub_keys)
        lines.insert(0, _dumps(meta))
        lines.append(_dumps({"t": "end"}))
        return lines

    async def save(self) -> None:
        """存一份可续跑的状态。

        冻结账本再分块编码（几百毫秒；期间新成交排队、结算缓一缓，解冻后马上补上），存下来的账
        和"实时记到哪儿了"严格对应，续跑时从那儿往后补，不重不漏。还没有实时成交进来过就不存：
        续跑没有起点，下次照首次启动回补。"""
        if not self.persist_ok or not self.watermark:
            return
        async with self._save_lock:
            while self._applying:
                await asyncio.sleep(0.02)
            self._frozen = True
            try:
                lines = await self._state_lines()
            except RuntimeError as exc:
                # 冻结期间表被改了（不该发生）：这次不存，下次再存
                self._warn("savefrozen", "[board] 存盘时账本被改动（%s），这次跳过", exc)
                return
            finally:
                self._thaw()
            try:
                size = await asyncio.to_thread(
                    self._write_lines_gz, os.path.join(self.cfg.data_dir, STATE_FILE), lines)
            except OSError as exc:
                self._warn("save", "[board] 存盘失败：%s", exc)
                return
            self._dirty = False
            LOG.debug("[board] 状态已存盘 %d KB", size // 1024)

    @staticmethod
    def _parse_state(path: str) -> Dict[str, Any]:
        """读状态文件，全部解析成功才返回（调用方再一次性换上），不完整就抛异常。"""
        out: Dict[str, Any] = {
            "meta": None, "markets": {}, "pos": {}, "days": {}, "names": {}, "titles": OrderedDict(),
            "cats": {}, "cat_starts": {}, "off_mid": {}, "off_day": {},
        }
        ended = False
        with gzip.open(path, "rt", encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                rec = json.loads(line)
                kind, rows = rec.get("t"), rec.get("rows")
                if kind == "meta":
                    out["meta"] = rec
                elif kind == "markets":
                    for raw in rows:
                        m = Market.load(raw)
                        if m.payouts is not None:
                            m.payouts = {str(k): float(v) for k, v in m.payouts.items()}
                        out["markets"][m.id] = m
                elif kind == "pos":
                    for w, mid, cash, shares, vol, n, first, *rest in rows:
                        p = Pos(float(first))
                        p.cash, p.vol, p.n = float(cash), float(vol), int(n)
                        p.shares = {str(k): float(v) for k, v in shares.items()}
                        p.early = float(rest[0]) if rest else 0.0
                        out["pos"][(str(w), int(mid))] = p
                elif kind == "day":
                    day = out["days"].setdefault(str(rec["day"]), {})
                    for w, r in rows.items():
                        day[w] = [float(r[0]), int(r[1]), float(r[2]), int(r[3]), int(r[4]), int(r[5]),
                                  {int(k): _load_sub(v) for k, v in r[6].items()}, [tuple(x) for x in r[7]]]
                        day[w].extend(_row_tail(r[EARLY] if len(r) > EARLY else None, r[WASH] if len(r) > WASH else None,
                                                lambda x: _load_early(x, None), lambda x: _load_wash(x, None)))
                elif kind == "names":
                    out["names"].update(rows)
                elif kind == "titles":
                    for mid, title, slug, sid in rows:
                        out["titles"][int(mid)] = (str(title), str(slug), int(sid))
                elif kind == "cats":
                    out["cats"] = {k: (v[0], v[1]) for k, v in rows.items()}
                elif kind == "cat_starts":
                    out["cat_starts"] = {str(k): float(v) for k, v in rows.items()}
                elif kind == "off_mid":
                    for w, d in rows.items():
                        out["off_mid"][w] = {int(k): float(v) for k, v in d.items()}
                elif kind == "off_day":
                    day_off = out["off_day"].setdefault(str(rec["day"]), {})
                    for w, v in rows.items():
                        day_off[w] = (float(v[0]), float(v[1]), bool(v[2]))
                elif kind == "end":
                    ended = True
        meta = out["meta"]
        if not isinstance(meta, dict) or meta.get("v") != 2 or not ended:
            raise ValueError("文件不完整或版本不对")
        return out

    def _load_state(self) -> None:
        path = os.path.join(self.cfg.data_dir, STATE_FILE)
        if not os.path.exists(path):
            return
        try:
            loaded = self._parse_state(path)
        except Exception as exc:
            LOG.warning("[board] 榜单状态文件读不了（%s），从头开始回补", type(exc).__name__)
            return
        meta = loaded["meta"]
        if meta.get("tz") != self.clock.tz_name:
            LOG.warning("[board] DISPLAY_TZ 改过（%s → %s），按天的统计从新时区重新开始", meta.get("tz"), self.clock.tz_name)
            return
        markets: Dict[int, Market] = loaded["markets"]
        pos: Dict[Tuple[str, int], Pos] = loaded["pos"]
        for key in list(pos):
            m = markets.get(key[1])
            if m is None:
                del pos[key]
            else:
                m.wallets.add(key[0])
                m.vol += pos[key].vol
        self.sub_keys = [str(k) for k in meta.get("subs") or []]
        self.sub_index = {k: i for i, k in enumerate(self.sub_keys)}
        self.markets, self.pos, self.days = markets, pos, loaded["days"]
        self.names = loaded["names"]
        self.titles = loaded["titles"]
        self.cats = loaded["cats"]
        self.cat_starts = loaded["cat_starts"]
        self.off_mid, self.off_day = loaded["off_mid"], loaded["off_day"]
        self.snapshots_done = {str(d) for d in meta.get("snapshots_done") or []}
        self.coverage_from = float(meta.get("coverage_from") or 0.0)
        self.watermark = float(meta.get("watermark") or 0.0)
        self.phase_since = (
            float(meta["phase_since"]) if "phase_since" in meta and meta["phase_since"] is not None
            else (self.watermark or 0.0)
        )
        self.prev_live_from = float(meta.get("live_from") or 0.0)
        # 上次的回补没做完：没补的那几片接着补（已补的片不重拉，片是收齐了才入账的）
        self.backfill_slices = [(int(a), int(b)) for a, b in meta.get("backfill") or []]
        for key in meta.get("edge") or []:
            self.recent[str(key)] = self.watermark
        for m in markets.values():
            if m.need_tags and m.slug:
                self.tag_queue[m.slug] = None
        LOG.info(
            "[board] 恢复了榜单状态：%d 个钱包有今天的数据，%d 笔没结的账，接着 %s 往后补",
            len(self.days.get(self.clock.day(time.time()), {})), len(self.pos),
            self.clock.local(self.watermark).strftime("%m-%d %H:%M:%S") if self.watermark else "-",
        )

    # ------------------------------------------------------------ 主循环

    async def run(self, stop: asyncio.Event) -> None:
        if not self.live_from:
            self.plan_backfill(time.time())
        settle_gc(full=True)
        tasks = [
            asyncio.create_task(self._guard("回补", self._backfill_loop, stop)),
            asyncio.create_task(self._guard("结算", self._resolve_loop, stop)),
            asyncio.create_task(self._guard("分类", self._tags_loop, stop)),
            asyncio.create_task(self._guard("官方盈亏", self._official_loop, stop)),
            asyncio.create_task(self._guard("存盘", self._housekeeping_loop, stop)),
            asyncio.create_task(self._guard("名字", self._names_loop, stop)),
            asyncio.create_task(self._guard("对倒配对", self._wash_loop, stop)),
        ]
        try:
            await stop.wait()
        finally:
            for task in tasks:
                task.cancel()
            for job in [*self._inspect_jobs.values(), *self._market_jobs.values()]:
                job.cancel()
            await asyncio.gather(*tasks, *self._inspect_jobs.values(), *self._market_jobs.values(), return_exceptions=True)

    async def _guard(self, name: str, loop: Callable[[asyncio.Event], Any], stop: asyncio.Event) -> None:
        """跑一个后台循环；出了意外异常记日志、过 10 秒重启，不让它悄悄停掉。正常返回（回补做完）就结束。"""
        while not stop.is_set():
            try:
                await loop(stop)
                return
            except asyncio.CancelledError:
                raise
            except Exception:
                LOG.exception("[board] %s循环出错，10 秒后重启", name)
                await _sleep_or_stop(stop, 10.0)

    async def close(self, timeout: float = 15.0) -> None:
        """退出前存一次盘（这时实时成交已经停了）。排队等着配对的腿先全配掉，队是不存盘的。"""
        if not self.persist_ok:
            return

        async def final() -> None:
            while self._frozen:
                await asyncio.sleep(0.02)
            self.wash_flush()
            await self.save()

        try:
            await asyncio.wait_for(final(), timeout)
        except asyncio.TimeoutError:
            LOG.warning("[board] 退出前存盘超时：下次启动从上一次存盘的位置续")
        except Exception as exc:
            LOG.warning("[board] 退出前存盘失败（%s）：下次启动从上一次存盘的位置续", type(exc).__name__)

    # ------------------------------------------------------------ 查询（网页 / Telegram 用）

    def today(self) -> str:
        return self.clock.day(time.time())

    def available_days(self) -> List[str]:
        days = set(self.days)
        if self.persist_ok:
            with contextlib.suppress(OSError):
                days.update(name[:10] for name in os.listdir(os.path.join(self.cfg.data_dir, "days"))
                            if name.endswith(".json.gz") and _DAY_RE.fullmatch(name[:10]))
        today = self.today()
        days.add(today)
        return sorted((d for d in days if d <= today), reverse=True)[:60]

    async def _day_data(self, day: str) -> "DayData":
        """某天的明细 + 官方盈亏。内存里没有就到线程里读那天的快照文件。
        同一天的并发请求只读一次文件（single-flight）；某个请求被取消不影响其它在等的请求。"""
        if day in self.days:
            return DayData(self.days[day], self.off_day.get(day, {}), self.names, self.coverage_from, False, self.phase_since)
        hit = self._snapshot_cache.get(day)
        if hit is not None:
            self._snapshot_cache.move_to_end(day)
            self._snapshot_used[day] = time.monotonic()
            return hit
        path = self._day_path(day)
        if not (self.persist_ok and os.path.exists(path)):
            return DayData(None, {}, self.names, 0.0, False, 0.0)
        task = self._snapshot_loading.get(day)
        if task is None:
            task = asyncio.get_running_loop().create_task(self._load_snapshot(day, path))
            self._snapshot_loading[day] = task
        return await asyncio.shield(task)

    async def _load_snapshot(self, day: str, path: str) -> "DayData":
        me = asyncio.current_task()
        try:
            try:
                data = await asyncio.to_thread(self._read_day_file, path)
            except Exception as exc:
                self._warn("snapread", "[board] 读 %s 的快照失败：%s", day, type(exc).__name__)
                return DayData(None, {}, self.names, 0.0, False, 0.0)
            # 读的过程中那天的快照被重写过（_write_day_file 会作废在途的读），这份旧的就不进缓存
            if self._snapshot_loading.get(day) is me:
                self._snapshot_cache[day] = data
                self._snapshot_cache.move_to_end(day)
                self._snapshot_used[day] = time.monotonic()
                while len(self._snapshot_cache) > SNAPSHOT_CACHE_DAYS:
                    self._snapshot_cache.popitem(last=False)
            # 并发读好几天时只让最后读完的那个做一次 gc，不要每天各卡一次
            if not any(t is not me for t in self._snapshot_loading.values()):
                settle_gc()
            return data
        finally:
            if self._snapshot_loading.get(day) is me:
                self._snapshot_loading.pop(day, None)

    async def _days_data(self, days: List[str]) -> List["DayData"]:
        """并发读好几天的数据（每天各自 single-flight），顺序和传入的一致。"""
        return list(await asyncio.gather(*(self._day_data(d) for d in days)))

    def _read_day_file(self, path: str) -> "DayData":
        """在线程里跑。快照里的细分编号是写文件时的，换成现在的编号。"""
        stats: Dict[str, List[Any]] = {}
        off: Dict[str, Tuple[float, float, bool]] = {}
        names: Dict[str, str] = {}
        head: Optional[Dict[str, Any]] = None
        sub_map: List[int] = []
        with gzip.open(path, "rt", encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                rec = json.loads(line)
                if head is None:
                    head = rec
                    if head.get("v") != 2:
                        raise ValueError("快照版本不对")
                    for key in head.get("subs") or []:
                        group, _, sub = str(key).partition("|")
                        sub_map.append(self._sub_id(group, sub))
                    continue
                for disp, r in (rec.get("rows") or {}).items():
                    w = disp.lower()
                    names[w] = disp
                    subs = {}
                    for k, v in r[6].items():
                        i = int(k)
                        if 0 <= i < len(sub_map):
                            subs[sub_map[i]] = _load_sub(v)
                    results = []
                    for x in r[7]:
                        sid = int(x[6])
                        results.append((x[0], x[1], x[2], x[3], x[4], x[5], sub_map[sid] if 0 <= sid < len(sub_map) else -1))
                    stats[w] = [r[0], r[1], r[2], r[3], r[4], r[5], subs, results]
                    if r[8] is not None:
                        off[w] = (float(r[8][0]), float(r[8][1]), bool(r[8][2]))
                    stats[w].extend(_row_tail(r[9] if len(r) > 9 else None, r[10] if len(r) > 10 else None,
                                              lambda x: _load_early(x, sub_map), lambda x: _load_wash(x, sub_map)))
        if head is None:
            raise ValueError("空文件")
        phase_since = float(head["phase_since"]) if ("phase_since" in head and head["phase_since"] is not None) else -1.0
        return DayData(stats, off, names, float(head.get("coverage_from") or 0.0), True, phase_since)

    def _sub_label(self, sub_id: int) -> Tuple[str, str]:
        key = self.sub_keys[sub_id] if 0 <= sub_id < len(self.sub_keys) else "other|"
        group, _, sub = key.partition("|")
        return group, sub or GROUP_NAMES.get(group, "其它")

    def _profile_url(self, addr: str) -> str:
        tpl = self.cfg.user_url_template or ""
        return tpl.replace("{address}", addr) if "{address}" in tpl else f"https://predict.fun/portfolio/{addr}"

    def _market_url(self, slug: str) -> str:
        tpl = self.cfg.market_url_template or ""
        if not slug:
            return ""
        return tpl.replace("{slug}", quote(slug, safe="")) if "{slug}" in tpl else f"https://predict.fun/market/{quote(slug, safe='')}"

    def status(self) -> Dict[str, Any]:
        today = self.today()
        done = self.backfill_total - len(self.backfill_slices)
        return {
            "backfilling": bool(self.backfill_slices),
            "backfill_done": round(done / self.backfill_total, 3) if self.backfill_total else 1.0,
            "coverage_from": self.coverage_from,
            "booking": self.booking_ready,
            "official_wallets": len(self.off_day.get(today) or {}),
            "wallets": len(self.days.get(today) or {}),
            "open_positions": len(self.pos),
            "persist": self.persist_ok,
            "ephemeral": self.ephemeral,
            "volume_path": volume_hint(self.cfg.data_dir) if self.ephemeral else "",
            "live": bool(self.watermark) and time.time() - self.watermark < 300,
            "watermark": self.watermark,
        }

    # ------------------------------------------------------------ 名字

    def want_names(self, addrs: Iterable[str]) -> int:
        """这些地址要在网页上显示名字：缓存里还没有的登记下来，交给后台循环去查。
        传进来的顺序就是先后（排在前面的先查）。返回还缺名字的个数。"""
        missing = [a for a in addrs if a and not self.name_of(a)]
        if not missing:
            return 0
        until = time.monotonic() + NAMES_WANT_TTL_SEC
        for a in reversed(missing):      # 循环从最后登记的查起：倒着登记，排在前面的就先查
            key = a.lower()
            self._names_want.pop(key, None)
            self._names_want[key] = until
        while len(self._names_want) > NAMES_WANT_MAX:
            self._names_want.popitem(last=False)
            self.names_stats["dropped"] += 1
        self._names_kick.set()
        return len(missing)

    def _fill_names(self, items: Iterable[Dict[str, Any]]) -> int:
        """应答里的名字按缓存现填（应答本身可能缓存了十几秒，名字是那之后才查到的），缺的登记去查。
        返回还缺几个。"""
        missing: List[str] = []
        for it in items:
            name = self.name_of(it["addr"])
            it["name"] = name
            if not name:
                missing.append(it["addr"])
        return self.want_names(missing) if missing else 0

    def names_for(self, addrs: Iterable[str]) -> Dict[str, Any]:
        """/api/names：这些地址现在有的名字；还没有的登记去查，网页隔一两秒再来问。"""
        names: Dict[str, str] = {}
        missing: List[str] = []
        for a in addrs:
            name = self.name_of(a)
            if name:
                names[a] = name
            else:
                missing.append(a)
        self.want_names(missing)
        return {"names": names, "missing": len(missing)}

    async def _await_names(self, addrs: Iterable[str], timeout: float) -> None:
        """等这几个地址的名字查到，最多等 timeout 秒。后台补名字的循环没在跑就不等。"""
        todo = [a for a in addrs if a and not self.name_of(a)]
        if not todo or not self._names_running:
            return
        self.want_names(todo)
        end = time.monotonic() + timeout
        while time.monotonic() < end:
            await asyncio.sleep(0.1)
            # 查到了，或者被后台循环划掉了（在 Predict 上没有账户、没名字），都不用再等
            if all(self.name_of(a) or a.lower() not in self._names_want for a in todo):
                return

    def _names_step(self, now: Optional[float] = None) -> int:
        """补名字的一轮：从最近登记的查起，能起几个查询就起几个。返回这轮起了几个。"""
        now = time.monotonic() if now is None else now
        self._names_tokens = min(float(NAMES_BURST), self._names_tokens + (now - self._names_refill) * NAMES_PER_SEC)
        self._names_refill = now
        started = scanned = 0
        drop: List[str] = []
        paused = now < self.bucket_other.pause_until
        for key in reversed(self._names_want):
            if self._names_want[key] < now or self.name_of(key):
                drop.append(key)
                continue
            scanned += 1
            if paused or scanned > 400 or self._names_tokens < 1:
                break
            last = self._names_tried.get(key)
            if last is not None and now - last < NAMES_RETRY_SEC:
                continue
            if self.name_busy():
                break
            tasks = self.lookup_names([self.names.get(key) or key])
            self._names_tried[key] = now
            if tasks:
                self._names_tokens -= 1
                started += 1
            else:
                # bot 不忙却没起查询：缓存里有新鲜的"没名字"（这个地址在 Predict 上没有账户），不用再查
                drop.append(key)
        for key in drop:
            self._names_want.pop(key, None)
        if len(self._names_tried) > 4 * NAMES_WANT_MAX:
            cutoff = now - NAMES_RETRY_SEC
            self._names_tried = {k: t for k, t in self._names_tried.items() if t >= cutoff}
        self.names_stats["started"] += started
        return started

    async def _names_loop(self, stop: asyncio.Event) -> None:
        """后台补名字：有要查的就每 0.2 秒一轮，没有就等新的登记。"""
        self._names_running = True
        try:
            while not stop.is_set():
                self._names_step()
                if self._names_want:
                    await _sleep_or_stop(stop, 0.2)
                    continue
                self._names_kick.clear()
                waiters = {asyncio.ensure_future(stop.wait()), asyncio.ensure_future(self._names_kick.wait())}
                try:
                    await asyncio.wait(waiters, timeout=30.0, return_when=asyncio.FIRST_COMPLETED)
                finally:
                    for w in waiters:
                        w.cancel()
        finally:
            self._names_running = False

    async def board(self, day: Optional[str] = None, group: str = "all", sort: str = "pnl", limit: int = 100) -> Dict[str, Any]:
        today = self.today()
        day = day if day and _DAY_RE.fullmatch(day) else today
        group = group if group in GROUP_NAMES else "all"
        sort = sort if sort in SORTS else "pnl"
        limit = max(1, min(200, int(limit)))
        key = (day, group, sort, limit)
        now = time.time()
        hit = self._board_cache.get(key)
        ttl = 15.0 if day >= DayClock.shift(today, -1) else 600.0
        if hit is not None and now - hit[0] < ttl:
            out = hit[1]
        else:
            out = await self._compute_board(day, group, sort, limit, now)
            self._board_cache[key] = (now, out)
            while len(self._board_cache) > 64:
                self._board_cache.pop(next(iter(self._board_cache)))
        self._fill_names(out["rows"])
        return out

    async def _compute_board(self, day: str, group: str, sort: str, limit: int, now: float) -> Dict[str, Any]:
        """几万个钱包里挑出榜单。分块算、块间让出事件循环，只用一个 limit 大小的堆留前几名
        （不攒几万行的临时表）。按类型筛的时候盈亏只能用估算值：官方曲线不分类型。"""
        data = await self._day_data(day)
        stats = data.stats or {}
        keys = list(stats)
        sub_groups = [k.partition("|")[0] for k in list(self.sub_keys)]
        n_subs = len(sub_groups)
        want = None if group == "all" else {i for i, g in enumerate(sub_groups) if g == group}
        totals = {g: [0.0, 0, 0.0, 0.0, 0.0] for g in GROUP_ORDER}   # 成交额、钱包数、估算盈亏、盘前成交额、盘中成交额
        heap: List[Tuple[Any, int, Tuple[Any, ...]]] = []
        seq = 0
        total_vol = 0.0
        settled = 0
        official = 0
        off = data.off
        for i in range(0, len(keys), CHUNK):
            if i:
                await asyncio.sleep(0)
            for wallet in keys[i:i + CHUNK]:
                r = stats.get(wallet)
                if r is None:
                    continue
                subs = list(r[SUBS].items())
                groups_seen: "set[str]" = set()
                for sid, s in subs:
                    g = sub_groups[sid] if sid < n_subs else "other"
                    t = totals.get(g) or totals["other"]
                    t[0] += s[SUB_VOL]
                    t[2] += s[SUB_PNL]
                    if len(s) >= 7:
                        t[3] += s[SUB_PRE]
                        t[4] += s[SUB_LIVE]
                    if g not in groups_seen:
                        groups_seen.add(g)
                        t[1] += 1
                total_vol += r[VOL]
                settled += r[WIN] + r[LOSS] + r[FLAT]
                if want is None:
                    o = off.get(wallet)
                    if o is not None:
                        official += 1
                        cand = (wallet, o[0], "official", o[2], r[VOL], r[NUM], r[WIN], r[LOSS], r[PNL], subs)
                    else:
                        cand = (wallet, r[PNL], "est", False, r[VOL], r[NUM], r[WIN], r[LOSS], r[PNL], subs)
                else:
                    mine = [(sid, s) for sid, s in subs if sid in want]
                    if not mine:
                        continue
                    est = sum(s[1] for _, s in mine)
                    cand = (wallet, est, "est", False, sum(s[0] for _, s in mine), sum(s[4] for _, s in mine),
                            sum(s[2] for _, s in mine), sum(s[3] for _, s in mine), est, mine)
                if sort == "pnl":
                    key: Any = cand[1] if cand[1] > 0 else None
                elif sort == "loss":
                    key = -cand[1] if cand[1] < 0 else None
                elif sort == "volume":
                    key = cand[4]
                else:
                    done = cand[6] + cand[7]
                    key = (cand[6] / done, done) if done >= WINRATE_MIN and cand[4] >= WINRATE_MIN_VOL else None
                if key is None:
                    continue
                seq += 1
                if len(heap) < limit:
                    heapq.heappush(heap, (key, -seq, cand))
                elif key > heap[0][0]:
                    heapq.heapreplace(heap, (key, -seq, cand))
        top = [c for _, _, c in sorted(heap, reverse=True)]
        items = keys
        names = data.names
        out_rows = []
        for rank, (wallet, pnl, src, final, vol, n, wins, losses, est, subs) in enumerate(top, 1):
            addr = names.get(wallet) or self.names.get(wallet) or wallet
            sub_vol = sorted(((s[0], sid) for sid, s in subs if s[0] > 0), reverse=True)
            types = []
            for v, sid in sub_vol[:3]:
                g, label = self._sub_label(sid)
                types.append({"g": g, "s": label, "share": round(v / vol, 3) if vol > 0 else 0.0})
            out_rows.append({
                "rank": rank, "addr": addr, "name": self.name_of(addr),
                "pnl": round(pnl, 2), "src": src, "final": final, "est": round(est, 2),
                "vol": round(vol, 2), "n": n, "win": wins, "loss": losses,
                "winrate": round(wins / (wins + losses), 4) if wins + losses else None,
                "types": types, "profile": self._profile_url(addr),
            })
        total_pre = sum(t[3] for t in totals.values())
        total_live = sum(t[4] for t in totals.values())
        return {
            "day": day, "today": self.today(), "tz": self.clock.tz_name, "group": group, "sort": sort,
            "generated_at": now, "available": data.stats is not None, "archived": data.archived,
            "day_start": self.clock.midnight(day), "coverage_from": data.coverage_from,
            "phase_since": data.phase_since,
            "wallets": len(items), "volume": round(total_vol, 2),
            "pre_vol": round(total_pre, 2), "live_vol": round(total_live, 2),
            "settled": settled, "official": official,
            "winrate_min": WINRATE_MIN, "winrate_min_vol": WINRATE_MIN_VOL,
            "groups": [{
                "g": g, "name": GROUP_NAMES[g], "vol": round(t[0], 2), "wallets": t[1], "est": round(t[2], 2),
                "pre_vol": round(t[3], 2), "live_vol": round(t[4], 2),
            } for g, t in totals.items() if t[0] > 0],
            "rows": out_rows, "status": self.status(), "days": self.available_days(),
        }

    async def trader(self, addr: str, day: Optional[str] = None) -> Optional[Dict[str, Any]]:
        if not _ADDR_RE.fullmatch(addr or ""):
            return None
        wallet = addr.lower()
        today = self.today()
        day = day if day and _DAY_RE.fullmatch(day) else today
        data = await self._day_data(day)
        r = (data.stats or {}).get(wallet)
        disp = data.names.get(wallet) or self.names.get(wallet) or addr
        o = data.off.get(wallet)
        types = []
        trader_pre = 0.0
        trader_live = 0.0
        if r is not None:
            for sid, s in sorted(r[SUBS].items(), key=lambda kv: -kv[1][0]):
                g, label = self._sub_label(sid)
                p_vol = float(s[SUB_PRE]) if len(s) >= 7 else 0.0
                l_vol = float(s[SUB_LIVE]) if len(s) >= 7 else 0.0
                trader_pre += p_vol
                trader_live += l_vol
                types.append({
                    "g": g, "gname": GROUP_NAMES.get(g, g), "s": label, "vol": round(s[0], 2),
                    "pnl": round(s[1], 2), "win": s[2], "loss": s[3], "n": s[4],
                    "pre_vol": round(p_vol, 2), "live_vol": round(l_vol, 2),
                })
        results = []
        for x in sorted(r[RES] if r is not None else [], key=lambda x: -abs(x[2]))[:RESULTS_KEEP]:
            if len(x) >= 7:
                title, slug, sid = x[4], x[5], x[6]
            else:
                title, slug, sid = self.titles.get(x[1]) or ("", "", -1)
            g, label = self._sub_label(sid) if sid >= 0 else ("", "")
            results.append({"t": x[0], "mid": x[1], "slug": slug, "title": title or f"#{x[1]}", "pnl": x[2], "vol": x[3],
                            "g": g, "s": label, "url": self._market_url(slug)})
        curve: List[List[float]] = []
        hit = self.off_curve.get(wallet)
        if hit is not None and day == today:
            base = self.off_mid.get(wallet, {}).get(int(self.clock.midnight(day)))
            if base is not None:
                curve = [[x, round(y - base, 2)] for x, y in hit[1]]
        self.want_names([disp])
        return {
            "addr": disp, "name": self.name_of(disp), "day": day, "today": today,
            "day_start": self.clock.midnight(day),
            "pnl": None if o is None else round(o[0], 2), "final": bool(o and o[2]),
            "as_of": None if o is None else o[1],
            "est": None if r is None else round(r[PNL], 2),
            "vol": 0 if r is None else round(r[VOL], 2),
            "pre_vol": round(trader_pre, 2), "live_vol": round(trader_live, 2),
            "n": 0 if r is None else r[NUM],
            "win": 0 if r is None else r[WIN], "loss": 0 if r is None else r[LOSS],
            "flat": 0 if r is None else r[FLAT],
            "types": types, "results": results, "curve": curve,
            "profile": self._profile_url(disp), "bscscan": f"https://bscscan.com/address/{disp}",
        }

    async def trader_live(self, addr: str, day: Optional[str]) -> Optional[Dict[str, Any]]:
        """详情页：今天有成交的钱包，官方曲线超过 2 分钟没刷就现查一次。
        别的地址不现查，每分钟最多现查 20 次，免得有人拿这个接口刷额度。"""
        if not _ADDR_RE.fullmatch(addr or ""):
            return None
        wallet = addr.lower()
        today = self.today()
        self.want_names([addr])          # 和下面现查官方盈亏同时进行
        if (day or today) == today and wallet in (self.days.get(today) or {}):
            now = time.time()
            hit = self.off_curve.get(wallet)
            while self._ondemand and now - self._ondemand[0] > 60.0:
                self._ondemand.popleft()
            if ((hit is None or now - hit[0] > 120.0) and wallet not in self._inflight_wallets
                    and len(self._ondemand) < 20):
                self._ondemand.append(now)
                self.off_tried[wallet] = now
                self._inflight_wallets.add(wallet)
                try:
                    with contextlib.suppress(asyncio.TimeoutError):
                        await asyncio.wait_for(self.fetch_official(wallet), 8.0)
                finally:
                    self._inflight_wallets.discard(wallet)
        await self._await_names([addr], 1.5)
        return await self.trader(addr, day)

    # ------------------------------------------------------------ 异常地址

    async def anomalies(self, days: int = 1, limit: int = 100) -> Dict[str, Any]:
        """"异常地址"列表：最近几天在短涨跌盘开盘前一小时以上主动买进的钱包（见 EARLY_LEAD_SEC 那段）。
        先按估算盈亏排（赚得多的在前），再按提前下注的金额。"""
        days = days if days in (1, 3, 7) else 1
        limit = max(1, min(200, int(limit)))
        key = ("anomalies", days, limit)
        now = time.time()
        hit = self._board_cache.get(key)
        if hit is not None and now - hit[0] < 60.0:
            self._fill_names(hit[1]["rows"])
            return hit[1]
        today = self.today()
        agg: Dict[str, List[Any]] = {}
        disp: Dict[str, str] = {}
        covered: List[str] = []
        coverage_from = 0.0
        day_list = [DayClock.shift(today, -back) for back in range(days)]
        for day, data in zip(day_list, await self._days_data(day_list)):
            if data.stats is None:
                continue
            covered.append(day)
            coverage_from = data.coverage_from or coverage_from
            keys = list(data.stats)
            for i in range(0, len(keys), CHUNK):
                if i:
                    await asyncio.sleep(0)
                for wallet in keys[i:i + CHUNK]:
                    r = data.stats.get(wallet)
                    if r is None or len(r) <= EARLY or r[EARLY] is None:
                        continue
                    e = r[EARLY]
                    a = agg.get(wallet)
                    if a is None:
                        a = agg[wallet] = _new_early()
                        disp[wallet] = data.names.get(wallet) or self.names.get(wallet) or wallet
                    for j in (E_N, E_VOL, E_LEAD, E_RN, E_RW, E_RPNL, E_RP):
                        a[j] += e[j]
                    a[E_EX].extend(e[E_EX])
                    for sid, c in e[E_SUBS].items():
                        a[E_SUBS][sid] = a[E_SUBS].get(sid, 0) + c
        flagged = [(w, a) for w, a in agg.items() if a[E_N] >= EARLY_MIN_WINDOWS and a[E_VOL] >= EARLY_MIN_VOL]
        flagged.sort(key=lambda wa: (-wa[1][E_RPNL], -wa[1][E_VOL]))
        top = flagged[:limit]
        rows = []
        for w, a in top:
            addr = disp[w]
            subs = sorted(a[E_SUBS].items(), key=lambda kv: -kv[1])
            types = []
            for sid, c in subs[:2]:
                g, label = self._sub_label(sid)
                types.append({"g": g, "s": label, "share": round(c / a[E_N], 3) if a[E_N] else 0.0})
            examples = []
            for start, lead, mid in sorted(a[E_EX], key=lambda x: -x[0])[:3]:
                title = (self.titles.get(mid) or ("",))[0] or (self.markets[mid].title if mid in self.markets else "")
                examples.append({"start": start, "lead": lead, "title": title})
            luck = binom_tail(a[E_RN], a[E_RP] / a[E_RN], a[E_RW]) if a[E_RN] else None
            rows.append({
                "addr": addr, "name": self.name_of(addr), "windows": a[E_N], "vol": round(a[E_VOL], 2),
                "lead": round(a[E_LEAD] / a[E_N]) if a[E_N] else 0, "settled": a[E_RN], "win": a[E_RW],
                "loss": a[E_RN] - a[E_RW], "pnl": round(a[E_RPNL], 2), "expected": round(a[E_RP], 2),
                "luck": luck, "lucky": luck is not None and luck <= LUCK_FLAG,
                "types": types, "examples": examples, "profile": self._profile_url(addr),
            })
        out = {
            "days": days, "covered": covered, "today": today, "tz": self.clock.tz_name, "generated_at": now,
            "coverage_from": coverage_from, "flagged": len(flagged), "scanned": len(agg),
            "rules": {"lead_h": EARLY_LEAD_SEC / 3600, "window_max_min": EARLY_MAX_WINDOW_SEC / 60,
                      "min_windows": EARLY_MIN_WINDOWS, "min_vol": EARLY_MIN_VOL, "luck": LUCK_FLAG},
            "rows": rows, "status": self.status(),
        }
        self._fill_names(rows)
        self._board_cache[key] = (now, out)
        while len(self._board_cache) > 64:
            self._board_cache.pop(next(iter(self._board_cache)))
        return out

    async def wash(self, days: int = 1, limit: int = 30) -> Dict[str, Any]:
        """对倒名单：最近几天对倒占自己成交额七成以上、对倒的对手也是这样的钱包（自成交为主的不看对手），
        互相对倒的归成一伙，按对倒金额排。见 WASH_SHARE 那段。"""
        days = days if days in (1, 3, 7) else 1
        limit = max(1, min(100, int(limit)))
        key = ("wash", days, limit)
        now = time.time()
        hit = self._board_cache.get(key)
        if hit is not None and now - hit[0] < 60.0:
            self._wash_names(hit[1])
            return hit[1]
        today = self.today()
        vols: Dict[str, float] = {}
        agg: Dict[str, List[Any]] = {}     # 钱包 → [对倒, 自成交, 腿数, 对手 → 金额, 细分 → 金额, 最近的市场]
        disp: Dict[str, str] = {}
        covered: List[str] = []
        coverage_from = 0.0
        day_list = [DayClock.shift(today, -back) for back in range(days)]
        for day, data in zip(day_list, await self._days_data(day_list)):
            if data.stats is None:
                continue
            covered.append(day)
            coverage_from = data.coverage_from or coverage_from
            keys = list(data.stats)
            for i in range(0, len(keys), CHUNK):
                if i:
                    await asyncio.sleep(0)
                for wallet in keys[i:i + CHUNK]:
                    r = data.stats.get(wallet)
                    if r is None:
                        continue
                    vols[wallet] = vols.get(wallet, 0.0) + r[VOL]
                    if len(r) <= WASH or r[WASH] is None:
                        continue
                    w = r[WASH]
                    a = agg.get(wallet)
                    if a is None:
                        a = agg[wallet] = [0.0, 0.0, 0, {}, {}, []]
                        disp[wallet] = data.names.get(wallet) or self.names.get(wallet) or wallet
                    a[0] += w[W_VOL]
                    a[1] += w[W_SELF]
                    a[2] += w[W_N]
                    for q, v in w[W_PART].items():
                        a[3][q] = a[3].get(q, 0.0) + v
                    for sid, v in w[W_SUBS].items():
                        a[4][sid] = a[4].get(sid, 0.0) + v
                    a[5].extend(w[W_EX])
        heavy = {w for w, a in agg.items()
                 if a[0] >= WASH_MIN_VOL and vols.get(w, 0.0) > 0.0 and a[0] / vols[w] >= WASH_SHARE}
        keep = {w for w in heavy
                if agg[w][1] >= 0.5 * agg[w][0]
                or any(v >= WASH_EDGE_MIN and q in heavy for q, v in agg[w][3].items())}
        # 互相对倒的归成一伙（并查集）
        parent = {w: w for w in keep}

        def find(x: str) -> str:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for w in keep:
            for q, v in agg[w][3].items():
                if v >= WASH_EDGE_MIN and q in keep:
                    ra, rb = find(w), find(q)
                    if ra != rb:
                        parent[ra] = rb
        comps: Dict[str, List[str]] = {}
        for w in keep:
            comps.setdefault(find(w), []).append(w)
        groups = []
        for members in comps.values():
            members.sort(key=lambda w: -agg[w][0])
            total = sum(agg[w][0] for w in members)
            total_vol = sum(vols.get(w, 0.0) for w in members)
            selfv = sum(agg[w][1] for w in members)
            subs: Dict[int, float] = {}
            mids: List[int] = []
            for w in members:
                for sid, v in agg[w][4].items():
                    subs[sid] = subs.get(sid, 0.0) + v
                mids.extend(agg[w][5])
            groups.append((total, members, total_vol, selfv, subs, mids))
        groups.sort(key=lambda g: -g[0])
        shown = groups[:limit]
        out_groups = []
        for total, members, total_vol, selfv, subs, mids in shown:
            types = []
            for sid, v in sorted(subs.items(), key=lambda kv: -kv[1])[:3]:
                g, label = self._sub_label(sid)
                types.append({"g": g, "s": label, "share": round(v / total, 3) if total else 0.0})
            examples: List[str] = []
            for mid in reversed(mids):
                title = (self.titles.get(mid) or ("",))[0] or (self.markets[mid].title if mid in self.markets else "")
                if title and title not in examples:
                    examples.append(title)
                if len(examples) >= 3:
                    break
            inside = set(members)
            rows = []
            for w in members[:40]:
                a = agg[w]
                partners = sorted(((q, v) for q, v in a[3].items() if q in inside), key=lambda kv: -kv[1])[:3]
                rows.append({
                    "addr": disp[w], "name": self.name_of(disp[w]), "wash": round(a[0], 2),
                    "vol": round(vols.get(w, 0.0), 2), "share": round(min(1.0, a[0] / vols[w]), 3) if vols.get(w) else 0.0,
                    "self": round(a[1], 2), "legs": a[2],
                    "partners": [{"addr": disp.get(q, q), "wash": round(v, 2)} for q, v in partners],
                    "profile": self._profile_url(disp[w]),
                })
            out_groups.append({
                "n": len(members), "wash": round(total, 2), "vol": round(total_vol, 2),
                "share": round(min(1.0, total / total_vol), 3) if total_vol else 0.0, "self": round(selfv, 2),
                "types": types, "examples": examples, "members": rows, "more": max(0, len(members) - len(rows)),
            })
        out = {
            "days": days, "covered": covered, "today": today, "tz": self.clock.tz_name, "generated_at": now,
            "coverage_from": coverage_from, "groups": out_groups, "group_count": len(groups),
            "flagged": len(keep), "wash_total": round(sum(g[0] for g in groups), 2),
            "rules": {"share": WASH_SHARE, "min_vol": WASH_MIN_VOL, "edge_min": WASH_EDGE_MIN,
                      "ttl_min": WASH_PAIR_TTL_SEC / 60},
            "status": self.status(),
        }
        self._wash_names(out)
        self._board_cache[key] = (now, out)
        while len(self._board_cache) > 64:
            self._board_cache.pop(next(iter(self._board_cache)))
        return out

    def _wash_names(self, out: Dict[str, Any]) -> None:
        """对倒名单的名字：先登记成员（一伙一伙往下），再登记成员名下的对手，前面的伙先查。"""
        members = [m for g in out["groups"] for m in g["members"]]
        partners = [p for m in members for p in m["partners"]]
        self._fill_names(members + partners)

    def _inspect_names(self, out: Dict[str, Any]) -> None:
        """查地址的结果缓存 5 分钟：地址本身、最常见的对手、对倒的对手，名字都按缓存现填。"""
        if out.get("state") != "done":
            return
        items = [out]
        if out.get("counterparty"):
            items.append(out["counterparty"])
        if out.get("wash"):
            items.extend(out["wash"]["partners"])
        self._fill_names(items)

    def inspect(self, addr: str, refresh: bool = False) -> Optional[Dict[str, Any]]:
        """查一个地址（网页上点开详情或者搜地址时调）：现拉它最近 INSPECT_HOURS 小时的成交，
        在后台拉，接口马上返回 {"state": "running"}，页面隔一秒多再问一次。结果缓存 5 分钟。"""
        if not _ADDR_RE.fullmatch(addr or ""):
            return None
        wallet = addr.lower()
        now = time.time()
        job = self._inspect_jobs.get(wallet)
        if job is not None and not job.done():
            return {"state": "running", "addr": addr}
        self.want_names([addr])
        hit = self._inspect_cache.get(wallet)
        if hit is not None:
            ttl = 30.0 if hit[1].get("state") != "done" or refresh else INSPECT_TTL_SEC
            if now - hit[0] < ttl:
                self._inspect_names(hit[1])
                return hit[1]
        while self._inspect_starts and now - self._inspect_starts[0] > 600.0:
            self._inspect_starts.popleft()
        if len(self._inspect_jobs) >= 3 or len(self._inspect_starts) >= INSPECT_PER_10MIN:
            return {"state": "busy", "addr": addr}
        self._inspect_starts.append(now)
        task = asyncio.get_running_loop().create_task(self._inspect_job(addr))
        self._inspect_jobs[wallet] = task
        task.add_done_callback(lambda _t, w=wallet: self._inspect_jobs.pop(w, None))
        return {"state": "running", "addr": addr}

    async def _inspect_job(self, addr: str) -> None:
        try:
            await self._inspect_fetch(addr)
        except Exception:
            LOG.debug("[board] 查地址出错", exc_info=True)
            self._inspect_cache[addr.lower()] = (time.time(), {"state": "error", "addr": addr, "error": "内部错误"})

    async def _inspect_page(self, addr: str, **params: Any) -> Tuple[List[Dict[str, Any]], Optional[str], str]:
        """这个钱包的一页成交：(成交, 下一页的游标, 出错原因)。"""
        await self.pace_inspect.wait()
        resp = await self._get("/v1/orders/matches", {"first": MATCHES_PAGE_MAX, "signerAddress": addr, **params},
                               self.bucket_matches)
        if resp is None or resp.status_code != 200:
            return [], None, "接口没有应答" if resp is None else f"接口返回 {resp.status_code}"
        try:
            body = await asyncio.to_thread(json.loads, resp.content)
        except ValueError:
            return [], None, "接口返回的不是 JSON"
        data = body.get("data") if isinstance(body, dict) else None
        if not isinstance(data, list):
            return [], None, "接口返回的格式不对"
        cursor = body.get("cursor") if len(data) >= MATCHES_PAGE_MAX else None
        return [x for x in data if isinstance(x, dict)], cursor or None, ""

    async def _inspect_span(
        self, addr: str, since: float, before: Optional[float], pages: int,
    ) -> Tuple[List[Dict[str, Any]], float, bool, str]:
        """从新到旧拉这个钱包 [since, before) 的成交，最多 pages 页。
        返回 (成交, 从哪个时刻起是全的, 是不是页数用完了, 出错原因)。"""
        rows: List[Dict[str, Any]] = []
        params: Dict[str, Any] = {"executedAfter": int(since * 1000)}
        if before is not None:
            params["executedBefore"] = int(before * 1000)
        error = ""
        more = True
        for _ in range(pages):
            part, cursor, error = await self._inspect_page(addr, **params)
            rows.extend(part)
            more = cursor is not None
            if error or not more:
                break
            params["after"] = cursor
        if not error and not more:
            return rows, since, False, ""
        # 没拉到头：最旧那一秒可能只拉到一部分，从下一秒起才算全
        oldest = min((t for t in (epoch_of(x.get("executedAt")) for x in rows) if t is not None), default=None)
        return rows, (before or time.time()) if oldest is None else oldest + 1.0, not error, error

    async def _inspect_profile(self, addr: str, rows: List[Dict[str, Any]], known: float) -> Dict[str, Any]:
        """算账；有已结算的市场早于拉到的范围，就把更早的买卖补回来再算（见 WalletProfile）。
        补查出错不影响结果：没补到、又看得出缺成本的，标"成本不全"。"""
        prof = WalletProfile(addr)
        await asyncio.to_thread(prof.add, rows)
        full: List[int] = []
        mids = prof.need(known)
        if mids:
            back = _back_to([prof.markets[m]["created"] for m in mids], known, prof.n / max(1.0, time.time() - known))
            if back is not None:
                earlier, known, _, _ = await self._inspect_span(addr, back, known, INSPECT_BACK_PAGES)
                await asyncio.to_thread(prof.add, earlier, True)
                mids = prof.need(known)
            mids = mids[:INSPECT_BACK_MARKETS]
            pages = await asyncio.gather(
                *(self._inspect_page(addr, marketId=mid, executedBefore=int(known * 1000)) for mid in mids))
            full = [mid for mid, (_, cursor, error) in zip(mids, pages) if not error and cursor is None]
            await asyncio.to_thread(prof.add, [x for part, _, _ in pages for x in part], True)
        return await asyncio.to_thread(prof.result, known, full)

    async def _inspect_fetch(self, addr: str) -> None:
        wallet = addr.lower()
        since = time.time() - INSPECT_HOURS * 3600
        rows, known, truncated, error = await self._inspect_span(addr, since, None, INSPECT_PAGES)
        if error and not rows:
            out: Dict[str, Any] = {"state": "error", "addr": addr, "error": error}
        else:
            prof = await self._inspect_profile(addr, rows, known)
            for w in prof["windows"]:
                w["url"] = self._market_url(w.get("slug") or "")
            cp = prof.get("counterparty")
            if cp:
                cp["name"] = self.name_of(cp["addr"])
                cp["profile"] = self._profile_url(cp["addr"])
            self._wash_context(prof)
            out = {"state": "done", "addr": self.names.get(wallet, addr), "name": self.name_of(addr),
                   "hours": INSPECT_HOURS, "truncated": truncated, "partial_error": error, "fetched_at": time.time(),
                   "profile": self._profile_url(addr), "bscscan": f"https://bscscan.com/address/{addr}", **prof}
            self._inspect_names(out)
        self._inspect_cache[wallet] = (time.time(), out)
        self._inspect_cache.move_to_end(wallet)
        while len(self._inspect_cache) > 50:
            self._inspect_cache.popitem(last=False)

    def _wash_context(self, prof: Dict[str, Any]) -> None:
        """查地址的对倒对手带上看板今天和昨天记的账（对手自己的成交里对倒占多少），再重下对倒的结论：
        对手也是对倒为主 = 互相倒手；对手对倒占比低 = 多半是做市商，这个钱包在对着它来回做短线。"""
        w = prof.get("wash")
        if not w:
            return
        today = self.today()
        days = [st for st in (self.days.get(today), self.days.get(DayClock.shift(today, -1))) if st]
        for p in w["partners"]:
            q = p["addr"].lower()
            v = wv = 0.0
            for st in days:
                r = st.get(q)
                if r is None:
                    continue
                v += r[VOL]
                if len(r) > WASH and r[WASH] is not None:
                    wv += r[WASH][W_VOL]
            p["board"] = {"vol": round(v, 2), "wash": round(wv, 2), "share": round(min(1.0, wv / v), 4)} if v > 0 else None
            p["name"] = self.name_of(p["addr"])
            p["profile"] = self._profile_url(p["addr"])
        flags = prof["flags"]
        at = next((i for i, f in enumerate(flags) if f["code"].startswith("wash")), None)
        if at is not None:
            new = wash_flag(w)
            if new:
                flags[at] = new
            else:
                del flags[at]

    # ------------------------------------------------------------ 市场分析（两边持有者盈亏）

    async def _wait_market_other(self) -> None:
        if self.pace_market_other.interval > 0.0 and self.bucket_other.limit:
            lim, rem = self.bucket_other.limit, self.bucket_other.remaining
            share = 0.75 if (rem is None or rem > lim * 0.55) else 0.55
            rpm = min(720.0, max(240.0, lim * share))
            self.pace_market_other.interval = 60.0 / rpm
        await self.pace_market_other.wait()

    async def _wait_market_matches(self) -> None:
        if self.pace_market_matches.interval > 0.0 and self.bucket_matches.limit:
            lim, rem = self.bucket_matches.limit, self.bucket_matches.remaining
            share = 0.75 if (rem is None or rem > lim * 0.55) else 0.50
            rpm = min(900.0, max(360.0, lim * share))
            self.pace_market_matches.interval = 60.0 / rpm
        await self.pace_market_matches.wait()

    async def _get_market(
        self, path: str, params: Optional[Dict[str, Any]], bucket: _Bucket, wait: Callable[[], Awaitable[None]],
    ) -> Optional[httpx.Response]:
        """市场分析用的请求。接口偶尔没应答、429、5xx 是常事，不重试的话一次抖动就少一个人的数。"""
        for delay in (*MARKET_RETRY_DELAYS, None):
            await wait()
            sent = time.monotonic()
            resp = await self._get(path, params, bucket)
            if resp is not None and resp.status_code != 429 and resp.status_code < 500:
                self._market_fail_run = 0
                return resp
            self._market_fail_run += 1
            if (delay is None or self._market_fail_run >= MARKET_DOWN_RUN
                    or time.monotonic() - sent > MARKET_SLOW_SEC):
                return resp
            await asyncio.sleep(delay)
        return None

    async def _get_market_other(self, path: str, params: Optional[Dict[str, Any]]) -> Optional[httpx.Response]:
        return await self._get_market(path, params, self.bucket_other, self._wait_market_other)

    @staticmethod
    def _outcome_price(o: Dict[str, Any]) -> Optional[float]:
        bid = _plain_float(o["bestBid"].get("price")) if isinstance(o.get("bestBid"), dict) else None
        ask = _plain_float(o["bestAsk"].get("price")) if isinstance(o.get("bestAsk"), dict) else None
        if bid is not None and ask is not None:
            return round((bid + ask) / 2.0, 4)
        return round(bid, 4) if bid is not None else (round(ask, 4) if ask is not None else None)

    @staticmethod
    def _pick_default_market(markets: List[Dict[str, Any]]) -> Optional[Dict[str, Any]]:
        """没点名要哪个盘口时，默认看哪个（赛事先看胜负盘）。点名了的不能走这里，见 _resolve_market_query。"""
        valid = [m for m in markets if isinstance(m, dict) and m.get("id") is not None]
        if not valid:
            return None
        visible = [m for m in valid if m.get("isVisible", True)] or valid
        for m in visible:
            if str(m.get("marketType") or "").upper() == "SPORTS_MONEYLINE":
                return m
        for m in visible:
            if str(m.get("tradingStatus") or "").upper() == "OPEN":
                return m
        return visible[0]

    async def _fetch_category_data(self, slug: str, refresh: bool = False) -> Tuple[Optional[Dict[str, Any]], str]:
        key = slug.lower()
        now = time.time()
        if not refresh:
            hit = self._market_cat_cache.get(key)
            if hit is not None and now - hit[0] < MARKET_TTL_SEC:
                self._market_cat_cache.move_to_end(key)
                return hit[1], ""
            hit404 = self._market_cat_404_cache.get(key)
            if hit404 is not None:
                ttl404 = 15.0 if _SLUG_TS_RE.search(key) else MARKET_TTL_SEC
                if now - hit404 < ttl404:
                    self._market_cat_404_cache.move_to_end(key)
                    return None, "404"
                self._market_cat_404_cache.pop(key, None)
        else:
            self._market_cat_404_cache.pop(key, None)
        resp = await self._get_market_other(f"/v1/categories/{quote(slug, safe='')}", {"includeStats": "true"})
        if resp is None:
            return None, "Predict 接口没有应答，稍后再试"
        if resp.status_code == 404:
            self._cache_lru(self._market_cat_404_cache, key, time.time(), 256)
            return None, "404"
        if resp.status_code in (401, 403):
            return None, f"接口拒绝访问（HTTP {resp.status_code}），检查 PREDICT_API_KEY"
        if resp.status_code != 200:
            return None, f"查询市场失败（HTTP {resp.status_code}）"
        try:
            data = (resp.json() or {}).get("data")
        except (ValueError, AttributeError):
            return None, "接口返回的不是合法 JSON"
        if not isinstance(data, dict):
            return None, "未找到该市场"
        self._market_cat_404_cache.pop(key, None)
        self._market_cat_cache[key] = (time.time(), data)
        self._market_cat_cache.move_to_end(key)
        while len(self._market_cat_cache) > 128:
            self._market_cat_cache.popitem(last=False)
        return data, ""

    async def _fetch_sports_siblings(
        self, cat: Dict[str, Any], refresh: bool = False,
    ) -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
        """对体育/电竞单场赛事自动探测主分类及全部关联子分类（让分、大小球、半场、角球、精确比分等），并做 5 分钟缓存。"""
        if not _is_sports_fixture_cat(cat):
            return cat, [cat]
        cur_slug = str(cat.get("slug") or "").strip()
        parent_slug = _parent_slug_of_cat(cat)
        if not parent_slug:
            return cat, [cat]
        cache_key = parent_slug.lower()
        now = time.time()
        if not refresh:
            hit = self._market_siblings_cache.get(cache_key)
            if hit is not None and now - hit[0] < MARKET_TTL_SEC:
                self._market_siblings_cache.move_to_end(cache_key)
                return hit[1], hit[2]

        probe_slugs: List[str] = []
        if cur_slug.lower() != cache_key:
            probe_slugs.append(parent_slug)
        for suf in _SPORTS_CHILD_SUFFIXES:
            cand = f"{parent_slug}{suf}"
            if cand.lower() != cur_slug.lower():
                probe_slugs.append(cand)

        results = await asyncio.gather(
            *(self._fetch_category_data(s, refresh=refresh) for s in probe_slugs),
            return_exceptions=True,
        )
        found: Dict[str, Dict[str, Any]] = {}
        if cur_slug:
            found[cur_slug.lower()] = cat
        had_transient_err = False
        for s, res in zip(probe_slugs, results):
            if isinstance(res, BaseException):
                had_transient_err = True
                continue
            cdata, cerr = res
            if cdata is not None:
                cslug = str(cdata.get("slug") or s).strip().lower()
                found[cslug] = cdata
            elif cerr and cerr != "404":
                had_transient_err = True

        parent_cat = found.get(cache_key) or cat
        ordered: List[Dict[str, Any]] = []
        seen_slugs: "set[str]" = set()
        for s in (parent_slug, *(f"{parent_slug}{suf}" for suf in _SPORTS_CHILD_SUFFIXES), cur_slug):
            sk = s.lower()
            if sk and sk not in seen_slugs and sk in found:
                seen_slugs.add(sk)
                ordered.append(found[sk])
        if not ordered:
            ordered = [parent_cat]
        if not had_transient_err:
            self._cache_lru(self._market_siblings_cache, cache_key, (time.time(), parent_cat, ordered), 64)
        return parent_cat, ordered

    async def _fetch_market_detail(self, market_id: int, refresh: bool = False) -> Tuple[Optional[Dict[str, Any]], str]:
        mid = int(market_id)
        now = time.time()
        if not refresh:
            hit = self._market_detail_cache.get(mid)
            if hit is not None and now - hit[0] < MARKET_TTL_SEC:
                self._market_detail_cache.move_to_end(mid)
                return hit[1], ""
            hit404 = self._market_detail_404_cache.get(mid)
            if hit404 is not None:
                if now - hit404 < MARKET_DETAIL_404_TTL_SEC:
                    return None, f"未找到市场 #{mid}"
                self._market_detail_404_cache.pop(mid, None)
        else:
            self._market_detail_404_cache.pop(mid, None)
        resp = await self._get_market_other(f"/v1/markets/{mid}", {"includeStats": "true"})
        if resp is None:
            return None, "Predict 接口没有应答，稍后再试"
        if resp.status_code == 404:
            self._cache_lru(self._market_detail_404_cache, mid, time.time(), 512)
            return None, f"未找到市场 #{mid}"
        if resp.status_code in (401, 403):
            return None, f"接口拒绝访问（HTTP {resp.status_code}），检查 PREDICT_API_KEY"
        if resp.status_code != 200:
            return None, f"查询市场详情失败（HTTP {resp.status_code}）"
        try:
            data = (resp.json() or {}).get("data")
        except (ValueError, AttributeError):
            return None, "接口返回的不是合法 JSON"
        if not isinstance(data, dict) or str(data.get("id")) != str(mid):
            return None, f"未找到市场 #{mid}"
        self._market_detail_404_cache.pop(mid, None)
        self._cache_lru(self._market_detail_cache, mid, (time.time(), data), 128)
        return data, ""

    def _local_market_totals(self, mid: int, now: float) -> Tuple[float, float]:
        """本地实时内存账本里该市场的 (成交额, 持仓份额) 合计；按市场缓存 LOCAL_METRICS_TTL_SEC 秒，
        免得每次轮询都把这个市场的全部持仓扫一遍。"""
        hit = self._local_mkt_cache.get(mid)
        if hit is not None and now - hit[0] < LOCAL_METRICS_TTL_SEC:
            return hit[1], hit[2]
        local_vol = 0.0
        local_shares = 0.0
        lm = self.markets.get(mid)
        if lm is not None and lm.wallets:
            for w in lm.wallets:
                p = self.pos.get((w, mid))
                if p is None:
                    continue
                if p.vol > 0.0:
                    local_vol += p.vol
                for sh in p.shares.values():
                    if sh > MARKET_DUST_SHARES:
                        local_shares += sh
        self._cache_lru(self._local_mkt_cache, mid, (now, local_vol, local_shares), 2048)
        return local_vol, local_shares

    def _sub_market_metrics(
        self,
        mid: int,
        item: Optional[Dict[str, Any]] = None,
        cat_stats: Optional[Dict[str, Any]] = None,
        cat_count: int = 0,
    ) -> Dict[str, Any]:
        """汇总单个子盘口已知的成交额、流动性、本地账本成交与已分析持仓份额（零额外请求）。"""
        now = time.time()
        stats_src: Dict[str, Any] = {}
        if isinstance(item, dict) and isinstance(item.get("stats"), dict):
            stats_src = item["stats"]
        if not stats_src:
            hit_s = self._market_stats_cache.get(mid)
            if hit_s is not None and now - hit_s[0] < MARKET_TTL_SEC:
                stats_src = hit_s[1]
        if not stats_src:
            hit_d = self._market_detail_cache.get(mid)
            if hit_d is not None and now - hit_d[0] < MARKET_TTL_SEC and isinstance(hit_d[1].get("stats"), dict):
                stats_src = hit_d[1]["stats"]

        vol_total = _first_float(stats_src.get("volumeTotalUsd"))
        vol_24h = _first_float(stats_src.get("volume24hUsd"))
        liq = _first_float(stats_src.get("totalLiquidityUsd"))

        # 本地实时内存账本（WS/轮询记账），短缓存
        local_vol, local_shares = self._local_market_totals(mid, now)

        # 已分析过的子市场缓存：直接复用精确两方总份额与持有人数
        shares_total: Optional[float] = None
        holders_total: Optional[int] = None
        st = self._market_states.get(mid)
        if st is not None and now - st["created_at"] < MARKET_TTL_SEC and st["state"] != "error":
            if st["state"] == "done" or st.get("matches_count", 0) > 0:
                if st.get("shares_total") is not None:
                    shares_total = round(float(st["shares_total"]), 2)
                if st.get("holders_total") is not None:
                    holders_total = int(st["holders_total"])
            st_mkt = st.get("market") or {}
            if vol_total is None and st_mkt.get("volume_total") is not None:
                vol_total = _first_float(st_mkt.get("volume_total"))
            if vol_24h is None and st_mkt.get("volume_24h") is not None:
                vol_24h = _first_float(st_mkt.get("volume_24h"))
            if liq is None and st_mkt.get("liquidity") is not None:
                liq = _first_float(st_mkt.get("liquidity"))

        if shares_total is None and local_shares > 0.0:
            shares_total = round(local_shares, 2)

        cat_vol = _first_float(cat_stats.get("volumeTotalUsd")) if isinstance(cat_stats, dict) else None
        if vol_total is None and isinstance(cat_stats, dict):
            if cat_count == 1 and cat_vol is not None:
                vol_total = cat_vol
                if vol_24h is None:
                    vol_24h = _first_float(cat_stats.get("volume24hUsd"))
                if liq is None:
                    liq = _first_float(cat_stats.get("totalLiquidityUsd"))
            elif cat_vol is not None and cat_vol <= 0.0 and local_vol <= 0.0 and not (shares_total and shares_total > 0.0):
                # 整组分类成交为 0 时直接标 0，排序时自动跳过这些空分组，省掉大量无效接口请求
                vol_total = 0.0
                if vol_24h is None:
                    vol_24h = 0.0

        return {
            "volume_total": round(vol_total, 2) if vol_total is not None else None,
            "volume_24h": round(vol_24h, 2) if vol_24h is not None else None,
            "liquidity": round(liq, 2) if liq is not None else None,
            "shares_total": shares_total,
            "holders_total": holders_total,
            "local_vol": round(local_vol, 2) if local_vol > 0.0 else None,
            "cat_volume": round(cat_vol, 2) if cat_vol is not None else None,
        }

    async def _fetch_market_stats(self, mid: int, refresh: bool = False) -> Optional[Dict[str, Any]]:
        now = time.time()
        if not refresh:
            hit = self._market_stats_cache.get(mid)
            if hit is not None and now - hit[0] < MARKET_TTL_SEC:
                self._market_stats_cache.move_to_end(mid)
                return hit[1]
            hit_d = self._market_detail_cache.get(mid)
            if hit_d is not None and now - hit_d[0] < MARKET_TTL_SEC and isinstance(hit_d[1].get("stats"), dict):
                st_d = hit_d[1]["stats"]
                self._cache_lru(self._market_stats_cache, mid, (hit_d[0], st_d), 512)
                return st_d
        await self._wait_market_other()
        resp = await self._get(f"/v1/markets/{mid}/stats", None, self.bucket_other)
        if resp is None or resp.status_code != 200:
            return None
        try:
            data = (resp.json() or {}).get("data")
        except (ValueError, AttributeError):
            return None
        if not isinstance(data, dict):
            return None
        self._cache_lru(self._market_stats_cache, mid, (time.time(), data), 512)
        self._sub_stats_ver += 1
        return data

    async def market_sub_stats(self, mids: List[int], refresh: bool = False) -> Dict[str, Any]:
        """按需批量补拉子盘口成交额/流动性（带 5 分钟缓存与限并发），供前端子选项按份额/成交排序。"""
        uniq: List[int] = []
        seen: "set[int]" = set()
        for raw in mids:
            try:
                m = int(raw)
            except (TypeError, ValueError):
                continue
            if m > 0 and m not in seen:
                seen.add(m)
                uniq.append(m)
                if len(uniq) >= 50:
                    break
        if uniq:
            sem = asyncio.Semaphore(6)

            async def _one(mid: int) -> None:
                async with sem:
                    await self._fetch_market_stats(mid, refresh=refresh)

            await asyncio.gather(*(_one(m) for m in uniq))
        out = {str(m): self._sub_market_metrics(m) for m in uniq}
        return {"stats": out}

    async def _resolve_market_query(
        self, q: str, market_id: Optional[int], refresh: bool,
    ) -> Tuple[Optional[Dict[str, Any]], Optional[Dict[str, Any]], str]:
        parsed = parse_market_input(q)
        if parsed is None:
            return None, None, "请输入 predict.fun 市场链接、slug 或市场 ID"
        kind, val, opt_mid = parsed
        want_mid = market_id if market_id is not None and market_id > 0 else opt_mid
        cat: Optional[Dict[str, Any]] = None
        parent_cat: Optional[Dict[str, Any]] = None
        all_cats: List[Dict[str, Any]] = []
        mkt: Optional[Dict[str, Any]] = None

        if kind == "slug":
            cat, err = await self._fetch_category_data(val, refresh=refresh)
            if cat is None and err == "404":
                sm = _SERIES_RE.fullmatch(val)
                if sm:
                    # 直接粘贴了系列名（如 btc-updown-5m）→ 自动定位到当前进行中的轮次
                    _, unit_sec = _SERIES_UNITS[sm["u"]]
                    step = int(sm["n"]) * unit_sec
                    cur_ts = int(time.time() // step) * step
                    for off in (0, -step, step):
                        cand_cat, cand_err = await self._fetch_category_data(f"{val}-{cur_ts + off}", refresh=refresh)
                        if cand_cat is not None:
                            cat, err = cand_cat, ""
                            break
                        err = cand_err
            if cat is None:
                if err == "404" and _MARKET_ID_RE.fullmatch(val):
                    kind = "id"
                elif err == "404":
                    st_m = _SLUG_TS_RE.search(val)
                    if (st_m and _SERIES_RE.match(val[:st_m.start()])) or _SERIES_RE.fullmatch(val):
                        return None, None, "该轮次市场暂未开盘或已下架，可点击「当前轮」或换其它轮次"
                    return None, None, "未找到该市场，请检查链接是否正确"
                else:
                    return None, None, err
            else:
                cat_mkts = cat.get("markets") or []
                pre_mid = want_mid
                if pre_mid is None:
                    pre_pick = self._pick_default_market(cat_mkts)
                    if pre_pick is not None:
                        pre_mid = int(pre_pick["id"])
                pre_detail: Optional[Dict[str, Any]] = None
                pre_err = ""
                if pre_mid is not None:
                    (parent_cat, all_cats), (pre_detail, pre_err) = await asyncio.gather(
                        self._fetch_sports_siblings(cat, refresh=refresh),
                        self._fetch_market_detail(pre_mid, refresh=refresh),
                    )
                else:
                    parent_cat, all_cats = await self._fetch_sports_siblings(cat, refresh=refresh)
                merged_mkts: List[Dict[str, Any]] = []
                seen_mids: "set[int]" = set()
                for c_obj in all_cats:
                    for item in (c_obj.get("markets") or []):
                        if isinstance(item, dict) and item.get("id") is not None:
                            imid = int(item["id"])
                            if imid not in seen_mids:
                                seen_mids.add(imid)
                                merged_mkts.append(item)
                if want_mid is not None:
                    # 点名要的盘口：给不了就报错，绝不换成别的。它所在的子分类（让分、大小球……）没查到时，
                    # 列表里就没有它，以前会落到默认的胜负盘上，页面还当成查成功了
                    mkt = pre_detail
                    if mkt is None:
                        mkt = next((m for m in merged_mkts if int(m["id"]) == want_mid), None)
                    if mkt is None:
                        return None, None, pre_err or f"未找到市场 #{want_mid}"
                    own = str(mkt.get("categorySlug") or "").strip()
                    if want_mid not in seen_mids and own and (
                        _parent_slug_of_cat({"slug": own}).lower() != _parent_slug_of_cat(parent_cat or cat).lower()
                    ):
                        kind = "id"          # 盘口不属于链接里的那场：以点名的盘口为准，按它自己那场来
                else:
                    chosen = self._pick_default_market(cat_mkts or merged_mkts)
                    if chosen is None:
                        return None, None, "该页面下没有可分析的子市场"
                    mkt = pre_detail
                    if mkt is None or int(mkt["id"]) != int(chosen["id"]):
                        mkt = (await self._fetch_market_detail(int(chosen["id"]), refresh=refresh))[0] or chosen
        if kind != "slug":
            mkt, err = await self._fetch_market_detail(want_mid or int(val), refresh=refresh)
            if mkt is None:
                return None, None, err or "未找到该市场"
            cat, parent_cat, all_cats = None, None, []
            cslug = str(mkt.get("categorySlug") or "").strip()
            if cslug:
                cat, _ = await self._fetch_category_data(cslug, refresh=refresh)
                if cat is not None:
                    parent_cat, all_cats = await self._fetch_sports_siblings(cat, refresh=refresh)

        assert mkt is not None
        mid = int(mkt["id"])
        base_cat = parent_cat or cat
        slug = str((base_cat or {}).get("slug") or mkt.get("categorySlug") or "").strip()
        cat_stats = (base_cat or {}).get("stats") if isinstance((base_cat or {}).get("stats"), dict) else {}
        mkt_stats = mkt.get("stats") if isinstance(mkt.get("stats"), dict) else {}

        # 提取主客队顺序，供让分盘按主队/客队分组排序
        team_groups: List[List[str]] = []
        if isinstance(base_cat, dict):
            raw_teams = ((base_cat.get("variantDetails") or {}).get("sports") or {}).get("teams") or base_cat.get("teams") or []
            if isinstance(raw_teams, list):
                for tm in raw_teams:
                    if isinstance(tm, dict):
                        aliases = [str(tm.get(tk) or "").strip() for tk in ("abbreviation", "alias", "name")]
                        aliases = [a for a in aliases if a]
                        if aliases:
                            team_groups.append(aliases)

        raw_entries: List[Tuple[Dict[str, Any], str, str, Optional[Dict[str, Any]], int]] = []
        seen_sub: "set[int]" = set()
        if all_cats:
            for c_obj in all_cats:
                cv = str(c_obj.get("marketVariant") or "")
                cs = str(c_obj.get("slug") or "")
                c_st = c_obj.get("stats") if isinstance(c_obj.get("stats"), dict) else None
                c_mkts = [it for it in (c_obj.get("markets") or []) if isinstance(it, dict) and it.get("id") is not None]
                c_cnt = len(c_mkts)
                for item in c_mkts:
                    imid = int(item["id"])
                    if imid not in seen_sub:
                        seen_sub.add(imid)
                        raw_entries.append((item, cv, cs, c_st, c_cnt))
        if mid not in seen_sub:
            raw_entries.append((
                mkt,
                str((cat or {}).get("marketVariant") or mkt.get("marketVariant") or ""),
                str(mkt.get("categorySlug") or slug),
                cat_stats or None,
                1,
            ))

        sub_markets: List[Dict[str, Any]] = []
        for item, cv, cs, c_st, c_cnt in raw_entries:
            imid = int(item["id"])
            if refresh:
                self._market_stats_cache.pop(imid, None)
                self._local_mkt_cache.pop(imid, None)
                if imid != mid:
                    self._market_detail_cache.pop(imid, None)
            item_outs = [o for o in (item.get("outcomes") or []) if isinstance(o, dict)]
            outs = [str(o.get("name") or "") for o in item_outs]
            yes_price = self._outcome_price(item_outs[0]) if item_outs else None
            item_status = str(item.get("status") or "").upper()
            item_resolved = item_status == "RESOLVED" or any(
                str(o.get("status") or "").upper() in ("WON", "LOST") for o in item_outs
            )
            gk, glab, gord = _sub_market_group(item, cv, cs)
            raw_title = " ".join(str(item.get("title") or item.get("question") or f"#{imid}").split())[:120]
            sub_metrics = self._sub_market_metrics(imid, item=item, cat_stats=c_st, cat_count=c_cnt)
            sub_markets.append({
                "id": imid,
                "title": _clean_sub_title(raw_title, gk) if gk else raw_title,
                "question": " ".join(str(item.get("question") or item.get("title") or "").split())[:180],
                "status": item_status,
                "trading_status": str(item.get("tradingStatus") or ""),
                "resolved": item_resolved,
                "yes_price": yes_price,
                "outcomes": outs,
                "market_type": str(item.get("marketType") or ""),
                "group": gk,
                "group_label": glab,
                "group_order": gord,
                "line": _sports_line(item),
                **sub_metrics,
            })
        if len(sub_markets) > 1 and any(sm["group"] for sm in sub_markets):
            sub_markets = _sort_sub_markets(sub_markets, team_groups)

        outcomes = []
        for idx, o in enumerate(mkt.get("outcomes") or []):
            if not isinstance(o, dict):
                continue
            tok = _token_of(o)
            if not tok:
                continue
            outcomes.append({
                "index": idx,
                "token": tok,
                "name": " ".join(str(o.get("name") or f"选项 {idx + 1}").split())[:80],
                "status": str(o["status"]).upper() if o.get("status") else None,
                "price": self._outcome_price(o),
            })
        _format_spread_outcomes(mkt, outcomes)

        status_u = str(mkt.get("status") or "").upper()
        resolved = status_u == "RESOLVED" or any(o["status"] in ("WON", "LOST") for o in outcomes)
        mkt_with_series = {**mkt, "seriesSlug": mkt.get("seriesSlug") or (base_cat or {}).get("seriesSlug") or ""}
        m_group, _, _ = classify_market(mkt_with_series, (base_cat or {}).get("tags"))
        cat_starts_at = _cat_start_ts(base_cat)
        s_meta = series_meta(mkt_with_series, slug)
        live_from = market_live_from(mkt_with_series, group=m_group, cat_starts_at=cat_starts_at)
        live_kind = market_live_kind(mkt_with_series, group=m_group)
        if live_from is None and s_meta is not None:
            live_from = s_meta["window_start"]
            live_kind = "window"
        cat_info = {
            "slug": slug,
            "title": " ".join(str((base_cat or {}).get("title") or mkt.get("question") or mkt.get("title") or f"#{mid}").split())[:160],
            "holders_count": int(cat_stats["holdersCount"]) if isinstance(cat_stats.get("holdersCount"), (int, float)) else None,
            "markets": sub_markets,
        }
        # 多子盘口赛事不要拿主分类（胜负盘）的成交额/流动性去兜底某个 0 成交的子盘口
        use_cat_stats = len(sub_markets) <= 1
        mkt_info = {
            "id": mid,
            "title": " ".join(str(mkt.get("title") or mkt.get("question") or f"#{mid}").split())[:160],
            "question": " ".join(str(mkt.get("question") or mkt.get("title") or "").split())[:200],
            "slug": slug,
            "url": self._market_url(slug),
            "status": status_u or str(mkt.get("tradingStatus") or ""),
            "trading_status": str(mkt.get("tradingStatus") or ""),
            "resolved": resolved,
            "live_from": live_from,
            "live_kind": live_kind,
            "series": s_meta,
            "volume_total": _first_float(mkt_stats.get("volumeTotalUsd"), cat_stats.get("volumeTotalUsd") if use_cat_stats else None),
            "volume_24h": _first_float(mkt_stats.get("volume24hUsd"), cat_stats.get("volume24hUsd") if use_cat_stats else None),
            "liquidity": _first_float(mkt_stats.get("totalLiquidityUsd"), cat_stats.get("totalLiquidityUsd") if use_cat_stats else None),
            "outcomes": outcomes,
        }
        return cat_info, mkt_info, ""

    def _reap_abandoned_market_jobs(
        self, now: float, *, keep_mid: int, same_slug: str = "", same_series: str = "",
    ) -> None:
        """取消已被用户放弃轮询（> 8 秒无问询）、同事件旧子市场或同系列旧轮次的任务，防止连点下一轮卡死在 busy。"""
        for k, t in list(self._market_jobs.items()):
            if k == keep_mid or t.done():
                continue
            st = self._market_states.get(k)
            if st is None:
                t.cancel()
                continue
            stale = now - float(st.get("last_polled_at") or st.get("created_at") or 0.0) > 8.0
            st_mkt = st.get("market") or {}
            sibling = bool(same_slug) and str(st_mkt.get("slug") or "").lower() == same_slug.lower()
            st_series = str((st_mkt.get("series") or {}).get("slug") or "").lower()
            same_ser = bool(same_series) and st_series == same_series.lower()
            if stale or sibling or same_ser:
                t.cancel()
                self._market_jobs.pop(k, None)
                if st.get("state") == "running":
                    st["state"] = "error"
                    st["phase"] = "error"
                    st["error"] = "已切换至其它市场"

    def _sync_market_tiers(self, st: Dict[str, Any], metrics: List[str]) -> bool:
        """同步请求所需的盈亏曲线档位；若新增了未拉取的档位返回 True（需增量补拉）。"""
        req_tiers = pnl_metric_tiers(metrics)
        need_curve = any(m.endswith("h") for m in metrics)
        added = req_tiers - st["req_tiers"]
        curve_added = need_curve and not st["need_1d_curve"]
        if not added and not curve_added:
            return False
        st["req_tiers"].update(req_tiers)
        if need_curve:
            st["need_1d_curve"] = True
            # 若某些钱包的 1d 此前走了 off_day 快捷缓存（没有小时曲线），清掉 1d 标记以便补拉曲线
            for w in list(st["enriched_tiers"]["1d"]):
                hit = self._pnl1_cache.get(w)
                if hit is None or (hit[1] is not None and not hit[3]):
                    st["enriched_tiers"]["1d"].discard(w)
        st["req_ver"] = int(st.get("req_ver") or 0) + 1
        st["enriched_wallets"] = {
            w for w in st["enriched_wallets"]
            if all(w in st["enriched_tiers"][t] for t in st["req_tiers"])
            and (st["market"]["resolved"] or w in st["pos_attempted"])
        }
        return True

    def _market_state_fresh(self, mid: int, st: Dict[str, Any], now: float) -> bool:
        """这份分析状态还能不能接着用（不能就整份重新分析）。

        以前只看"开始分析到现在不到 MARKET_TTL_SEC 秒"。查得久的分析（每边 200 个钱包、又赶上限速，
        要 5 分钟以上）到点还没做完，下一次轮询就把它取消、连成交一起从头重拉，页面永远等不到结果；
        做了 4 分半的，结果只能看半分钟。现在：还在跑的一直算数；做完的从第一次做完那一刻起算
        （ready_at；之后调大 top / 加周期的补查不往后延，成交明细的新旧还是有上限）。"""
        if st.get("state") == "error":
            return False
        job = self._market_jobs.get(mid)
        if job is not None and not job.done():
            return True
        if st.get("partial_error") and now - float(st.get("fetched_at") or 0.0) > MARKET_RETRY_AFTER_SEC:
            return False                # 成交没拉全的：再打开就整份重来，不拿残缺的结果用满 5 分钟
        return now - float(st.get("ready_at") or st.get("created_at") or 0.0) < MARKET_TTL_SEC

    def _market_job_watched(self, now: float) -> bool:
        """有没有仍在跑、而且最近 MARKET_ABANDON_SEC 秒内还有人轮询的市场分析任务。"""
        for k, job in self._market_jobs.items():
            if job.done():
                continue
            st = self._market_states.get(k)
            if st is None:
                continue
            if now - float(st.get("last_polled_at") or st.get("created_at") or 0.0) <= MARKET_ABANDON_SEC:
                return True
        return False

    def _poll_market_state(
        self, mid: int, st: Dict[str, Any], q: str, top: int, m_list: List[str], now: float,
        cat_info: Optional[Dict[str, Any]] = None,
    ) -> Optional[Dict[str, Any]]:
        """复用 5 分钟内的分析状态：任务在跑就回快照；已完成但 top / 周期不够、有人没查到、或上次因没人轮询
        中途停下（incomplete）就续跑补查（不重拉成交）。返回 None 表示这份状态没法复用。"""
        if cat_info is not None and st.get("category") is not cat_info:
            st["category"] = cat_info
            st["cat_ver"] = int(st.get("cat_ver") or 0) + 1
        st["query"] = q
        st["last_polled_at"] = now
        self._market_states.move_to_end(mid)
        tier_need = self._sync_market_tiers(st, m_list)
        job = self._market_jobs.get(mid)
        if job is not None and not job.done():
            if top > st["target_top"]:
                st["target_top"] = top
            return self._build_market_response(st, top, m_list)
        if st["state"] != "done":
            return None
        # 有没查到的：过一会儿再打开就补查一遍（页面做完就不轮询了，不会因此一直查）
        retry = bool(st.get("failed")) and now - st["fetched_at"] > MARKET_RETRY_AFTER_SEC
        if st["target_top"] >= top and not tier_need and not st.get("incomplete") and not retry:
            return self._build_market_response(st, top, m_list)
        st["target_top"] = max(st["target_top"], top)
        st["state"] = "running"
        st["phase"] = "enriching"
        st["error"] = ""
        st["incomplete"] = False
        self._start_market_job(mid, st, skip_matches=True)
        return self._build_market_response(st, top, m_list)

    def _market_busy_response(
        self, q: str, market_id: Optional[int], top: int, m_list: List[str], wait: float,
    ) -> Dict[str, Any]:
        """限速桶暂停、解析市场要真发请求时，直接回前端已支持的 busy（前端会自动隔几秒重试），
        不让请求挂到网页 20 秒连接超时被掐断。手上有这个市场的旧状态就带上，页面不至于清空。"""
        retry = max(1, int(math.ceil(wait)))
        msg = f"Predict 接口额度暂时用满，先让给告警，约 {retry} 秒后自动重试"
        st = self._market_states.get(int(market_id)) if market_id else None
        if st is not None and st.get("state") != "error" and "wallets" in st and "outcomes" in (st.get("market") or {}):
            base = self._build_market_response(st, top, m_list)
            return {**base, "state": "busy", "phase": "busy", "error": msg, "retry_after": retry}
        out: Dict[str, Any] = {
            "state": "busy", "phase": "busy", "error": msg, "retry_after": retry,
            "query": q, "tz": self.clock.tz_name, "top": top, "metrics": m_list,
        }
        if st is not None:
            out["category"] = st.get("category")
            out["market"] = {k: v for k, v in (st.get("market") or {}).items() if k != "outcomes"}
        return out

    async def market_holders(
        self,
        q: str,
        market_id: Optional[int] = None,
        top: int = MARKET_DEFAULT_TOP,
        refresh: bool = False,
        metrics: Optional[Any] = None,
    ) -> Optional[Dict[str, Any]]:
        """市场分析：输入市场链接 / slug / ID，查两边持有者各自定义周期的盈亏及两边合计。

        后台拉成交 + 核对持仓 + 按需查官方 PnL 曲线（1d 小时 / 30d 日线 / all 全历史），
        接口每次立即返回当前快照（含进度与已查到的部分），前端每 1.5 秒轮询一次直到 state == 'done'。
        结果缓存 5 分钟；调大 top 或新增超过 30 天的周期时复用已有数据增量补查。"""
        if parse_market_input(q) is None:
            return None
        top = max(1, min(MARKET_MAX_TOP, int(top)))
        m_list = parse_pnl_metrics(metrics)
        now = time.time()
        # 轮询时前端带上已解析好的 market_id：直接走内存快照，不重查分类/市场详情
        if not refresh and market_id is not None and market_id > 0:
            st0 = self._market_states.get(int(market_id))
            if st0 is not None and st0.pop("untold", False) and now - st0["updated_at"] < MARKET_ABANDON_SEC:
                # 刚分析失败：把原因告诉网页，再点一次才重新分析。以前这里直接从头再来，接口不通时网页一直停在
                # "已拉 0 笔"，后台一两秒就重开一轮，直到次数用完
                return self._build_market_response(st0, top, m_list)
            if st0 is not None and self._market_state_fresh(int(market_id), st0, now):
                reused = self._poll_market_state(int(market_id), st0, q, top, m_list, now)
                if reused is not None:
                    return reused

        # 解析市场要查分类 / 市场详情：限速桶暂停时只给缓存命中留一点时间，要真发请求就回 busy；
        # 平时也最多等 MARKET_RESOLVE_TIMEOUT_SEC 秒，保证在网页 20 秒连接超时之前给出 JSON 应答
        paused = time.monotonic() < self.bucket_other.pause_until
        try:
            cat_info, mkt_info, err = await asyncio.wait_for(
                self._resolve_market_query(q, market_id, refresh),
                MARKET_RESOLVE_PAUSED_SEC if paused else MARKET_RESOLVE_TIMEOUT_SEC,
            )
        except asyncio.TimeoutError:
            wait = self.bucket_other.pause_until - time.monotonic()
            if wait > 0:
                return self._market_busy_response(q, market_id, top, m_list, wait)
            return {
                "state": "error", "phase": "error", "error": "查询市场超时（Predict 接口太慢），请稍后再试",
                "query": q, "tz": self.clock.tz_name, "top": top, "metrics": m_list,
            }
        if err or mkt_info is None or cat_info is None:
            return {
                "state": "error", "phase": "error", "error": err or "未找到该市场",
                "query": q, "tz": self.clock.tz_name, "top": top, "metrics": m_list,
            }

        mid = int(mkt_info["id"])
        now = time.time()
        st = self._market_states.get(mid)
        job = self._market_jobs.get(mid)
        running = job is not None and not job.done()

        if st is not None and not refresh and self._market_state_fresh(mid, st, now):
            reused = self._poll_market_state(mid, st, q, top, m_list, now, cat_info=cat_info)
            if reused is not None:
                return reused

        self._reap_abandoned_market_jobs(
            now,
            keep_mid=mid,
            same_slug=str(mkt_info.get("slug") or ""),
            same_series=str((mkt_info.get("series") or {}).get("slug") or ""),
        )
        while self._market_starts and now - self._market_starts[0] > 600.0:
            self._market_starts.popleft()
        live_jobs = sum(1 for k, t in self._market_jobs.items() if k != mid and not t.done())
        if live_jobs >= MARKET_JOB_MAX or len(self._market_starts) >= MARKET_STARTS_PER_10MIN:
            if st is not None and st["state"] == "done":
                return self._build_market_response(st, top, m_list)
            return {
                "state": "busy", "phase": "busy", "error": "同时分析的市场太多了，请稍等几秒再试",
                "query": q, "tz": self.clock.tz_name, "top": top, "metrics": m_list,
                "category": cat_info, "market": mkt_info,
            }

        if running and job is not None:
            job.cancel()
        self._market_starts.append(now)
        req_tiers = pnl_metric_tiers(m_list)
        st = {
            "mid": mid, "query": q, "state": "running", "phase": "matches", "error": "",
            "partial_error": "", "created_at": now, "updated_at": now, "last_polled_at": now, "fetched_at": 0.0,
            "target_top": top, "refresh": refresh, "category": cat_info, "market": mkt_info,
            "wallets": {}, "last_prices": {}, "live_pos": {}, "verified_wallets": set(),
            "pos_attempted": set(), "enriched_wallets": set(),
            "req_tiers": set(req_tiers), "need_1d_curve": any(m.endswith("h") for m in m_list),
            "req_ver": 0, "enriched_tiers": {"1d": set(), "30d": set(), "all": set()},
            "matches_pages": 0, "matches_count": 0, "volume_phase": None,
            "matches_truncated": False, "rate_limited": False, "failed": {},
            # rank_ver：wallets / live_pos / 选项列表变了才 +1（排序缓存用）；enrich_ver：每补完一个钱包 +1；
            # cat_ver：分类信息换了 +1；incomplete：没人轮询时中途停下，下次轮询续跑
            "rank_ver": 0, "enrich_ver": 0, "cat_ver": 0, "incomplete": False,
        }
        self._market_states[mid] = st
        self._market_states.move_to_end(mid)
        while len(self._market_states) > 16:
            old_mid, _ = self._market_states.popitem(last=False)
            old_job = self._market_jobs.get(old_mid)
            if old_job is not None and not old_job.done():
                old_job.cancel()
        self._start_market_job(mid, st, skip_matches=False)
        return self._build_market_response(st, top, m_list)

    def _start_market_job(self, mid: int, st: Dict[str, Any], *, skip_matches: bool) -> None:
        task = asyncio.get_running_loop().create_task(self._market_job(mid, st, skip_matches=skip_matches))
        self._market_jobs[mid] = task

        def _done(t: "asyncio.Task[None]") -> None:
            if self._market_jobs.get(mid) is t:
                self._market_jobs.pop(mid, None)

        task.add_done_callback(_done)

    @staticmethod
    def _market_failed(st: Dict[str, Any], error: str) -> None:
        st.update(state="error", phase="error", error=error, updated_at=time.time(), rate_limited=False, untold=True)

    async def _market_job(self, mid: int, st: Dict[str, Any], *, skip_matches: bool) -> None:
        try:
            if not skip_matches:
                ok = await self._fetch_market_matches(st)
                if not ok:
                    return
            st["phase"] = "enriching"
            st["updated_at"] = time.time()
            complete = await self._enrich_market_holders(st)
            st["state"] = "done"
            st["phase"] = "done"
            st["fetched_at"] = time.time()
            st["updated_at"] = st["fetched_at"]
            st.setdefault("ready_at", st["fetched_at"])     # 第一次做完的时刻，见 _market_state_fresh
            st["rate_limited"] = False
            if complete is False:
                # 没人轮询了，中途停下：标成 incomplete，下次有人轮询就续跑补查（refresh 标记留着，
                # 续跑时剩下还没查的钱包照样强制拉新数据）
                st["incomplete"] = True
                LOG.info("[board] 市场分析 %s 超过 %.0f 秒没人轮询，先停在 %d 个钱包，下次打开续查",
                         mid, MARKET_ABANDON_SEC, len(st["enriched_wallets"]))
            else:
                st["incomplete"] = False
                st["refresh"] = False
        except asyncio.CancelledError:
            raise
        except Exception:
            # 以前是 DEBUG：线上日志里什么都看不到，网页只有一句"内部错误"，没法查
            LOG.warning("[board] 市场分析出错 (market=%s)", mid, exc_info=True)
            self._market_failed(st, "分析过程发生内部错误")

    @staticmethod
    def _trim_market_match(ev: Dict[str, Any], keep_market: bool) -> Dict[str, Any]:
        """保留市场持有者聚合所需的最小字段；每条成交里 3KB+ 的 market 对象只留首次所需字段，
        避免 12,000 条成交把单次分析峰值内存撑到上百 MB。"""
        out: Dict[str, Any] = {
            "settlementId": ev.get("settlementId"),
            "transactionHash": ev.get("transactionHash"),
            "executedAt": ev.get("executedAt"),
            "taker": ev.get("taker"),
            "makers": ev.get("makers"),
        }
        if keep_market:
            m = ev.get("market")
            if isinstance(m, dict):
                trimmed_mkt: Dict[str, Any] = {}
                for k in (
                    "outcomes", "speedBump", "categorySlug", "seriesSlug",
                    "slug", "marketVariant", "createdAt", "startsAt", "endsAt",
                ):
                    if k in m:
                        trimmed_mkt[k] = m[k]
                if trimmed_mkt:
                    out["market"] = trimmed_mkt
        return out

    async def _fetch_market_matches(self, st: Dict[str, Any]) -> bool:
        mid = st["mid"]
        rows: List[Dict[str, Any]] = []
        after: Optional[str] = None
        truncated = False
        error = ""
        got_mkt = False
        for page in range(MARKET_MATCHES_PAGES + 1):
            if page == MARKET_MATCHES_PAGES:
                truncated = True
                break
            st["rate_limited"] = time.monotonic() < self.bucket_matches.pause_until
            params: Dict[str, Any] = {"marketId": mid, "first": MATCHES_PAGE_MAX}
            if after:
                params["after"] = after
            resp = await self._get_market("/v1/orders/matches", params, self.bucket_matches, self._wait_market_matches)
            st["rate_limited"] = False
            if resp is None or resp.status_code != 200:
                error = "成交接口没有应答" if resp is None else f"成交接口返回 HTTP {resp.status_code}"
                break
            try:
                body = await asyncio.to_thread(json.loads, resp.content)
            except ValueError:
                error = "成交接口返回的不是 JSON"
                break
            data = body.get("data") if isinstance(body, dict) else None
            if not isinstance(data, list):
                error = "成交接口返回格式不对"
                break
            for x in data:
                if not isinstance(x, dict):
                    continue
                trimmed = self._trim_market_match(x, keep_market=not got_mkt)
                if not got_mkt and "market" in trimmed:
                    got_mkt = True
                rows.append(trimmed)
            st["matches_pages"] = page + 1
            st["matches_count"] = len(rows)
            st["updated_at"] = time.time()
            after = body.get("cursor")
            if not after or len(data) < MATCHES_PAGE_MAX:
                break

        if error and not rows:
            self._market_failed(st, f"{error}，请稍后再试")
            return False

        outcome_tokens = [o["token"] for o in st["market"]["outcomes"]]
        mkt_live_from = st["market"].get("live_from")
        agg = (
            await asyncio.to_thread(aggregate_market_matches, rows, outcome_tokens, mkt_live_from)
            if len(rows) > 800
            else aggregate_market_matches(rows, outcome_tokens, mkt_live_from)
        )
        # 若市场详情里缺选项列表，用成交里见到的选项补上
        known = {o["token"] for o in st["market"]["outcomes"]}
        for tok in agg["tokens"]:
            if tok not in known:
                idx = len(st["market"]["outcomes"])
                st["market"]["outcomes"].append({
                    "index": idx, "token": tok, "name": agg["names"].get(tok) or f"选项 {idx + 1}",
                    "status": None, "price": agg["last_prices"].get(tok),
                })
                known.add(tok)
        for o in st["market"]["outcomes"]:
            if o["price"] is None and o["token"] in agg["last_prices"]:
                o["price"] = round(agg["last_prices"][o["token"]], 4)
        st["wallets"] = agg["wallets"]
        self._bump_rank(st)
        st["last_prices"] = agg["last_prices"]
        st["matches_count"] = agg["match_count"]
        if agg["live_from"] is not None:
            st["market"]["live_from"] = agg["live_from"]
            st["volume_phase"] = {
                "live_from": agg["live_from"],
                "kind": st["market"].get("live_kind") or "live",
                "pre_vol": agg["pre_vol"],
                "live_vol": agg["live_vol"],
                "pre_trades": agg["pre_trades"],
                "live_trades": agg["live_trades"],
            }
        else:
            st["volume_phase"] = None
        st["matches_truncated"] = truncated
        st["partial_error"] = error
        st["updated_at"] = time.time()

        # 提前把每边头部地址登记去查显示名，和后面的持仓/盈亏查询并行推进
        preview = self._rank_market_sides(st)
        want: List[str] = []
        for idx in range(min(st["target_top"], 40)):
            for side_list in preview:
                if idx < len(side_list):
                    want.append(side_list[idx][1])
        if want:
            self.want_names(want)
        return True

    def _wallet_side_shares(self, st: Dict[str, Any], wallet: str, tok: str) -> float:
        live = st["live_pos"].get(wallet)
        if live is not None:
            info = live.get(tok)
            return float(info["shares"]) if info is not None else 0.0
        w = st["wallets"].get(wallet)
        return float(w["est"].get(tok, 0.0)) if w is not None else 0.0

    @staticmethod
    def _bump_rank(st: Dict[str, Any]) -> None:
        """wallets / live_pos / 选项列表有变动时调用：排序缓存随之失效。"""
        st["rank_ver"] = int(st.get("rank_ver") or 0) + 1

    def _rank_market_sides(self, st: Dict[str, Any]) -> List[List[Tuple[str, str, float]]]:
        """按当前有效份额给每个选项的持有者降序排：返回 [[(wallet_lower, disp, shares), ...], ...]。

        结果按 rank_ver 缓存（再加对象身份 / 长度兜底，防漏 bump）；调用方只读不改。"""
        wallets = st["wallets"]
        live_pos = st["live_pos"]
        outcomes = st["market"]["outcomes"]
        key = (
            int(st.get("rank_ver") or 0), id(wallets), id(live_pos), id(outcomes),
            len(wallets), len(live_pos), len(outcomes),
        )
        cached = st.get("_rank_cache")
        if cached is not None and cached[0] == key:
            return cached[1]
        out: List[List[Tuple[str, str, float]]] = []
        for o in outcomes:
            tok = o["token"]
            items: List[Tuple[str, str, float]] = []
            for w, info in wallets.items():
                sh = self._wallet_side_shares(st, w, tok)
                if sh >= MARKET_DUST_SHARES:
                    items.append((w, info["disp"], sh))
            items.sort(key=lambda x: -x[2])
            out.append(items)
        st["_rank_cache"] = (key, out)
        return out

    def _is_pnl_404(self, wallet: str, now: float) -> bool:
        hit = self._pnl_404_cache.get(wallet)
        if hit is None:
            return False
        if now - hit < MARKET_PNL_TTL_SEC:
            self._pnl_404_cache.move_to_end(wallet)
            return True
        self._pnl_404_cache.pop(wallet, None)
        return False

    async def _fetch_wallet_pnl30(
        self, wallet: str, addr: str, force_refresh: bool,
    ) -> Optional[Tuple[Optional[float], bool]]:
        """拉官方 30d 日线 PnL 曲线并缓存（覆盖 2d..30d 全部周期；若接口不支持 30d 则降级 7d）。
        返回 (总盈亏, 有没有记录)；接口没给出结果返回 None，不能当成"没有记录"。"""
        now = time.time()
        if not force_refresh:
            if self._is_pnl_404(wallet, now):
                return None, False
            hit = self._pnl30_cache.get(wallet)
            if hit is not None and now - hit[0] < MARKET_PNL_TTL_SEC:
                self._pnl30_cache.move_to_end(wallet)
                return hit[1], hit[1] is not None
        win_days = 30
        resp = await self._get_market_other(f"/v1/account/{addr}/pnl", {"period": "30d"})
        if resp is not None and resp.status_code == 400:
            win_days = 7
            resp = await self._get_market_other(f"/v1/account/{addr}/pnl", {"period": "7d"})
        fetched_at = time.time()
        if resp is None or resp.status_code not in (200, 404):
            return None
        if resp.status_code == 404:
            self._cache_lru(self._pnl_404_cache, wallet, fetched_at, 5000)
            self._cache_lru(self._pnl30_cache, wallet, (fetched_at, None, [], win_days), 5000)
            self._pnl_ver += 1  # 盈亏缓存变了：市场分析的应答缓存跟着失效
            return None, False
        self._pnl_404_cache.pop(wallet, None)
        try:
            points = ((resp.json() or {}).get("data") or {}).get("points") or []
        except (ValueError, AttributeError):
            return None
        pts = parse_pnl_points(points)
        total_pnl = pts[-1][1] if pts else None
        self._cache_lru(self._pnl30_cache, wallet, (fetched_at, total_pnl, pts, win_days), 5000)
        self._pnl_ver += 1  # 盈亏缓存变了：市场分析的应答缓存跟着失效
        return total_pnl, total_pnl is not None

    async def _fetch_wallet_pnl_all(
        self, wallet: str, addr: str, force_refresh: bool,
    ) -> Optional[Tuple[Optional[float], bool]]:
        """按需拉官方全历史 PnL 曲线（用户自定义 > 30 天周期时才触发）。返回值同 _fetch_wallet_pnl30。"""
        now = time.time()
        if not force_refresh:
            if self._is_pnl_404(wallet, now):
                return None, False
            hit = self._pnl_all_cache.get(wallet)
            if hit is not None and now - hit[0] < MARKET_PNL_TTL_SEC:
                self._pnl_all_cache.move_to_end(wallet)
                return hit[1], hit[1] is not None
        resp = await self._get_market_other(f"/v1/account/{addr}/pnl", {"period": "all"})
        fetched_at = time.time()
        if resp is None or resp.status_code not in (200, 404):
            return None
        if resp.status_code == 404:
            self._cache_lru(self._pnl_404_cache, wallet, fetched_at, 5000)
            self._cache_lru(self._pnl_all_cache, wallet, (fetched_at, None, []), 5000)
            self._pnl_ver += 1  # 盈亏缓存变了：市场分析的应答缓存跟着失效
            return None, False
        self._pnl_404_cache.pop(wallet, None)
        try:
            points = ((resp.json() or {}).get("data") or {}).get("points") or []
        except (ValueError, AttributeError):
            return None
        pts = parse_pnl_points(points)
        total_pnl = pts[-1][1] if pts else None
        self._cache_lru(self._pnl_all_cache, wallet, (fetched_at, total_pnl, pts), 5000)
        self._pnl_ver += 1  # 盈亏缓存变了：市场分析的应答缓存跟着失效
        return total_pnl, total_pnl is not None

    async def _fetch_wallet_pnl1(
        self, wallet: str, addr: str, force_refresh: bool, *, need_curve: bool = False,
    ) -> Optional[Tuple[Optional[float], Optional[float], bool]]:
        """拉官方 1d 小时 PnL 曲线。返回 (总盈亏, 今天的盈亏, 有没有记录)；接口没给出结果返回 None。"""
        now = time.time()
        today = self.today()
        if not force_refresh:
            if self._is_pnl_404(wallet, now):
                return None, None, False
            hit = self._pnl1_cache.get(wallet)
            if hit is not None and now - hit[0] < MARKET_PNL_TTL_SEC and self.clock.day(hit[0]) == today:
                if not need_curve or hit[3] or hit[1] is None:
                    self._pnl1_cache.move_to_end(wallet)
                    return hit[1], hit[2], hit[1] is not None
            if not need_curve:
                off = self.off_day.get(today, {}).get(wallet)
                if off is not None and now - off[1] < MARKET_PNL_TTL_SEC:
                    cur = self.off_curve.get(wallet)
                    tot = cur[1][-1][1] if (cur is not None and cur[1]) else None
                    return tot, off[0], True
        resp = await self._get_market_other(f"/v1/account/{addr}/pnl", {"period": "1d"})
        fetched_at = time.time()
        if resp is None or resp.status_code not in (200, 404):
            return None
        if resp.status_code == 404:
            self._cache_lru(self._pnl_404_cache, wallet, fetched_at, 5000)
            self._cache_lru(self._pnl1_cache, wallet, (fetched_at, None, None, []), 5000)
            self._pnl_ver += 1  # 盈亏缓存变了：市场分析的应答缓存跟着失效
            return None, None, False
        self._pnl_404_cache.pop(wallet, None)
        try:
            points = ((resp.json() or {}).get("data") or {}).get("points") or []
        except (ValueError, AttributeError):
            return None
        if isinstance(points, list) and points:
            while self._frozen:
                await asyncio.sleep(0.05)
            self._absorb_series(wallet, points, fetched_at)
            self.stats["pnl_fetches"] += 1
        pts = parse_pnl_points(points)
        total_pnl, pnl_1d = pnl_from_1d_pts(pts, self.clock, fetched_at, self.off_mid.get(wallet))
        self._cache_lru(self._pnl1_cache, wallet, (fetched_at, total_pnl, pnl_1d, pts), 5000)
        self._pnl_ver += 1  # 盈亏缓存变了：市场分析的应答缓存跟着失效
        return total_pnl, pnl_1d, total_pnl is not None

    async def _fetch_wallet_market_pos(
        self, mid: int, wallet: str, addr: str, market_tokens: "set[str]", force_refresh: bool,
    ) -> Tuple[Optional[Dict[str, Dict[str, Any]]], bool]:
        """拉单个钱包在该市场的实时持仓；返回 (持仓, 查没查到)。没查到的不能当成没有持仓。"""
        key = (mid, wallet)
        now = time.time()
        if not force_refresh:
            hit = self._pos_cache.get(key)
            if hit is not None and now - hit[0] < MARKET_TTL_SEC:
                self._pos_cache.move_to_end(key)
                return hit[1], hit[2]
        resp = await self._get_market_other(
            f"/v1/positions/{addr}", {"marketId": mid, "first": 100, "includeLost": "true"})
        if resp is None or resp.status_code != 200:
            return None, False
        try:
            data = (resp.json() or {}).get("data")
        except (ValueError, AttributeError):
            return None, False
        if not isinstance(data, list):
            return None, False
        pos_map: Dict[str, Dict[str, Any]] = {}
        for item in data:
            if not isinstance(item, dict):
                continue
            item_m = item.get("market") if isinstance(item.get("market"), dict) else {}
            item_mid = item_m.get("id") if item_m.get("id") is not None else item.get("marketId")
            tok = _token_of(item.get("outcome") or item)
            if item_mid is not None and int(item_mid) != mid:
                continue
            if not tok or (market_tokens and tok not in market_tokens):
                continue
            pos_map[tok] = {
                "shares": num(item.get("amount")),
                "value_usd": _plain_float(item.get("valueUsd")),
                "avg_buy": _plain_float(item.get("averageBuyPriceUsd")),
                "mkt_pnl": _plain_float(item.get("pnlUsd")),
            }
        return pos_map, True

    @staticmethod
    def _cache_lru(cache: "OrderedDict[Any, Any]", key: Any, value: Any, cap: int) -> None:
        cache[key] = value
        cache.move_to_end(key)
        while len(cache) > cap:
            cache.popitem(last=False)

    def _wallet_has_cached_account(self, wallet: str) -> bool:
        p1 = self._pnl1_cache.get(wallet)
        p30 = self._pnl30_cache.get(wallet)
        pa = self._pnl_all_cache.get(wallet)
        if (p1 is not None and p1[1] is not None) or (p30 is not None and p30[1] is not None) or (pa is not None and pa[1] is not None):
            return True
        return wallet in self.off_day.get(self.today(), {})

    async def _enrich_one_holder(self, st: Dict[str, Any], wallet: str, disp: str, market_tokens: "set[str]") -> None:
        force = bool(st["refresh"])
        st["rate_limited"] = time.monotonic() < self.bucket_other.pause_until
        req_tiers = set(st["req_tiers"])
        need_curve = bool(st.get("need_1d_curve"))
        need_pos = not st["market"]["resolved"] and wallet not in st["pos_attempted"]
        missing_tiers = [t for t in ("1d", "30d", "all") if t in req_tiers and wallet not in st["enriched_tiers"][t]]

        def _tier_coro(tier: str) -> Any:
            if tier == "1d":
                return self._fetch_wallet_pnl1(wallet, disp, force, need_curve=need_curve)
            if tier == "30d":
                return self._fetch_wallet_pnl30(wallet, disp, force)
            return self._fetch_wallet_pnl_all(wallet, disp, force)

        has_account = False if force else self._wallet_has_cached_account(wallet)
        pos_res: Optional[Tuple[Optional[Dict[str, Dict[str, Any]]], bool]] = None
        phase1_tasks: List[Tuple[str, Any]] = []
        rest_tiers: List[str] = []

        if need_pos:
            # 阶段 1：先并行核对实时持仓 + 首个所需 PnL 档位；
            # 若确认为已平仓（0 份）或无 Predict 账户（404），直接剪枝跳过 30d / all，省掉 30%–45% 无效请求
            phase1_tasks.append(("pos", self._fetch_wallet_market_pos(st["mid"], wallet, disp, market_tokens, force)))
            if missing_tiers:
                phase1_tasks.append((missing_tiers[0], _tier_coro(missing_tiers[0])))
                rest_tiers = missing_tiers[1:]
        elif missing_tiers:
            if has_account or len(missing_tiers) == 1:
                for t in missing_tiers:
                    phase1_tasks.append((t, _tier_coro(t)))
            else:
                phase1_tasks.append((missing_tiers[0], _tier_coro(missing_tiers[0])))
                rest_tiers = missing_tiers[1:]

        failed: "set[str]" = set()      # 重试后还是没查到的："pos" 或盈亏档位。不算查完，见 _enrich_market_holders
        results1 = await asyncio.gather(*(coro for _, coro in phase1_tasks)) if phase1_tasks else []
        for (kind, _), res in zip(phase1_tasks, results1):
            if kind == "pos":
                pos_res = res
            elif res is None:
                failed.add(kind)
            else:
                st["enriched_tiers"][kind].add(wallet)
                if res[-1]:
                    has_account = True

        closed_zero = False
        if pos_res is not None:
            pos_map, pos_ok = pos_res
            if not has_account:
                has_account = self._wallet_has_cached_account(wallet)
            if not pos_ok or (not pos_map and not has_account and failed):
                # 没查到；或者查到是空的，但盈亏没查到、不知道有没有账户，空的能不能信也就不知道
                failed.add("pos")
            else:
                st["pos_attempted"].add(wallet)
            # 有实际持仓一定可信；空列表且确认有 Predict 账户说明已合并/平仓（确为 0）；
            # 没有 Predict 账户的地址（如代理签名 EOA）不把成交推算的份额抹零
            if pos_ok and pos_map is not None and (bool(pos_map) or has_account):
                self._cache_lru(self._pos_cache, (st["mid"], wallet), (time.time(), pos_map, True), 5000)
                st["live_pos"][wallet] = pos_map
                self._bump_rank(st)
                st["verified_wallets"].add(wallet)
                if not pos_map:
                    closed_zero = True

        # 阶段 2：仅对仍持有仓位且存在 Predict 账户的钱包补拉剩余 30d / all 曲线
        if rest_tiers:
            if closed_zero:
                pass
            elif not has_account and self._is_pnl_404(wallet, time.time()):
                for t in rest_tiers:
                    st["enriched_tiers"][t].add(wallet)
            else:
                phase2_tasks = [(t, _tier_coro(t)) for t in rest_tiers]
                results2 = await asyncio.gather(*(coro for _, coro in phase2_tasks))
                for (kind, _), res in zip(phase2_tasks, results2):
                    if res is None:
                        failed.add(kind)
                    else:
                        st["enriched_tiers"][kind].add(wallet)

        if failed and not closed_zero:
            st["failed"][wallet] = failed
        else:
            st["failed"].pop(wallet, None)
        if not closed_zero and all(wallet in st["enriched_tiers"][t] for t in st["req_tiers"]) and (
            st["market"]["resolved"] or wallet in st["pos_attempted"]
        ):
            st["enriched_wallets"].add(wallet)
        st["rate_limited"] = time.monotonic() < self.bucket_other.pause_until
        st["updated_at"] = time.time()
        st["enrich_ver"] = int(st.get("enrich_ver") or 0) + 1
        if not closed_zero:
            self.want_names([disp])

    def _wallet_anomaly_flags(self, wallet: str, today: Optional[str] = None) -> List[str]:
        """从内存账本（近 DAYS_IN_MEMORY 天，即今天和昨天）查该钱包是否命中看板的异常规则（零额外 API 请求）。
        today 由调用方一次算好传进来，省得每个持有者都重算。"""
        if today is None:
            today = self.today()
        early_n, early_vol = 0, 0.0
        vol_sum, wash_vol = 0.0, 0.0
        for d_off in range(DAYS_IN_MEMORY):
            day_map = self.days.get(DayClock.shift(today, -d_off))
            if not day_map:
                continue
            r = day_map.get(wallet)
            if r is None:
                continue
            vol_sum += float(r[VOL] or 0.0)
            if len(r) > EARLY and r[EARLY] is not None:
                early_n += int(r[EARLY][E_N] or 0)
                early_vol += float(r[EARLY][E_VOL] or 0.0)
            if len(r) > WASH and r[WASH] is not None:
                wash_vol += float(r[WASH][W_VOL] or 0.0)
        flags: List[str] = []
        if early_n >= EARLY_MIN_WINDOWS and early_vol >= EARLY_MIN_VOL:
            flags.append("early")
        if wash_vol >= WASH_MIN_VOL and vol_sum > 0.0 and (wash_vol / vol_sum) >= WASH_SHARE:
            flags.append("wash")
        return flags

    async def _enrich_market_holders(self, st: Dict[str, Any]) -> bool:
        """补查各边头部持有者的实时持仓 / 盈亏。正常补完返回 True；
        超过 MARKET_ABANDON_SEC 秒没人轮询而中途停下（只等在途的跑完，不再排新钱包）返回 False。"""
        market_tokens = {o["token"] for o in st["market"]["outcomes"]}
        if not market_tokens:
            return True
        seen_ver = int(st.get("req_ver") or 0)
        attempted: "set[str]" = set(st["enriched_wallets"])
        scanned_per_side: List[int] = [0] * len(st["market"]["outcomes"])
        in_flight: Dict["asyncio.Task[None]", str] = {}
        in_flight_wallets: "set[str]" = set()
        abandoned = again = False
        again_until = 0.0

        def _fill_slots() -> None:
            nonlocal seen_ver, attempted, scanned_per_side, abandoned, again
            # 网页关了 / 切走了：不再排新钱包，省下额度；在途的让它跑完
            last_poll = float(st.get("last_polled_at") or st.get("created_at") or 0.0)
            if time.time() - last_poll > MARKET_ABANDON_SEC:
                abandoned = True
                return
            abandoned = False
            cur_ver = int(st.get("req_ver") or 0)
            if cur_ver != seen_ver:
                seen_ver = cur_ver
                attempted = set(st["enriched_wallets"]) | in_flight_wallets
                scanned_per_side = [0] * len(st["market"]["outcomes"])
                again = False                   # 又多要了几个周期：从头算一轮
            elif again and time.monotonic() > again_until:
                attempted |= set(st["failed"])  # 还是不通：剩下的照实写"没查到"（新调大的人数照样接着查）
            if len(in_flight) >= MARKET_ENRICH_CONCURRENCY:
                return
            target = st["target_top"]
            max_scan = max(target * 2 + 20, 60)
            sides = self._rank_market_sides(st)
            # 只要当前各边 Top target 里仍有未校验/未补齐的钱包（含因实仓小于推算而浮入 Top 的钱包），
            # 按份额降序交替填满滑动窗口，确保展示的 Top target 全部完成校验
            queues: List[List[Tuple[str, str]]] = []
            for s_idx, ranked in enumerate(sides):
                if scanned_per_side[s_idx] >= max_scan:
                    queues.append([])
                    continue
                cand = [(w, disp) for w, disp, _ in ranked[:target] if w not in attempted]
                queues.append(cand)

            pos_idx = 0
            while len(in_flight) < MARKET_ENRICH_CONCURRENCY:
                progressed = False
                for s_idx, q_list in enumerate(queues):
                    if pos_idx < len(q_list):
                        w, disp = q_list[pos_idx]
                        progressed = True
                        if w not in attempted:
                            attempted.add(w)
                            scanned_per_side[s_idx] += 1
                            in_flight_wallets.add(w)
                            t = asyncio.create_task(self._enrich_one_holder(st, w, disp, market_tokens))
                            in_flight[t] = w
                            if len(in_flight) >= MARKET_ENRICH_CONCURRENCY:
                                break
                if not progressed:
                    break
                pos_idx += 1

        try:
            _fill_slots()
            while in_flight:
                done_tasks, _ = await asyncio.wait(in_flight.keys(), return_when=asyncio.FIRST_COMPLETED)
                for t in done_tasks:
                    w = in_flight.pop(t)
                    in_flight_wallets.discard(w)
                    if t.cancelled():
                        continue
                    # 单个钱包出意外异常只跳过这个钱包（仍算已尝试），不拖垮整个市场分析；
                    # 只有外层任务被取消（CancelledError）才往上抛
                    exc = t.exception()
                    if exc is not None:
                        LOG.warning("[board] 市场分析补查钱包 %s 出错（%s），跳过", w, type(exc).__name__, exc_info=exc)
                        st["failed"][w] = set(st["req_tiers"]) | (set() if st["market"]["resolved"] else {"pos"})
                        st["enrich_ver"] = int(st.get("enrich_ver") or 0) + 1
                    elif w not in st["failed"]:
                        again_until = time.monotonic() + MARKET_AGAIN_SEC
                _fill_slots()
                if not in_flight and not again and st["failed"]:
                    again = True                # 都查过一遍了，没查到的再来一轮（隔了一会儿，多半已经恢复）
                    again_until = time.monotonic() + MARKET_AGAIN_SEC
                    attempted -= set(st["failed"])
                    _fill_slots()
        finally:
            if in_flight:
                for t in list(in_flight):
                    t.cancel()
                await asyncio.gather(*in_flight.keys(), return_exceptions=True)
        return not abandoned

    def _wallet_pnl_values(
        self, wallet: str, metrics: List[str], today: Optional[str] = None,
    ) -> Tuple[Dict[str, Optional[float]], Optional[float], Optional[float], Optional[float]]:
        """从曲线缓存实时算出请求的所有自定义周期盈亏，以及兼容的 (pnl_all, pnl_1d, pnl_7d)。

        结果按钱包记忆：曲线缓存条目（按对象身份比）、当天离线盈亏、日期和周期列表都没变就直接复用，
        省得每次轮询都对同一批曲线重建横坐标、二分查找。today 可由调用方一次算好传入。"""
        if today is None:
            today = self.today()
        p1 = self._pnl1_cache.get(wallet)
        p30 = self._pnl30_cache.get(wallet)
        pa = self._pnl_all_cache.get(wallet)
        off_day = self.off_day.get(today)
        off = off_day.get(wallet) if off_day else None
        cur = self.off_curve.get(wallet) if off is not None else None
        m_key = tuple(metrics)
        memo = self._pnl_vals_memo.get(wallet)
        if (
            memo is not None and memo[0] is p1 and memo[1] is p30 and memo[2] is pa
            and memo[3] is off and memo[4] is cur and memo[5] == today and memo[6] == m_key
        ):
            res = memo[7]
            return dict(res[0]), res[1], res[2], res[3]

        t1, tot1, d1, pts1 = (
            (p1[0], p1[1], p1[2], p1[3]) if (p1 is not None and self.clock.day(p1[0]) == today)
            else (0.0, None, None, [])
        )
        if d1 is None:
            if off is not None:
                d1 = off[0]
                t1 = off[1]
                if cur is not None and cur[1]:
                    tot1 = cur[1][-1][1]
        t30, tot30, pts30, win30 = (p30[0], p30[1], p30[2], p30[3]) if p30 is not None else (0.0, None, [], 30)
        ta, tota, ptsa = (pa[0], pa[1], pa[2]) if pa is not None else (0.0, None, [])

        cands = [(t, v) for t, v in ((t1, tot1), (t30, tot30), (ta, tota)) if v is not None]
        tot = max(cands, key=lambda x: x[0])[1] if cands else None

        # 每条曲线的横坐标只建一次，多个周期共用
        xs30 = [x for x, _ in pts30] if pts30 else None
        xsa = [x for x, _ in ptsa] if ptsa else None
        xs1 = [x for x, _ in pts1] if pts1 else None

        def _calc_days(days: int) -> Optional[float]:
            if pts30 and days <= win30:
                _, val = pnl_from_days_pts(pts30, days, t30, window_days=win30, xs=xs30)
                return val
            if ptsa:
                _, val = pnl_from_days_pts(ptsa, days, ta, window_days=None, xs=xsa)
                return val
            return None

        d7 = _calc_days(7)
        pnls: Dict[str, Optional[float]] = {}
        for m in metrics:
            val: Optional[float] = None
            if m == "all":
                val = tot
            elif m == "1d":
                val = d1
            elif m.endswith("h"):
                if pts1:
                    _, val = pnl_from_hours_pts(pts1, int(m[:-1]), t1, xs=xs1)
            elif m.endswith("d"):
                val = _calc_days(int(m[:-1]))
            pnls[m] = None if val is None else round(val, 2)
        self._cache_lru(
            self._pnl_vals_memo, wallet,
            (p1, p30, pa, off, cur, today, m_key, (dict(pnls), tot, d1, d7)), 5000,
        )
        return pnls, tot, d1, d7

    def _build_market_response(
        self, st: Dict[str, Any], top: int, metrics: Optional[List[str]] = None,
    ) -> Dict[str, Any]:
        m_list = list(metrics) if metrics else list(MARKET_DEFAULT_METRICS)
        today = self.today()
        # 缓存键：排序版本（wallets / live_pos 变动）+ 补查版本（每补完一个钱包）+ 盈亏缓存版本 + 分类版本，
        # 再加 target_top / 周期 / 进度等会出现在应答里的字段；名字命中后现填，状态栏字段最多滞后 TTL 秒
        cache_key = (
            st["state"], st["phase"], st.get("error"), st.get("partial_error"), st.get("query"),
            int(st.get("rank_ver") or 0), int(st.get("enrich_ver") or 0), int(st.get("req_ver") or 0),
            int(st.get("cat_ver") or 0), id(st.get("category")), st.get("target_top"),
            st["matches_count"], st.get("matches_pages"), st.get("matches_truncated"), st["rate_limited"],
            st.get("fetched_at"), top, tuple(m_list), self._sub_stats_ver, self._pnl_ver, today,
        )
        now_m = time.monotonic()
        cached = st.get("_resp_cache")
        if (
            isinstance(cached, dict) and cached.get("key") == cache_key
            and now_m - float(cached.get("built") or 0.0) < MARKET_RESP_TTL_SEC
        ):
            # 名字是之后才查到的：按缓存现填；有变化就作废已编码的字节
            missing: List[str] = []
            changed = False
            for it in cached["items"]:
                name = self.name_of(it["addr"])
                if name != it.get("name"):
                    it["name"] = name
                    changed = True
                if not name:
                    missing.append(it["addr"])
            if changed:
                cached["enc"].clear()
            if missing:
                self.want_names(missing)
            return cached["resp"]

        ranked_sides = self._rank_market_sides(st)
        outcomes = st["market"]["outcomes"]
        wallets = st["wallets"]
        live_pos = st["live_pos"]
        enriched_set = st["enriched_wallets"]
        verified_set = st["verified_wallets"]
        # 还在跑的时候，没查到的后面还会再查一轮，先当成"查询中"；做完了才说"没查到"
        failed_map: Dict[str, "set[str]"] = {} if st["state"] == "running" else (st.get("failed") or {})
        failed_shown: "set[str]" = set()

        sides_out: List[Dict[str, Any]] = []
        shown_items: List[Dict[str, Any]] = []
        shown_wallets: "set[str]" = set()

        for s_idx, o in enumerate(outcomes):
            tok = o["token"]
            ranked = ranked_sides[s_idx] if s_idx < len(ranked_sides) else []
            shares_total = sum(sh for _, _, sh in ranked)
            holders_out: List[Dict[str, Any]] = []
            for rank, (w, disp, sh) in enumerate(ranked[:top], 1):
                shown_wallets.add(w)
                other_sh = 0.0
                for o_idx, other_o in enumerate(outcomes):
                    if o_idx != s_idx:
                        other_sh += self._wallet_side_shares(st, w, other_o["token"])
                pnls_map, p_all, p_1d, p_7d = self._wallet_pnl_values(w, m_list, today)
                lp = (live_pos.get(w) or {}).get(tok)
                w_meta = wallets.get(w) or {}
                failed = failed_map.get(w) or set()
                miss = missed_metrics(pnls_map, failed)
                if miss or "pos" in failed:
                    failed_shown.add(w)
                item = {
                    "rank": rank,
                    "addr": disp,
                    "name": self.name_of(disp),
                    "profile": self._profile_url(disp),
                    "shares": round(sh, 2),
                    "other_shares": round(other_sh, 2),
                    "dual": other_sh >= MARKET_DUST_SHARES,
                    "verified": w in verified_set,
                    "value_usd": round(lp["value_usd"], 2) if (lp and lp.get("value_usd") is not None) else None,
                    "avg_buy": round(lp["avg_buy"], 4) if (lp and lp.get("avg_buy") is not None) else None,
                    "mkt_pnl": round(lp["mkt_pnl"], 2) if (lp and lp.get("mkt_pnl") is not None) else None,
                    "vol": round(float(w_meta.get("vol") or 0.0), 2),
                    "trades": int(w_meta.get("trades") or 0),
                    "pnl_all": None if p_all is None else round(p_all, 2),
                    "pnl_1d": None if p_1d is None else round(p_1d, 2),
                    "pnl_7d": None if p_7d is None else round(p_7d, 2),
                    "pnls": pnls_map,
                    "pnl_ready": w in enriched_set or w in failed_map,
                    "miss": miss,                       # 接口没给出结果的周期：不是"没有盈亏记录"
                    "pos_failed": "pos" in failed,
                    "flags": self._wallet_anomaly_flags(w, today),
                }
                holders_out.append(item)
                shown_items.append(item)
            sides_out.append({
                "index": s_idx,
                "token": tok,
                "name": o["name"],
                "status": o["status"],
                "price": o["price"],
                "holders_total": len(ranked),
                "shares_total": round(shares_total, 2),
                "summary": summarize_side_holders(holders_out, shares_total, m_list),
                "holders": holders_out,
            })

        if shown_items:
            self._fill_names(shown_items)

        st["shares_total"] = round(sum(s["shares_total"] for s in sides_out), 2)
        st["holders_total"] = sum(s["holders_total"] for s in sides_out)

        cat_out = st["category"]
        if isinstance(cat_out, dict) and isinstance(cat_out.get("markets"), list):
            refreshed_subs: List[Dict[str, Any]] = []
            for sm in cat_out["markets"]:
                if not isinstance(sm, dict) or sm.get("id") is None:
                    continue
                fresh_m = self._sub_market_metrics(int(sm["id"]))
                merged = dict(sm)
                for mk in ("volume_total", "volume_24h", "liquidity", "shares_total", "holders_total", "local_vol"):
                    if fresh_m.get(mk) is not None:
                        merged[mk] = fresh_m[mk]
                refreshed_subs.append(merged)
            cat_out = {**cat_out, "markets": refreshed_subs}

        enriched_shown = sum(1 for w in shown_wallets if w in enriched_set)
        resp = {
            "state": st["state"],
            "phase": st["phase"],
            "error": st["error"],
            "partial_error": st["partial_error"],
            "query": st["query"],
            "tz": self.clock.tz_name,
            "top": top,
            "target_top": st["target_top"],
            "metrics": m_list,
            "category": cat_out,
            "market": {
                **{k: v for k, v in st["market"].items() if k != "outcomes"},
                "volume_phase": st.get("volume_phase"),
            },
            "progress": {
                "matches_pages": st["matches_pages"],
                "matches_count": st["matches_count"],
                "matches_truncated": st["matches_truncated"],
                "enriched": enriched_shown,
                "target": len(shown_wallets),
                "failed": len(failed_shown),
                "rate_limited": st["rate_limited"],
            },
            "fetched_at": st["fetched_at"] or st["updated_at"],
            "sides": sides_out,
            "status": self.status(),
        }
        old = st.get("_resp_cache")
        if isinstance(old, dict):
            self._resp_enc.pop(id(old.get("resp")), None)
        entry = {"key": cache_key, "resp": resp, "items": shown_items, "built": now_m, "enc": {}}
        st["_resp_cache"] = entry
        # 登记到编码字节缓存（按应答对象 id 找回；取用时再核对是不是同一个对象）
        self._resp_enc[id(resp)] = entry
        self._resp_enc.move_to_end(id(resp))
        while len(self._resp_enc) > 32:
            self._resp_enc.popitem(last=False)
        return resp

    def cached_resp_bytes(self, resp: Any, gz: bool) -> Optional[bytes]:
        """市场分析应答编码好的字节（raw / gzip）缓存：只有同一个缓存应答对象、且名字没再变过才复用。"""
        ent = self._resp_enc.get(id(resp))
        if ent is None or ent.get("resp") is not resp:
            return None
        return ent["enc"].get(gz)

    def store_resp_bytes(self, resp: Any, gz: bool, body: bytes) -> None:
        ent = self._resp_enc.get(id(resp))
        if ent is None or ent.get("resp") is not resp:
            return
        ent["enc"][gz] = body

    def hot_markets(self, limit: int = 10) -> Dict[str, Any]:
        """从内存账本挑出成交最活跃的未结算市场，供「市场分析」快捷一键点开（零额外 API 请求）。
        只过一遍市场表（成交额读 Market.vol），再按最大条数（20）缓存 LOCAL_METRICS_TTL_SEC 秒。"""
        limit = max(1, min(20, int(limit)))
        now = time.time()
        hit = self._hot_cache.get(0)
        if hit is not None and now - hit[0] < LOCAL_METRICS_TTL_SEC:
            return {"markets": hit[1]["markets"][:limit]}
        by_key: Dict[str, Tuple[float, int, Market]] = {}
        for m in self.markets.values():
            if m.payouts is not None or m.booked or not m.wallets:
                continue
            if m.window_end is not None and m.window_end < now - 120.0:
                continue
            if not (m.title or m.slug):
                continue
            vol = m.vol      # 入账时增量记的；以前这里每个市场都把持仓扫一遍，全表几十万条要卡事件循环上百毫秒
            if vol <= 0.0:
                continue
            key = m.slug or f"#{m.id}"
            traders = len(m.wallets)
            prev = by_key.get(key)
            if prev is None or (vol, traders) > (prev[0], prev[1]):
                by_key[key] = (vol, traders, m)
        ranked = sorted(by_key.values(), key=lambda x: (-x[0], -x[1]))[:20]
        full = {
            "markets": [
                {
                    "id": m.id,
                    "title": m.title or m.slug or f"#{m.id}",
                    "slug": m.slug,
                    "q": m.slug or str(m.id),
                    "group": m.group,
                    "gname": GROUP_NAMES.get(m.group, "其它"),
                    "sub": m.sub or GROUP_NAMES.get(m.group, "其它"),
                    "vol": round(vol, 2),
                    "traders": traders,
                    "url": self._market_url(m.slug) if m.slug else "",
                }
                for vol, traders, m in ranked
            ],
        }
        self._hot_cache[0] = (now, full)
        return {"markets": full["markets"][:limit]}

    async def telegram_text(self, limit: int = 10, url: str = "", lang: str = "zh") -> str:
        """Telegram 里 /board 回的那条：今日盈利榜前几名，带胜率和主要市场类型。"""
        en = lang == "en"
        data = await self.board(None, "all", "pnl", limit)
        if any(not r["name"] for r in data["rows"]):
            await self._await_names([r["addr"] for r in data["rows"]], 2.0)
            self._fill_names(data["rows"])
        tz = "Beijing time" if en and data["tz"] == "Asia/Shanghai" else ("北京时间" if data["tz"] == "Asia/Shanghai" else data["tz"])
        title = "Predict top earners today" if en else "Predict 今日盈利榜"
        lines = [f"🏆 <b>{title}</b>（{data['day'][5:]}，{_html(tz)}）" if not en
                 else f"🏆 <b>{title}</b> ({data['day'][5:]}, {_html(tz)})"]
        st = data["status"]
        if st["backfilling"]:
            pct = f"{st['backfill_done'] * 100:.0f}%"
            lines.append(f"<i>Still loading today's trades ({pct}); numbers will change</i>" if en
                         else f"<i>还在补今天的成交（{pct}），数字还会变</i>")
        if not data["rows"]:
            lines.append("No profitable wallets yet today." if en else "今天还没有赚钱的钱包。")
        lines.append("")
        approx = False
        for row in data["rows"]:
            who = _html(row["name"] or f"{row['addr'][:6]}…{row['addr'][-4:]}")
            profile = row.get("profile") or ""
            who_html = f"<a href=\"{_html(profile)}\">{who}</a>" if profile.startswith("https://") else who
            mark = "" if row["src"] == "official" else "≈"
            approx = approx or bool(mark)
            if row["winrate"] is not None:
                done = row["win"] + row["loss"]
                wr = f"{row['winrate'] * 100:.0f}% ({row['win']}/{done})" if en else f"{row['winrate'] * 100:.0f}%（{row['win']}/{done}）"
            else:
                wr = "-"
            kind = row["types"][0]["s"] if row["types"] else "-"
            if en:
                kind = label_en(kind)
            lines.append(
                f"{row['rank']}. {who_html}  <b>{mark}+${row['pnl']:,.0f}</b>\n"
                f"     {'win rate' if en else '胜率'} {wr} · {_html(kind)}"
            )
        if approx:
            lines.append("\n<i>≈ = estimated from trades; replaced by Predict's official figure once fetched</i>" if en
                         else "\n<i>≈ 是按成交估算的，取到官方数后会替换</i>")
        if url:
            link_text = "Full board (losers, win rate, by market type)" if en else "完整榜单（亏损榜、胜率榜、按市场类型筛）"
            lines.append(f"\n🔗 <a href=\"{_html(url)}\">{link_text}</a>")
        return "\n".join(lines)


class DayData(NamedTuple):
    stats: Optional[Dict[str, List[Any]]]
    off: Dict[str, Tuple[float, float, bool]]
    names: Dict[str, str]
    coverage_from: float
    archived: bool
    phase_since: float = 0.0


def _dumps(obj: Any) -> str:
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"))


def _chunks(rows: Iterable[Any], size: int = CHUNK) -> Iterable[List[Any]]:
    it = iter(rows)
    while True:
        part = list(itertools.islice(it, size))
        if not part:
            return
        yield part


def settle_gc(full: bool = False) -> None:
    """把现在还活着的对象挪出垃圾回收的扫描范围（gc.freeze）。

    看板的账是几十万个长期存活的小对象。Python 的完整垃圾回收每次都要把它们从头扫一遍，
    实测一次卡住事件循环一两百毫秒，正好卡住的告警就跟着慢。冻结之后完整回收只扫冻结以后
    新建的对象。账本里没有循环引用，冻结的对象删掉时照样靠引用计数释放；冻结那一刻恰好是
    垃圾、又带循环引用的少量对象，留到下一次 full=True（每天一次）再回收。"""
    if full:
        gc.unfreeze()
        gc.collect()
    else:
        gc.collect(1)
    gc.freeze()


def _html(text: str) -> str:
    return str(text).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


async def _sleep_or_stop(stop: asyncio.Event, seconds: float) -> None:
    if seconds <= 0:
        await asyncio.sleep(0)
        return
    with contextlib.suppress(asyncio.TimeoutError):
        await asyncio.wait_for(stop.wait(), timeout=seconds)


# ---------------------------------------------------------------- 管理员登录
#
# 网页只对管理员开放，两种登录办法：
#   - 密码：Railway 变量里设 BOARD_PASSWORD，直接打开看板网址、输一次密码；
#   - Telegram：ALLOWED_USER_IDS 里的人私聊 bot 发 /board，点 15 分钟内有效的登录链接（/login?t=…）。
# 登录后服务器发一个会话 cookie，一年有效；签发满一天后再打开，就换一张新的、从这次打开重新算一年，
# 所以一年里打开过一次就一直不用再登录。
# 链接和 cookie 都是"用户 id + 到期时间"加 HMAC 签名，服务器不存会话：
#   - Telegram 登录的会话，每个请求都重新问一遍"这个 id 现在还是不是管理员"，从 ALLOWED_USER_IDS
#     里删掉的人，重新部署后就进不来；
#   - 密码登录的会话，签名密钥里混着密码：改掉或删掉 BOARD_PASSWORD，用旧密码登录的浏览器全部失效；
#   - 改 BOARD_KEY，两种会话全部失效。

SESSION_COOKIE = "pb_session"
LOGIN_TTL_SEC = 15 * 60
SESSION_TTL_SEC = 365 * 86400      # 浏览器对 cookie 有效期有上限（Chrome 是 400 天），一年在上限以内
SESSION_RENEW_SEC = 86400          # 会话签发满这么久，再打开时换一张新的
PASSWORD_MIN_LEN = 8
PASSWORD_UID = 0                   # 密码登录的会话没有 Telegram id，记 0（Telegram 的用户 id 都是正数）
# 密码输错限流：全站 10 分钟里最多错 10 次，满了就等最早那次过 10 分钟，这期间输对了也不收，
# 不然限流挡不住猜密码。按全站算、不按 IP：请求头里的 IP 客户端自己也能填。
# 这样一天最多猜 1440 次；被人故意输错占满时，已经登录的浏览器和 Telegram 登录链接照常能用。
LOGIN_FAIL_LIMIT = 10
LOGIN_FAIL_WINDOW_SEC = 600.0
LOGIN_BODY_MAX = 4096


def board_secret(seed: str) -> bytes:
    """签名用的密钥：从 BOARD_KEY（没设就是 bot token）派生，不直接拿 token 去签。"""
    return hmac.new(seed.encode(), b"predict-board-login-v1", hashlib.sha256).digest()


def password_secret(secret: bytes, password: str) -> bytes:
    """密码登录的会话用的签名密钥：上面的密钥再混进密码的哈希，换了密码，旧会话就验不过了。"""
    return hmac.new(secret, b"password|" + hashlib.sha256(password.encode()).digest(), hashlib.sha256).digest()


def _b64(raw: bytes) -> str:
    return base64.urlsafe_b64encode(raw).rstrip(b"=").decode()


def sign_token(secret: bytes, kind: str, uid: int, ttl: float, now: Optional[float] = None) -> str:
    """'用户id.到期时间.签名'。kind 区分登录链接和会话，一种不能当另一种用。"""
    exp = int((time.time() if now is None else now) + ttl)
    body = f"{int(uid)}.{exp}"
    mac = hmac.new(secret, f"{kind}|{body}".encode(), hashlib.sha256).digest()[:18]
    return f"{body}.{_b64(mac)}"


def check_token(secret: bytes, kind: str, token: str, now: Optional[float] = None) -> Optional[int]:
    """签名对、没过期 → Telegram 用户 id；否则 None。"""
    parts = (token or "").split(".")
    if len(parts) != 3 or not re.fullmatch(r"\d{1,20}", parts[0]) or not re.fullmatch(r"\d{1,12}", parts[1]):
        return None
    body = f"{parts[0]}.{parts[1]}"
    want = _b64(hmac.new(secret, f"{kind}|{body}".encode(), hashlib.sha256).digest()[:18])
    if not hmac.compare_digest(parts[2].encode(), want.encode()):
        return None
    if int(parts[1]) < (time.time() if now is None else now):
        return None
    return int(parts[0])


def token_exp(token: str) -> int:
    """令牌里写的到期时间（只在验过签名之后用）。"""
    try:
        return int(token.split(".")[1])
    except (IndexError, ValueError):
        return 0


class LoginLimiter:
    """密码输错限流，全站一个桶：窗口里错满 limit 次就先别试了。"""

    def __init__(self, limit: int = LOGIN_FAIL_LIMIT, window: float = LOGIN_FAIL_WINDOW_SEC) -> None:
        self.limit = limit
        self.window = window
        self.fails: Deque[float] = deque(maxlen=limit)

    def wait(self, now: Optional[float] = None) -> float:
        """还要等几秒才能再试；0 = 现在就能试。"""
        now = time.monotonic() if now is None else now
        while self.fails and self.fails[0] <= now - self.window:
            self.fails.popleft()
        if len(self.fails) < self.limit:
            return 0.0
        return max(1.0, self.fails[0] + self.window - now)

    def fail(self, now: Optional[float] = None) -> int:
        """记一次输错，返回窗口里一共错了几次。"""
        self.fails.append(time.monotonic() if now is None else now)
        return len(self.fails)


def _cookie(headers: Dict[str, str], name: str) -> str:
    for part in headers.get("cookie", "").split(";"):
        k, _, v = part.strip().partition("=")
        if k == name:
            return v.strip()
    return ""


# 锁着的页面（没登录时看到的）。没有脚本；密码框按 POST 提交到 /login。
_LOCKED_CSP = "default-src 'none'; style-src 'unsafe-inline'; img-src 'self' data:; form-action 'self'; base-uri 'none'; frame-ancestors 'none'"
_LOCKED_LOGO = (
    "<div class=brand><svg width=34 height=34 viewBox='0 0 36 36' aria-hidden=true>"
    "<defs><linearGradient id=pfg x1=0 y1=0 x2=1 y2=1>"
    "<stop offset='0%' stop-color='#6355e8'/><stop offset='100%' stop-color='#3482f6'/>"
    "</linearGradient></defs>"
    "<rect width=36 height=36 rx=10 fill='url(#pfg)'/>"
    "<path d='M11.5 26.5V10.5h7.2c3.5 0 5.8 2 5.8 5.2s-2.3 5.2-5.8 5.2h-3.4v5.6h-3.8z"
    "m3.8-8.8h3.1c1.4 0 2.3-.7 2.3-2s-.9-2-2.3-2h-3.1v4z' fill='#fff'/>"
    "<circle cx=26.2 cy=10.2 r=2.6 fill='#5eead4'/></svg>"
    "<span>Predict 看板</span></div>"
)
_LOCKED_HEAD = (
    "<!doctype html><html lang=zh-CN><head><meta charset=utf-8>"
    "<meta name=viewport content='width=device-width, initial-scale=1'>"
    "<meta name=color-scheme content='light dark'><meta name=referrer content=no-referrer>"
    "<title>Predict 看板 · 管理员登录</title>"
    "<link rel=icon href=\"data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 36 36'%3E"
    "%3Cdefs%3E%3ClinearGradient id='g' x1='0' y1='0' x2='1' y2='1'%3E%3Cstop offset='0%25' stop-color='%236355e8'/%3E"
    "%3Cstop offset='100%25' stop-color='%233482f6'/%3E%3C/linearGradient%3E%3C/defs%3E"
    "%3Crect width='36' height='36' rx='10' fill='url(%23g)'/%3E"
    "%3Cpath d='M11.5 26.5V10.5h7.2c3.5 0 5.8 2 5.8 5.2s-2.3 5.2-5.8 5.2h-3.4v5.6h-3.8z"
    "m3.8-8.8h3.1c1.4 0 2.3-.7 2.3-2s-.9-2-2.3-2h-3.1v4z' fill='%23fff'/%3E"
    "%3Ccircle cx='26.2' cy='10.2' r='2.6' fill='%235eead4'/%3E%3C/svg%3E\"><style>"
    ":root{--page:#fafafa;--surface:#fff;--ink:#1a1d24;--ink-2:#767d8c;--border:rgba(17,24,39,.12);"
    "--accent:#3482f6;--down:#e53935}"
    "@media (prefers-color-scheme:dark){:root{--page:#0e1015;--surface:#161921;--ink:#f1f3f7;--ink-2:#8e96a6;"
    "--border:rgba(255,255,255,.14);--accent:#4c96ff;--down:#f87171}}"
    "*{box-sizing:border-box}"
    "body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;padding:24px 16px;"
    "background:var(--page);color:var(--ink);"
    "font:15px/1.6 system-ui,-apple-system,'Segoe UI','PingFang SC','Hiragino Sans GB','Microsoft YaHei',sans-serif}"
    "main{width:100%;max-width:360px;background:var(--surface);border:1px solid var(--border);"
    "border-radius:14px;padding:24px 20px}"
    ".brand{display:flex;align-items:center;gap:10px;margin-bottom:16px;font-size:16px;font-weight:700;letter-spacing:.01em}"
    "h1{font-size:19px;line-height:1.35;margin:0 0 6px}"
    "p{margin:0 0 14px;color:var(--ink-2);font-size:14px}"
    "label{display:block;font-size:13px;color:var(--ink-2);margin-bottom:6px}"
    "input{width:100%;font:inherit;font-size:16px;padding:10px 12px;border:1px solid var(--border);"
    "border-radius:10px;background:var(--page);color:var(--ink)}"
    "input:focus{outline:2px solid var(--accent);outline-offset:1px}"
    "button{width:100%;margin-top:12px;font:inherit;font-weight:600;padding:10px 12px;border:0;"
    "border-radius:10px;background:var(--accent);color:#fff;cursor:pointer}"
    "p.err{color:var(--down);margin:10px 0 0}"
    "p.alt{margin:16px 0 0;font-size:13px}"
    "</style></head><body><main>"
)
_LOCKED_FORM = (
    "<form method=post action=/login>"
    "<input type=text name=username autocomplete=username value='管理员' hidden>"
    "<label for=pw>密码</label>"
    "<input id=pw name=password type=password autocomplete=current-password required autofocus>"
    "<button type=submit>登录</button>{error}</form>"
)


def _locked_page(title: str, body: str, *, form: bool = False, error: str = "", alt: str = "") -> bytes:
    parts = [_LOCKED_HEAD, _LOCKED_LOGO, f"<h1>{_html(title)}</h1>"]
    if body:
        parts.append(f"<p>{_html(body)}</p>")
    if form:
        parts.append(_LOCKED_FORM.format(error=f"<p class=err>{_html(error)}</p>" if error else ""))
    elif error:
        parts.append(f"<p class=err>{_html(error)}</p>")
    if alt:
        parts.append(f"<p class=alt>{_html(alt)}</p>")
    parts.append("</main></body></html>")
    return "".join(parts).encode()


# ---------------------------------------------------------------- 存盘位置

def _mount_point(path: str) -> Optional[str]:
    """path 落在哪个挂载点上（读 /proc/self/mountinfo，取最长的前缀）；读不到返回 None。"""
    try:
        with open("/proc/self/mountinfo", encoding="utf-8", errors="replace") as f:
            points = [fields[4].replace("\\040", " ") for fields in (line.split() for line in f) if len(fields) > 4]
    except OSError:
        return None
    real = os.path.realpath(path)
    best: Optional[str] = None
    for p in points:
        if (real == p or real.startswith(p.rstrip("/") + "/")) and (best is None or len(p) > len(best)):
            best = p
    return best


def volume_hint(path: str) -> str:
    """提示用户把 Volume 挂到哪儿：默认的 /data/… 就说 /data，自己改过路径的说那个目录。"""
    real = os.path.abspath(path or ".")
    return "/data" if real == "/data" or real.startswith("/data/") else real


def storage_is_ephemeral(path: str) -> bool:
    """在 Railway 上跑、而且 path 落在容器自己的文件系统里（没挂 Volume）：每次重新部署都会清空。
    判断不了的（不在 Railway 上、读不到挂载表）一律当没问题，不乱报。"""
    if not path or not any(k.startswith("RAILWAY_") for k in os.environ):
        return False
    vol = (os.getenv("RAILWAY_VOLUME_MOUNT_PATH") or "").strip()
    real = os.path.realpath(path)
    if vol and (real == os.path.realpath(vol) or real.startswith(os.path.realpath(vol).rstrip("/") + "/")):
        return False
    return _mount_point(path) == "/"


# ---------------------------------------------------------------- 网页

class BoardServer:
    """看板网页 + JSON 接口，只对管理员开放（见上面"管理员登录"）。只认 GET / HEAD 和固定的几个路径，
    外加密码登录的 POST /login。

    极简 HTTP/1.1：每个请求一个连接（Connection: close），读请求头最多 10 秒、16KB。
    Railway 前面有自己的代理做 TLS 和长连接，这里不需要更多。"""

    MAX_CONNECTIONS = 64
    HEALTH_EXTRA_CONNS = 8
    MAX_HEADER_BYTES = 16384
    HEADER_TIMEOUT_SEC = 10.0

    def __init__(
        self, board: Board, *, port: int, secret: bytes, is_admin: Callable[[int], bool],
        host: Optional[str] = None, password: str = "", telegram_login: bool = True,
        ready: Optional[Callable[[], bool]] = None,
    ) -> None:
        self.board = board
        # /readyz：大单告警还通不通（bot 那边的 HealthWatch 判断），给外部监控看；不带任何细节
        self.ready = ready
        self.port = port
        self.host = host
        self.secret = secret
        self.is_admin = is_admin
        # 锁着的页面上要不要提"Telegram 里发 /board"（没设管理员名单时那条路走不通）
        self.telegram_login = telegram_login
        password = (password or "").strip()
        self.password_too_short = 0 < len(password) < PASSWORD_MIN_LEN
        if self.password_too_short:
            LOG.warning("[board] BOARD_PASSWORD 不到 %d 位，太容易猜，这次不开密码登录", PASSWORD_MIN_LEN)
            password = ""
        self.password_on = bool(password)
        self._pw_hash = hashlib.sha256(password.encode()).digest() if password else b""
        self.pw_secret: Optional[bytes] = password_secret(secret, password) if password else None
        self.limiter = LoginLimiter()
        self._sem = asyncio.Semaphore(self.MAX_CONNECTIONS)
        self._health_sem = asyncio.Semaphore(self.HEALTH_EXTRA_CONNS)
        page_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "leaderboard.html")
        try:
            with open(page_path, "rb") as f:
                self.page = f.read()
        except OSError as exc:
            LOG.error("[board] 读不到看板页面 %s：%s", page_path, exc)
            self.page = b"<!doctype html><meta charset=utf-8><p>leaderboard.html missing</p>"
        # 页面里唯一的一段脚本按哈希放行（CSP），别处注入的脚本跑不起来
        scripts = re.findall(rb"<script>(.*?)</script>", self.page, re.S)
        hashes = " ".join(
            "'sha256-" + base64.b64encode(hashlib.sha256(s).digest()).decode() + "'" for s in scripts
        )
        self.csp = (
            f"default-src 'none'; script-src {hashes or chr(39) + 'none' + chr(39)}; "
            "style-src 'unsafe-inline'; img-src 'self' data:; connect-src 'self'; "
            "base-uri 'none'; form-action 'none'; frame-ancestors 'none'"
        )
        self.page_gz = gzip.compress(self.page, 9)
        self.page_etag = '"' + hashlib.sha256(self.page).hexdigest()[:16] + '"'

    async def run(self, stop: asyncio.Event) -> None:
        server = await asyncio.start_server(self._handle, host=self.host, port=self.port, limit=self.MAX_HEADER_BYTES)
        LOG.info("[board] 看板网页在端口 %d 上提供", self.port)
        try:
            await stop.wait()
        finally:
            server.close()
            with contextlib.suppress(Exception):
                await asyncio.wait_for(server.wait_closed(), 3.0)

    async def _read_head(
        self, reader: asyncio.StreamReader, timeout: float = HEADER_TIMEOUT_SEC,
    ) -> Tuple[Optional[str], Optional[str], Dict[str, str], int]:
        """在统一总超时（防慢速滴灌）和总 16KB 字节上限内读完请求行与全部请求头。
        返回 (method, target, headers, err_status)；连接空关返回 (None, None, {}, 0)。"""
        deadline = time.monotonic() + timeout
        total = 0

        async def _readline() -> bytes:
            rem = deadline - time.monotonic()
            if rem <= 0.0:
                raise asyncio.TimeoutError()
            return await asyncio.wait_for(reader.readline(), rem)

        try:
            line = await _readline()
        except (asyncio.LimitOverrunError, ValueError):
            return None, None, {}, 431
        if not line:
            return None, None, {}, 0
        total += len(line)
        if total > self.MAX_HEADER_BYTES:
            return None, None, {}, 431
        parts = line.decode("latin-1").strip().split(" ")
        if len(parts) != 3:
            return None, None, {}, 400
        method, target, _ = parts
        headers: Dict[str, str] = {}
        for _ in range(100):
            try:
                raw = await _readline()
            except (asyncio.LimitOverrunError, ValueError):
                return None, None, {}, 431
            if raw in (b"\r\n", b"\n", b""):
                break
            total += len(raw)
            if total > self.MAX_HEADER_BYTES:
                return None, None, {}, 431
            name, _, value = raw.decode("latin-1").partition(":")
            headers[name.strip().lower()] = value.strip()
        else:
            return None, None, {}, 431
        return method, target, headers, 0

    async def _serve_healthz_only(self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
        """主连接名额占满时的 /healthz、/readyz 快速通道：避免慢连接把健康检查堵死导致平台误重启。"""
        method, target, _headers, err = await self._read_head(reader, timeout=3.0)
        if err:
            if err == 431:
                await self._send(writer, 431, "text/plain; charset=utf-8", b"headers too large")
            elif err == 400:
                await self._send(writer, 400, "text/plain; charset=utf-8", b"bad request")
            return
        if method is None or target is None:
            return
        path = urlsplit(target).path
        if path in ("/healthz", "/readyz") and method in ("GET", "HEAD"):
            await self._send_probe(writer, path, method == "HEAD")
        else:
            await self._send(writer, 503, "text/plain; charset=utf-8", b"server busy")

    async def _send_probe(self, writer: asyncio.StreamWriter, path: str, head_only: bool) -> None:
        """/healthz：进程活着就是 200。/readyz：大单告警停了是 503，给外部监控盯。"""
        ok = path == "/healthz" or self.ready is None or self.ready()
        await self._send(
            writer, 200 if ok else 503, "text/plain; charset=utf-8", b"ok" if ok else b"alerts are down",
            head_only=head_only,
        )

    async def _handle(self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
        if self._sem.locked():
            if self._health_sem.locked():
                writer.close()
                return
            async with self._health_sem:
                try:
                    await asyncio.wait_for(self._serve_healthz_only(reader, writer), 4.0)
                except (asyncio.TimeoutError, ConnectionError, asyncio.IncompleteReadError, ValueError,
                        asyncio.LimitOverrunError):
                    pass
                except Exception:
                    LOG.debug("[board] 健康检查快速通道出错", exc_info=True)
                finally:
                    writer.close()
                    with contextlib.suppress(Exception):
                        await asyncio.wait_for(writer.wait_closed(), 2.0)
            return
        async with self._sem:
            try:
                await asyncio.wait_for(self._serve(reader, writer), 20.0)
            except (asyncio.TimeoutError, ConnectionError, asyncio.IncompleteReadError, ValueError,
                    asyncio.LimitOverrunError):
                pass
            except Exception:
                LOG.debug("[board] 处理网页请求出错", exc_info=True)
            finally:
                writer.close()
                with contextlib.suppress(Exception):
                    await asyncio.wait_for(writer.wait_closed(), 3.0)

    async def _serve(self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
        method, target, headers, err = await self._read_head(reader, timeout=self.HEADER_TIMEOUT_SEC)
        if err == 431:
            return await self._send(writer, 431, "text/plain; charset=utf-8", b"headers too large")
        if err == 400:
            return await self._send(writer, 400, "text/plain; charset=utf-8", b"bad request")
        if method is None or target is None:
            return
        head_only = method == "HEAD"
        split = urlsplit(target)
        path = split.path
        if method not in ("GET", "HEAD") and not (method == "POST" and path == "/login"):
            return await self._send(writer, 405, "text/plain; charset=utf-8", b"method not allowed",
                                    extra={"Allow": "GET, HEAD, POST" if path == "/login" else "GET, HEAD"})
        qmax = 12000 if path == "/api/names" else 2048     # 问名字一次带两百多个地址
        params = {k: v[0] for k, v in parse_qs(split.query[:qmax], keep_blank_values=True).items()}
        gz_ok = "gzip" in headers.get("accept-encoding", "")
        if path in ("/healthz", "/readyz"):
            return await self._send_probe(writer, path, head_only)
        secure = "; Secure" if headers.get("x-forwarded-proto", "").split(",")[0].strip() == "https" else ""
        if method == "POST":
            return await self._password_login(reader, writer, headers, secure)
        if path == "/login" and "t" in params:
            uid = check_token(self.secret, "login", params["t"])
            if uid is None or not self._admin(uid):
                LOG.info("[board] 有人用无效或过期的登录链接打开看板")
                return await self._locked(writer, head_only, 401, title="登录链接无效或已过期",
                                          error="登录链接 15 分钟内有效，只给管理员用。")
            LOG.info("[board] 管理员 %s 用 Telegram 登录链接登录了网页看板", uid)
            return await self._login_ok(writer, head_only, "session", uid, secure)
        if path == "/logout":
            return await self._send(writer, 303, "text/plain; charset=utf-8", b"", head_only=head_only, extra={
                "Location": "/",
                "Set-Cookie": f"{SESSION_COOKIE}=; Path=/; Max-Age=0; HttpOnly; SameSite=Lax{secure}",
            })
        session = self._session(headers)
        if session is None:
            if path.startswith("/api/"):
                return await self._json(writer, {"error": "login required"}, gz_ok, head_only, status=401)
            return await self._locked(writer, head_only, 401)
        # 签发满一天的会话顺手换一张新的：一年里打开过一次就一直不用再登录
        renew = self._renewal(session, secure)
        if path in ("/", "/index.html", "/login"):
            if path == "/login":   # 已经登录了还点 /login（比如浏览器的后退）：回首页
                return await self._send(writer, 303, "text/plain; charset=utf-8", b"", head_only=head_only,
                                        extra={"Location": "/", **renew})
            inm = headers.get("if-none-match", "")
            if inm and any(tok.strip().lstrip("W/") == self.page_etag for tok in inm.split(",")):
                return await self._send(writer, 304, "text/html; charset=utf-8", b"", head_only=True,
                                        extra={"ETag": self.page_etag, "Content-Security-Policy": self.csp, **renew},
                                        cache="private, no-cache")
            body, enc = (self.page_gz, "gzip") if gz_ok else (self.page, None)
            return await self._send(writer, 200, "text/html; charset=utf-8", body, head_only=head_only,
                                    encoding=enc,
                                    extra={"ETag": self.page_etag, "Content-Security-Policy": self.csp, **renew},
                                    cache="private, no-cache")
        if path.startswith("/api/"):
            try:
                if path == "/api/board":
                    data = await self.board.board(
                        params.get("day") or None, params.get("group", "all"), params.get("sort", "pnl"),
                        _int_param(params.get("limit"), 100),
                    )
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/trader":
                    day = params.get("day") or None
                    if day is not None and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", day):
                        day = None
                    data = await self.board.trader_live(params.get("addr", ""), day)
                    if data is None:
                        return await self._json(writer, {"error": "bad address"}, gz_ok, head_only, status=400)
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/anomalies":
                    data = await self.board.anomalies(_int_param(params.get("days"), 1), _int_param(params.get("limit"), 100))
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/wash":
                    data = await self.board.wash(_int_param(params.get("days"), 1), _int_param(params.get("limit"), 30))
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/inspect":
                    data = self.board.inspect(params.get("addr", "").strip(), refresh=params.get("refresh") == "1")
                    if data is None:
                        return await self._json(writer, {"error": "bad address"}, gz_ok, head_only, status=400)
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/market_holders":
                    raw_mid = params.get("market_id") or params.get("mid") or ""
                    mid = _int_param(raw_mid, 0) if raw_mid else 0
                    data = await self.board.market_holders(
                        params.get("q", "").strip(),
                        market_id=mid if mid > 0 else None,
                        top=_int_param(params.get("top"), MARKET_DEFAULT_TOP),
                        refresh=params.get("refresh") == "1",
                        metrics=params.get("metrics") or None,
                    )
                    if data is None:
                        return await self._json(writer, {"error": "请输入 predict.fun 市场链接、slug 或市场 ID"},
                                                gz_ok, head_only, status=400)
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/market_sub_stats":
                    raw_ids = [s.strip() for s in params.get("ids", "").split(",") if s.strip()]
                    mids = [int(s) for s in raw_ids if _MARKET_ID_RE.fullmatch(s)][:50]
                    data = await self.board.market_sub_stats(mids, refresh=params.get("refresh") == "1")
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/hot_markets":
                    data = self.board.hot_markets(_int_param(params.get("limit"), 10))
                    return await self._json(writer, data, gz_ok, head_only, extra=renew)
                if path == "/api/names":
                    # 网页上还显示短地址的那些：有名字了就回给它，没有的登记去查，网页过一两秒再来问
                    want = dict.fromkeys(a.strip().lower() for a in params.get("a", "").split(","))
                    addrs = [a for a in want if _ADDR_RE.fullmatch(a)][:NAMES_API_MAX]
                    return await self._json(writer, self.board.names_for(addrs), gz_ok, head_only, extra=renew)
            except Exception:
                LOG.warning("[board] 接口 %s 处理出错", path, exc_info=True)
                return await self._json(writer, {"error": "服务器内部错误"}, gz_ok, head_only, status=500)
        return await self._send(writer, 404, "text/plain; charset=utf-8", b"not found", head_only=head_only)

    # ------------------------------------------------------------ 登录

    def _session(self, headers: Dict[str, str]) -> Optional[Tuple[str, int, str]]:
        """这个请求的登录态：(会话种类, 用户 id, 令牌)；没登录、过期、被撤销返回 None。"""
        token = _cookie(headers, SESSION_COOKIE)
        if not token:
            return None
        uid = check_token(self.secret, "session", token)
        if uid is not None:
            return ("session", uid, token) if self._admin(uid) else None
        if self.pw_secret is not None and check_token(self.pw_secret, "pw", token) == PASSWORD_UID:
            return ("pw", PASSWORD_UID, token)
        return None

    def _session_cookie(self, kind: str, uid: int, secure: str) -> str:
        secret = self.pw_secret if kind == "pw" else self.secret
        token = sign_token(secret or self.secret, kind, uid, SESSION_TTL_SEC)
        return f"{SESSION_COOKIE}={token}; Path=/; Max-Age={int(SESSION_TTL_SEC)}; HttpOnly; SameSite=Lax{secure}"

    def _renewal(self, session: Tuple[str, int, str], secure: str) -> Dict[str, str]:
        kind, uid, token = session
        if token_exp(token) - time.time() > SESSION_TTL_SEC - SESSION_RENEW_SEC:
            return {}
        return {"Set-Cookie": self._session_cookie(kind, uid, secure)}

    async def _login_ok(self, writer: asyncio.StreamWriter, head_only: bool, kind: str, uid: int, secure: str) -> None:
        await self._send(writer, 303, "text/plain; charset=utf-8", b"", head_only=head_only, extra={
            "Location": "/", "Set-Cookie": self._session_cookie(kind, uid, secure),
        })

    async def _locked(
        self, writer: asyncio.StreamWriter, head_only: bool, status: int, *,
        title: str = "这个看板只对管理员开放", error: str = "", retry_after: float = 0.0,
    ) -> None:
        """锁着的页面：开了密码登录就给密码框；管理员名单不空就提 Telegram 登录。"""
        tg = "在 Telegram 里私聊 bot 发 /board，点消息里的登录链接。" if self.telegram_login else ""
        if self.password_on:
            body = "输入管理员密码。登录一次长期有效，换浏览器或者退出登录后才要再输。"
            alt = ("也可以" + tg) if tg else ""
        elif tg:
            body, alt = tg + "登录一次长期有效。", ""
        elif self.password_too_short:
            body = "BOARD_PASSWORD 至少要 8 位，现在太短，没有开密码登录。改长以后重新部署，再打开这个网页。"
            alt = ""
        else:
            body = "还没设登录方式：在 Railway 变量里设 BOARD_PASSWORD（至少 8 位），重新部署后打开这个网页输密码。"
            alt = ""
        page = _locked_page(title, body, form=self.password_on, error=error, alt=alt)
        extra = {"Content-Security-Policy": _LOCKED_CSP}
        if retry_after:
            extra["Retry-After"] = str(int(math.ceil(retry_after)))
        await self._send(writer, status, "text/html; charset=utf-8", page, head_only=head_only, extra=extra)

    async def _password_login(
        self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter, headers: Dict[str, str], secure: str,
    ) -> None:
        """POST /login：密码对了发会话 cookie 跳回首页；错了回到锁着的页面。"""
        raw_len = headers.get("content-length", "")
        if "transfer-encoding" in headers or not raw_len.isdigit():
            return await self._send(writer, 411, "text/plain; charset=utf-8", b"length required")
        if int(raw_len) > LOGIN_BODY_MAX:
            return await self._send(writer, 413, "text/plain; charset=utf-8", b"too large")
        body = await asyncio.wait_for(reader.readexactly(int(raw_len)), 10.0)
        if not self.password_on:
            return await self._locked(writer, False, 401)
        wait = self.limiter.wait()
        if wait:
            return await self._locked(
                writer, False, 429, retry_after=wait,
                error=f"密码输错太多次，{max(1, math.ceil(wait / 60))} 分钟后再试。",
            )
        try:
            form = parse_qs(body.decode("utf-8", "replace"), keep_blank_values=True, max_num_fields=8)
        except ValueError:
            return await self._send(writer, 400, "text/plain; charset=utf-8", b"bad request")
        given = (form.get("password") or [""])[0].strip()
        if hmac.compare_digest(hashlib.sha256(given.encode()).digest(), self._pw_hash):
            LOG.info("[board] 有人用密码登录了网页看板")
            return await self._login_ok(writer, False, "pw", PASSWORD_UID, secure)
        n = self.limiter.fail()
        LOG.warning("[board] 网页看板的密码输错了（%d 分钟里第 %d 次，满 %d 次先停 %d 分钟）",
                    int(LOGIN_FAIL_WINDOW_SEC // 60), n, LOGIN_FAIL_LIMIT, int(LOGIN_FAIL_WINDOW_SEC // 60))
        return await self._locked(writer, False, 401, error="密码不对。")

    def _admin(self, uid: int) -> bool:
        try:
            return bool(self.is_admin(uid))
        except Exception:
            LOG.debug("[board] 判断管理员出错", exc_info=True)
            return False

    async def _json(
        self, writer: asyncio.StreamWriter, data: Any, gz_ok: bool, head_only: bool, status: int = 200,
        extra: Optional[Dict[str, str]] = None,
    ) -> None:
        enc: Optional[str] = None
        if status == 200:
            cached_gz = self.board.cached_resp_bytes(data, True) if gz_ok else None
            if cached_gz is not None:
                body, enc = cached_gz, "gzip"
            else:
                cached_raw = self.board.cached_resp_bytes(data, False)
                if cached_raw is not None:
                    if gz_ok and len(cached_raw) > 1024:
                        body, enc = gzip.compress(cached_raw, 1), "gzip"
                        self.board.store_resp_bytes(data, True, body)
                    else:
                        body = cached_raw
                else:
                    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()
                    self.board.store_resp_bytes(data, False, raw)
                    if gz_ok and len(raw) > 1024:
                        body, enc = gzip.compress(raw, 1), "gzip"
                        self.board.store_resp_bytes(data, True, body)
                    else:
                        body = raw
        else:
            body = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()
            if gz_ok and len(body) > 1024:
                body, enc = gzip.compress(body, 1), "gzip"
        await self._send(writer, status, "application/json; charset=utf-8", body, head_only=head_only,
                         encoding=enc, extra=extra)

    async def _send(
        self, writer: asyncio.StreamWriter, status: int, ctype: str, body: bytes, *,
        head_only: bool = False, encoding: Optional[str] = None, extra: Optional[Dict[str, str]] = None,
        cache: str = "no-store",
    ) -> None:
        reason = {200: "OK", 303: "See Other", 304: "Not Modified", 400: "Bad Request", 401: "Unauthorized",
                  404: "Not Found", 405: "Method Not Allowed", 408: "Request Timeout", 411: "Length Required",
                  413: "Content Too Large", 429: "Too Many Requests", 431: "Request Header Fields Too Large",
                  500: "Internal Server Error", 503: "Service Unavailable"}.get(status, "OK")
        lines = [f"HTTP/1.1 {status} {reason}"]
        if status != 304:
            lines.append(f"Content-Type: {ctype}")
            lines.append(f"Content-Length: {len(body)}")
        lines.extend([
            f"Cache-Control: {cache}",
            "Connection: close",
            "X-Content-Type-Options: nosniff",
            "Referrer-Policy: no-referrer",
            "X-Frame-Options: DENY",
        ])
        if encoding and status != 304:
            lines.append(f"Content-Encoding: {encoding}")
            lines.append("Vary: Accept-Encoding")
        for k, v in (extra or {}).items():
            lines.append(f"{k}: {v}")
        writer.write(("\r\n".join(lines) + "\r\n\r\n").encode("latin-1"))
        if not head_only and status != 304:
            writer.write(body)
        await writer.drain()


def _int_param(raw: Optional[str], default: int) -> int:
    try:
        return int(raw) if raw else default
    except ValueError:
        return default
