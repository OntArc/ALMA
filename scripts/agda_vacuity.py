#!/usr/bin/env python3
"""Signature vacuity screen for the ALMA Agda tree.

理由 / Rationale
----------------
`--safe` 只查类型与覆盖，不查**前提能否同时成立**；因此「空真定理」
（前提互斥、或某个前提根本不可居住）可以一路通过门禁。本脚本做三类
**可判定**的筛查；第四类（任意复杂谓词的可居住性）不可判定，不假装能查。

Checks
------
V1 联合矛盾 / joint contradiction
   把签名里的比较原子抽出来，按量级表达式归组，每侧记成
   (有理数, 是否开区间) 的端点再判交：区间为空即报。
V2 量级地板与天花板 / magnitude floor and ceiling
   用库里已证的量级地板/天花板判定相斥前提；每条地板/天花板都带 src 见证。
   判据用开闭语义，故 `≤`、`<`、`≡` 一视同仁：
   地板 (lb, 开) 与上界 (c, 开) 相斥 ⟺ c < lb 或（c = lb 且任一侧开）。
V3 无消费者窗口 / consumer-free window（advisory，不进退出码）
   携带窗口假设（bound/mag/width）但全树没有活消费者的定理。消费者只按
   代码里的记号计，注释先剥掉，声明自身块内的出现不算；反复剔除到不动点，
   故「A 只被同样没人用的 B 引用」这类死簇会一并查出。旧版只数名字在全树
   的出现次数（≤ 2 即报），既被注释里的散文抬高，也看不见成簇的死件。
   结果分两张表，处置不同：`v3_zero_consumer_advisory` 是库内彻底没人用
   （`refs=0`），多为「等下游来消费的终端定理」；`v3_dead_cluster_advisory`
   是引用者自己也无人使用（死簇），「搬迁后被 `-c` 取代的旧实例」落在这里，
   33X／636 轮删掉的那几条正是这一类。两表都带 `via`（前三个引用者）。

Witnesses（地板与天花板，逐条来自 src，改库后须同步）
----------------------------------------------------
bound ≥ 1 严格   Real/Interval/Trig/RepBound.agda:88   one<bound
width ≥ 0 严格   Real/IntervalEquiv.agda:685           0<width
mag   ≥ 0 非严格 Real/Interval/Mul.agda:47             0≤mag
ε     ≥ 0 严格   Real.agda:174                         0<ε
ε     ≤ 1 非严格 Real/Archimedean.agda:119             ε-≤-1

注：`mag` 的地板不能用 `Real/Interval/Rational.agda:290 mag-≤`——那条是
条件式 `l ≤ x → x ≤ u → ∣ x ∣ ≤ mag l u`，推不出无条件的 `0 ≤ mag a b`；
无条件形态是 `Real/Interval/Mul.agda:47 0≤mag : ∀ a b → 0ℚ ≤ mag a b`。

字面量 / Literals
-----------------
支持 `2ℚ`、`3/2`、`(+ 3 / 2)`、`embed 3`、`- 1`；`embed n` 依 `embed1≡1`
（Real.agda:417）映射到整数 n。一律解析为 fractions.Fraction，不用浮点，
故开闭判据对整数与分数同等精确。

前提与结论 / premises versus conclusion
   只在**前提**里找空真原子。顶层 `→` 分段（括号内的 `→` 不算），末段是
   结论；前提取末段之前的段，但遇到以 `∀`／`Σ`／`∃`／`λ`／`Π`／`Set`
   开头的段只收该段自身就停手——那是省略括号的结论脊（`Σ ℕ λ N → … → Q`）
   入口，其后各段属于返回类型，不能当假设。保留该段自身，是为了不丢
   `Σ ℕ (λ j → …) →` 这类「给定一个 Σ 见证」的真前提（如 RegTendstoMul
   的 mul-at）。ASCII `->` 与 `→` 一并认。
   量级表达式的参数允许一层嵌套（`mag (RealI.l x) (RealI.u x)` 这类端点窗口
   写法整层在用，不放宽就一个原子也抽不出）；量级表达式必须是比较的**一整边**：
   `ε k * s`、`embed 46 * ε k` 既不得被
   读成光秃的 `ε k`（参数到算术算子为止），两侧若紧贴 `*+-÷/⊔⊓` 也整条
   丢弃（`FOLLOW_OPS`）；否则会凭空造出 `ε j` 与常数相斥的假原子。
   `≡` 原子同时受地板与天花板两面检查。

否定性护栏跳过 / refutations skipped
   结论（顶层最后一个 `→` 之后）为 `⊥` 或 `¬` 时整条跳过：前提本就不可
   满足，正是它要证的。`⊥` 只出现在前提里则不跳过，因为那种情形的前提
   仍可能为空（`(h : bound x ≤ 1ℚ) → (⊥ → ℕ) → Foo`）。

签名块 / Signature block
   从顶格 `name :` 起，到下一个顶格非注释行为止，不设行数上限。旧版设
   16 行上限，而现树有 17 条签名超 16 行（最长 27 行，
   CosDoubleReal.agda:1139 prod-reindex），尾部前提会被截断而漏筛。

Exit code
---------
1 若 V1 或 V2 有发现，0 否则。

用法 / Usage
------------
    python3 scripts/agda_vacuity.py [SRC_ROOT]   # 默认 src

验证记录 / Validation（`/home/zgah/.wk/accept2.py` 18 条造例逐条断言）
---------------------------------------------------------------------
旧树 /home/zgah/.wk/src.base615（616 轮 mag 替换前）：V1=0，V2=5，
   V3=18（cluster 47），五条恰为人工查出的 `bound x ≤ 1ℚ` 空真前提
   （cosSample≤1、sinSample≤1、cosqW-double-ctx、cos-dia-double-pt、
   cos-dia-double）。
现行 src（639 轮后）：V1=0，V2=0，V3=14（cluster 42），RC=0。
639 轮删前件验证：改动前的 CosDoubleReal 恰被 V3 点名四条待删实例——
   centre-half-of-double、double-cen-align、abs-sum≤two 报在 zero 表，
   double-sum≤two 报在 cluster 表且 via=[double-cen-align]，即「只被死件
   引用」的成簇死件被 637 轮的不动点逻辑抓到；删除后 zero 17→14、
   cluster 43→42，四条全部消失。
V3 造例（/home/zgah/.wk/accept3.py，7 条逐条断言）：无人使用的终端定理、
   只被死件引用的成簇死件、只被注释提到的名字、只自递归的声明都报；被导入
   表 `using` 引用、或经活件传递引用的不报。V1/V2 的 18 条造例仍由
   /home/zgah/.wk/accept2.py 逐条断言（UNIT_ALL_OK）。
造例：V1 分数相斥（3/2 vs 1/2）；V2 严格地板下 `≤`／`<`／`≡` 三种算子、
   非严格地板 `mag` 的 `<` 报而 `≤`／`≡` 不报、`≡` 撞天花板、`- 1ℚ`
   负有理数、`embed 1` 别名、20 行签名越界前提；结论为 ⊥ 的护栏件跳过、
   前提含 ⊥ 的空真件不跳过；`1ℚ < ε k * X`、`embed 46 * ε k < ε j`
   这类因子位写法不得误报；结论脊（括号内／省略括号两种写法）里的原子
   不得当假设，而同一写法前提段的原子仍要报。
覆盖边界 / Coverage boundary
---------------------------
本脚本是第 1 层静态门禁：只认「量级函数对字面常数」。别名转述、自定义
谓词的可居住性、一般复杂谓词的联合矛盾都不查——那需要第 2 层编译探针
（对候选前提生成 `¬ ((params) → P₁ × … × Pₙ)` 并编译，RC=0 才算 sound 地
确认不可居住；探针不通过只能记「待判」，不能记「成立」）。

已知不完备 / Known limits
-------------------------
只认「量级函数对字面常数」形态；字面对字面的比较、经别名或中间变量
转述的前提、以及任意谓词的可居住性都不查。

V3 的根是「声明自身块之外的任何引用」，不是模块导出面：一个只为将来的
消费者而写的引理会被报出来，这是本意（advisory），不是误报。跨文件同名
按名字计消费者，故只会少报、不会多报。V3 在**改动之后**的树上运行，只能
看到幸存者；要判断「删掉某件是否安全」，须先把改动前的该文件单独放进一个
临时根再跑一次。
"""
import json
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction

# 量级地板 / magnitude floor: 名 -> (下界, 是否开区间, 见证)
FLOOR = {
    'bound': (Fraction(1), True, 'Real/Interval/Trig/RepBound.agda:88 one<bound'),
    'width': (Fraction(0), True, 'Real/IntervalEquiv.agda:685 0<width'),
    'mag': (Fraction(0), False, 'Real/Interval/Mul.agda:47 0≤mag'),
    'ε': (Fraction(0), True, 'Real.agda:174 0<ε'),
}
# 量级天花板 / magnitude ceiling: 名 -> (上界, 是否开区间, 见证)
CEIL = {
    'ε': (Fraction(1), False, 'Real/Archimedean.agda:119 ε-≤-1'),
}

MAGNAMES = 'bound|width|mag|ε'
LEQ_OPS = ('≤', '≤ℚ', '≤ℝ', '<=')
LT_OPS = ('<', '<ℚ', '<')
EQ_OPS = ('≡', '==')
OPS = '|'.join(('≤ℚ', '≤ℝ', '≤', '<=', '<ℚ', '<', '≡', '=='))
# 量级表达式两侧若紧贴这些算子，说明它只是因子，不是比较的一整边。
FOLLOW_OPS = '*+-÷/⊔⊓'
# 顶层段以这些词开头，说明已进入结论脊（量词、抽象、Σ、类型层级）。
KEYWORD_HEADS = ('∀', 'Σ', '∃', 'λ', 'Π', 'record', 'Set')

SIG = re.compile(r'^([^\s:]+)\s*:(?:\s|$)')
# 参数里不得含算术算子，否则 `ε k * s` 会被读成 `ε` 加参数 `k * s`。
ARG_CHARS = r'[^()≤<>≡*+÷/⊔⊓]'
# 参数允许一层嵌套：`mag (RealI.l (x +ℝ embedℚ h)) (RealI.u (x +ℝ embedℚ h))`
# 这类端点窗口写法整个三角层都在用，不放宽就一个原子也抽不出来。
ARG_ATOM = r'\((?:[^()]|\([^()]*\))*\)'
ARG_LEFT = r'(?:' + ARG_ATOM + '|' + ARG_CHARS + r')*?'
ARG_RIGHT = r'(?:' + ARG_ATOM + '|' + ARG_CHARS + r')*'
# 字面量：`2ℚ`、`3/2`、`(+ 3 / 2)`、`embed 3`、`- 1`
LIT = (r'(?:[-+]?\s*\(\s*[-+]?\s*(?:embed\s+\d+|\d+\s*/\s*\d+|\d+\s*ℚ)\s*\)'
       r'|[-+]?\s*embed\s+\d+'
       r'|[-+]?\s*\d+\s*/\s*\d+'
       r'|[-+]?\s*\d+\s*ℚ)')
LEFTMAG = re.compile(r'\b(' + MAGNAMES + r')\s*(' + ARG_LEFT + r')\s*(' + OPS + r')\s*(' + LIT + r')')
RIGHTMAG = re.compile(r'(' + LIT + r')\s*(' + OPS + r')\s*(' + MAGNAMES + r')\b(' + ARG_RIGHT + r')')


def norm(s):
    return re.sub(r'\s+', ' ', s).strip()


def parse_lit(tok):
    """字面量 -> Fraction；embed n 依 embed1≡1 映射到整数 n。"""
    t = tok.strip()
    while t.startswith('(') and t.endswith(')'):
        t = t[1:-1].strip()
    sign = 1
    if t[:1] in ('-', '+'):
        sign = -1 if t[0] == '-' else 1
        t = t[1:].strip()
    t = re.sub(r'\s+', '', t)
    if t.endswith('ℚ') or t.endswith('ℝ'):
        t = t[:-1]
    if t.startswith('embed'):
        t = t[len('embed'):]
    if '/' in t:
        a, b = t.split('/')
        return sign * Fraction(int(a), int(b))
    return sign * Fraction(int(t))


def refuted(low, high):
    """开闭端点相斥：low=(v,开)，high=(v,开)，区间为空则真。"""
    (lv, lopen), (hv, hopen) = low, high
    return hv < lv or (hv == lv and (lopen or hopen))


def min_hi(a, b):
    if a[0] != b[0]:
        return a if a[0] < b[0] else b
    return (a[0], a[1] or b[1])


def max_lo(a, b):
    if a[0] != b[0]:
        return a if a[0] > b[0] else b
    return (a[0], a[1] or b[1])


def declarations(root):
    """产出 (文件名, 行号, 名字, 拼接后的签名文本)；签名块不设行数上限。"""
    for dirpath, _, files in os.walk(root):
        for fn in sorted(files):
            if not fn.endswith('.agda'):
                continue
            path = os.path.join(dirpath, fn)
            lines = open(path, encoding='utf-8').read().split('\n')
            i = 0
            while i < len(lines):
                m = SIG.match(lines[i])
                if not m or lines[i].lstrip().startswith('--'):
                    i += 1
                    continue
                start = i + 1
                buf, j = [lines[i]], i + 1
                while j < len(lines):
                    ln = lines[j]
                    if ln and not ln[0].isspace() and not ln.lstrip().startswith('--'):
                        break
                    buf.append(ln)
                    j += 1
                yield fn, start, m.group(1), ' '.join(buf)
                i = j


def split_top(body):
    """把类型按顶层 → 分段，返回 (前提文本, 结论文本)。

    前提 = 末段之前的所有段；但一旦遇到以量词/λ/Σ 开头的段，只收该段自身
    就停手——那是结论脊（`Σ ℕ λ N → … → Q` 这类省略括号的写法）的入口，
    其后的段属于结论，不能当假设。括号内的 → 一律不算分段点。
    """
    text = body.replace('->', '→')
    segs, depth, cur = [], 0, []
    for ch in text:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth = max(0, depth - 1)
        if ch == '→' and depth == 0:
            segs.append(''.join(cur))
            cur = []
        else:
            cur.append(ch)
    segs.append(''.join(cur))
    prem = []
    for seg in segs[:-1]:
        t = seg.strip()
        prem.append(t)
        if t.startswith(KEYWORD_HEADS):
            break
    return ' '.join(prem), segs[-1].strip()


def followed_by_op(body, pos):
    """比较位置之后紧跟算术算子，说明量级只是因子，不是一整边。"""
    tail = body[pos:].lstrip()
    return bool(tail) and tail[0] in FOLLOW_OPS


WITNESS = re.compile(r'^(\S+\.agda):(\d+)\s+(\S+)$')


def witness_issues(root):
    """核对 FLOOR/CEIL 的见证名是否仍在所述文件中。

    没有这道自检时，库内一次改名会让 V2 静默归零，看起来「没有问题」。
    见证失效必须报 WITNESS STALE，而不是报 0 条发现。
    """
    seen = defaultdict(set)
    for fn, _line, name, _text in declarations(root):
        seen[fn].add(name)
    issues = []
    for table, tname in ((FLOOR, 'FLOOR'), (CEIL, 'CEIL')):
        for mag, entry in table.items():
            wit = entry[2]
            m = WITNESS.match(wit)
            if not m:
                issues.append('%s[%s]: 见证字段无法解析 %r' % (tname, mag, wit))
                continue
            path, _ln, name = m.group(1), m.group(2), m.group(3)
            base = os.path.basename(path)
            if base not in seen:
                issues.append('%s[%s]: 见证所在文件 %s 不存在' % (tname, mag, path))
            elif name not in seen[base]:
                issues.append('%s[%s]: 见证 %s 已不在 %s（改名或挪动）'
                              % (tname, mag, name, base))
    return issues


def preceded_by_op(body, pos):
    """位置之前紧贴算术算子，说明左边只是因子，不是一整边。"""
    head = body[:pos].rstrip()
    return bool(head) and head[-1] in FOLLOW_OPS


TOKEN = re.compile(r'[^\s(){}\[\];,]+')


def strip_comments(text):
    """剥掉块注释与行注释：注释里的名字不算消费者。"""
    return re.sub(r'--[^\n]*', '', re.sub(r'\{-.*?-\}', ' ', text, flags=re.S))


def scan(root):
    """按文件给出记号的出现行与声明块，供 V3 计数。

    `toks[fn][name]` 是 name 作为完整记号出现的行号表，`blocks[fn]` 是
    (名字, 起始行, 结束行) 的块表；两者的行号都以剥注释后的文本为准。
    """
    toks, blocks = {}, {}
    for dirpath, _, files in os.walk(root):
        for fn in sorted(files):
            if not fn.endswith('.agda'):
                continue
            text = strip_comments(open(os.path.join(dirpath, fn), encoding='utf-8').read())
            lines = text.split('\n')
            d = defaultdict(list)
            for ln, line in enumerate(lines, 1):
                for tok in TOKEN.findall(line):
                    d[tok].append(ln)
            toks[fn] = d
            bl, i = [], 0
            while i < len(lines):
                m = SIG.match(lines[i])
                if not m or lines[i].lstrip().startswith('--'):
                    i += 1
                    continue
                j = i + 1
                while j < len(lines):
                    if SIG.match(lines[j]):
                        break
                    j += 1
                bl.append((m.group(1), i + 1, j))
                i = j
            blocks[fn] = bl
    return toks, blocks


def dead_set(toks, blocks):
    """反复剔除无消费者的声明，直到不动点，返回 (死件键集合, 引用表)。

    键是 (文件, 名字)。引用点落在某声明块内即记该声明为引用者；落在块外
    （如导入表、编译指示）记为空引用者，永远算活。自身块内的出现先剔掉，
    故只自递归、无人使用的声明同样会死。
    """
    sites = defaultdict(list)
    for fn, d in toks.items():
        for name, lns in d.items():
            for ln in lns:
                sites[name].append((fn, ln))
    refs = {}
    for fn, bl in blocks.items():
        for idx, (name, s, e) in enumerate(bl):
            key = (fn, name)
            out = []
            for f2, ln in sites.get(name, ()):
                if f2 == fn and s <= ln <= e:
                    continue
                owners = blocks[f2]
                owner = None
                for (nm2, s2, e2) in owners:
                    if s2 <= ln <= e2:
                        owner = (f2, nm2)
                        break
                if owner == key:
                    continue
                out.append(owner)
            refs[key] = out
    dead = set()
    while True:
        newly = set()
        for key, out in refs.items():
            if key in dead:
                continue
            if all((o is not None and o in dead) for o in out):
                newly.add(key)
        if not newly:
            break
        dead |= newly
    return dead, refs


def main(root):
    stale = witness_issues(root)
    v1, v2, window = [], [], []
    total = 0
    for mod, line, name, text in declarations(root):
        total += 1
        raw_body = text.split(':', 1)[1] if ':' in text else ''
        body, concl = split_top(raw_body)
        if concl.startswith('⊥') or concl.startswith('¬'):
            # 否定性护栏：前提本就不可满足，正是它要证的。
            continue
        groups = defaultdict(lambda: {'lo': None, 'hi': None})
        is_window = False
        for m in LEFTMAG.finditer(body):
            fn, args, op, raw = m.group(1), norm(m.group(2)), m.group(3), m.group(4)
            if followed_by_op(body, m.end(2)):
                continue
            try:
                c = parse_lit(raw)
            except (ValueError, ZeroDivisionError):
                continue
            atom = '%s %s %s %s' % (fn, args, op, norm(raw))
            if fn in ('bound', 'mag', 'width'):
                is_window = True
            g = groups[(fn, args)]
            hi = (c, op in LT_OPS)
            g['hi'] = hi if g['hi'] is None else min_hi(g['hi'], hi)
            if op in EQ_OPS:
                g['lo'] = (c, False) if g['lo'] is None else max_lo(g['lo'], (c, False))
            if fn in FLOOR and refuted(FLOOR[fn][:2], hi):
                v2.append({'file': mod, 'line': line, 'decl': name, 'hyp': atom,
                           'why': '%s 的地板 %s%s，见证 %s'
                                  % (fn, FLOOR[fn][0],
                                     '（开）' if FLOOR[fn][1] else '（闭）', FLOOR[fn][2])})
            if op in EQ_OPS and fn in CEIL and refuted(hi, CEIL[fn][:2]):
                v2.append({'file': mod, 'line': line, 'decl': name, 'hyp': atom,
                           'why': '%s 的天花板 %s%s，见证 %s'
                                  % (fn, CEIL[fn][0],
                                     '（开）' if CEIL[fn][1] else '（闭）', CEIL[fn][2])})
        for m in RIGHTMAG.finditer(body):
            raw, op, fn, args = m.group(1), m.group(2), m.group(3), norm(m.group(4))
            if preceded_by_op(body, m.start(1)) or followed_by_op(body, m.end(4)):
                continue
            try:
                c = parse_lit(raw)
            except (ValueError, ZeroDivisionError):
                continue
            atom = '%s %s %s %s' % (norm(raw), op, fn, args)
            g = groups[(fn, args)]
            lo = (c, op in LT_OPS)
            g['lo'] = lo if g['lo'] is None else max_lo(g['lo'], lo)
            if op in EQ_OPS:
                g['hi'] = (c, False) if g['hi'] is None else min_hi(g['hi'], (c, False))
            if fn in CEIL and refuted(lo, CEIL[fn][:2]):
                v2.append({'file': mod, 'line': line, 'decl': name, 'hyp': atom,
                           'why': '%s 的天花板 %s%s，见证 %s'
                                  % (fn, CEIL[fn][0],
                                     '（开）' if CEIL[fn][1] else '（闭）', CEIL[fn][2])})
            if op in EQ_OPS and fn in FLOOR and refuted(FLOOR[fn][:2], lo):
                v2.append({'file': mod, 'line': line, 'decl': name, 'hyp': atom,
                           'why': '%s 的地板 %s%s，见证 %s'
                                  % (fn, FLOOR[fn][0],
                                     '（开）' if FLOOR[fn][1] else '（闭）', FLOOR[fn][2])})
        for (fn, args), g in groups.items():
            if g['lo'] is None or g['hi'] is None:
                continue
            if refuted(g['lo'], g['hi']):
                v1.append({'file': mod, 'line': line, 'decl': name,
                           'term': ('%s %s' % (fn, args)).strip(),
                           'lower': str(g['lo'][0]), 'upper': str(g['hi'][0]),
                           'why': '签名同时要求下界与上界，区间为空'})
        if is_window:
            window.append((mod, line, name))

    v3, v3c = [], []
    if window:
        toks, blocks = scan(root)
        dead, refs = dead_set(toks, blocks)
        for mod, line, name in window:
            key = (mod, name)
            if key not in dead:
                continue
            out = refs.get(key, ())
            item = {'file': mod, 'line': line, 'decl': name,
                    'refs': len(out),
                    'via': sorted({o[1] for o in out if o is not None})[:3]}
            if out:
                item['why'] = '携带窗口假设，引用它的声明自己也无人使用'
                v3c.append(item)
            else:
                item['why'] = '携带窗口假设但全树只在自身块内出现'
                v3.append(item)

    print(json.dumps({'root': os.path.abspath(root), 'declarations': total,
                      'witness_stale': stale,
                      'v1_joint_contradiction': v1, 'v2_magnitude_floor': v2,
                      'v3_zero_consumer_advisory': v3,
                      'v3_dead_cluster_advisory': v3c}, ensure_ascii=False, indent=1))
    print('DECLS=%d V1=%d V2=%d V3(advisory)=%d (cluster %d)'
          % (total, len(v1), len(v2), len(v3), len(v3c)),
          file=sys.stderr)
    for it in stale:
        print('WITNESS STALE: %s' % it, file=sys.stderr)
    if stale:
        # 见证失效时 V2 的 0 条发现没有意义，单独给出退出码 2。
        return 2
    return 1 if (v1 or v2) else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else 'src'))
