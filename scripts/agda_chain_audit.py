#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""agda_chain_audit.py — Agda 链式证明步数审计（单文件，仅标准库）

用途
  检查同一关系链上 2 步以上的传递嵌套。

判定原理
  1. 剥注释：`--` 行注释（后随字符不是符号字符才算注释）、`{- -}` 块注释（支持嵌套）、
     字符串字面量原样保留。
  2. 切语句：一行若以「标识符 + `:`/`=`」开头即新声明，链块内的续行归入当前声明。
     这样避免把相邻两条 `x = ≤ℝ-trans p q` 误并成一条 2 层链（假阳性）。
  3. 括号结构解析：`( ... )` 配对，同级相邻项构成应用脊柱，得 head + 子项。
  4. 步数：一个传递组合子（标识符以 `trans` 结尾，如 `≤ℝ-trans`、`≈ℝ-trans`、`<-≤ℝ-trans`）
     串起两个关系式，算 2 步；一条链的步数 = 1 + 其传递子项的链长。
  5. 链根：没有传递祖先的传递节点。链整段落在非传递参数里（如 `*ℝ-≤-mono … (≤ℝ-trans …)`）
     另起一根，按规则同样计入，不因"不在顶层"而漏。

边界
  * 只认 `trans` 族组合子；`beginℝ≤`/`≤ℝ⟨⟩` 这类已成链式的写法不产生条目。
  * 链若被拆成局部引理名（`≤ℝ-trans s1 (≤ℝ-trans s2 s3)` 里的 s1/s2/s3），步数按结构计，
    不追进引理体内；这是规则要的形状（链在调用点展开），不是缺陷。
  * 语句切分按行首形态判定，`let … in` 内的局部绑定会各成一条语句，不影响步数。

用法
  python3 scripts/agda_chain_audit.py src --min-steps 3
  python3 scripts/agda_chain_audit.py src/Real/Interval/Derivative --min-steps 3 --out /tmp/chain.json
  python3 scripts/agda_chain_audit.py --selftest
  退出码：存在 ≥ --min-steps 的链时返回 1，否则 0。
"""

import argparse
import bisect
import json
import os
import re
import sys

# Agda 的符号字符：`--` 后紧跟符号字符时不是注释（如 `-->` 这类算子）
SYMBOL_CHARS = set("!#$%&*+./<=>?@\\^|-~:")


class Node(object):
    """应用脊柱：head 为头部标识符（括号组为 None），children 为同级子项。"""

    __slots__ = ("head", "children", "pos")

    def __init__(self, head, children, pos):
        self.head = head
        self.children = children
        self.pos = pos


def strip_comments(text):
    """把注释替换为空格，保留换行，使行号不变。"""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == '"':
            out.append(c)
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i:i + 2])
                    i += 2
                    continue
                out.append(text[i])
                ch = text[i]
                i += 1
                if ch == '"':
                    break
            continue
        if text.startswith("{-", i):
            depth = 1
            i += 2
            while i < n and depth:
                if text.startswith("{-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-}", i):
                    depth -= 1
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            continue
        if text.startswith("--", i) and (i + 2 >= n or text[i + 2] not in SYMBOL_CHARS):
            j = text.find("\n", i)
            if j < 0:
                break
            i = j
            continue
        out.append(c)
        i += 1
    return "".join(out)


def tokenize(code):
    toks = []
    i, n = 0, len(code)
    while i < n:
        c = code[i]
        if c in " \t\r\n":
            i += 1
            continue
        if c in "()":
            toks.append((c, i))
            i += 1
            continue
        j = i
        while j < n and code[j] not in " \t\r\n()":
            j += 1
        toks.append((code[i:j], i))
        i = j
    return toks


def parse_items(toks, i):
    """返回 (items, next_index)。item = ('atom', text, pos) | ('group', items, pos)。"""
    items = []
    while i < len(toks):
        tok = toks[i][0]
        if tok == ")":
            break
        if tok == "(":
            pos = toks[i][1]
            inner, i = parse_items(toks, i + 1)
            if i < len(toks) and toks[i][0] == ")":
                i += 1
            items.append(("group", inner, pos))
        else:
            items.append(("atom", tok, toks[i][1]))
            i += 1
    return items, i


def node_of_item(item):
    if item[0] == "atom":
        return Node(item[1], [], item[2])
    return node_of_seq(item[1]) or Node(None, [], item[2])


def node_of_let(items):
    """`let b1 = e1 … in body`：各绑定体与 body 各自成根，互不嵌套。

    返回 head=None 的合成节点，其子项在 collect_roots 里按"无传递祖先"处理。
    """
    pos = items[0][2] if items else 0
    head_items, body_items = items, []
    for k, it in enumerate(items):
        if it[0] == "atom" and it[1] == "in":
            head_items, body_items = items[:k], items[k + 1:]
            break
    children = []
    cur = []
    for it in head_items:
        if it[0] == "atom" and it[1] == "=":
            if cur:
                children.append(node_of_seq(cur[1:]))
            cur = []
        else:
            cur.append(it)
    if cur:
        children.append(node_of_seq(cur[1:]))
    if body_items:
        children.append(node_of_seq(body_items))
    return Node(None, [c for c in children if c is not None], pos)


def node_of_seq(items):
    if not items:
        return None
    while items and items[0][0] == "atom" and items[0][1] in ("in", "where"):
        items = items[1:]
    if not items:
        return None
    if items[0][0] == "atom" and items[0][1] == "let":
        return node_of_let(items[1:])
    first = node_of_item(items[0])
    if first is None:
        return None
    children = list(first.children)
    for it in items[1:]:
        sub = node_of_item(it)
        if sub is not None:
            children.append(sub)
    return Node(first.head, children, first.pos)


def is_trans(node):
    h = node.head
    return bool(h) and h.endswith("trans") and "." not in h


def trans_nesting(node):
    """传递节点自身的嵌套层数（trans 个数）。非传递子项不延伸本链。

    只有传递节点本身才使层数加一：`λ n n≥N → ≤-<-trans p q` 里的 λ 只是外壳，
    把 2 步链算成 3 步会让每个 λ 体里的链都升级成违规。
    """
    best = 0
    for ch in node.children:
        if ch is not None and is_trans(ch):
            d = trans_nesting(ch)
            if d > best:
                best = d
    return best + 1 if is_trans(node) else best


def collect_roots(node, in_chain, out):
    if node is None:
        return
    t = is_trans(node)
    if t and not in_chain:
        out.append(node)
    for ch in node.children:
        collect_roots(ch, t and is_trans(ch), out)


def normalize_tokens(toks):
    """去掉 λ 绑定头（`λ x →` 的绑定与箭头不携带链结构）。"""
    out = []
    i, n = 0, len(toks)
    while i < n:
        t = toks[i][0]
        if t in ("λ", "\\"):
            j = i + 1
            while j < n and toks[j][0] != "→":
                j += 1
            i = j + 1 if j < n else i + 1
            continue
        out.append(toks[i])
        i += 1
    return out


def split_items(seg):
    """按元组分隔符 `,` / `;` 切开一段记号，返回若干独立表达式。"""
    out, cur = [], []
    for tok in seg:
        if tok[0] in (",", ";"):
            if cur:
                out.append(cur)
            cur = []
        else:
            cur.append(tok)
    if cur:
        out.append(cur)
    return out


def audit_text(text, min_steps):
    """返回该文本内所有 ≥ min_steps 的链，以及全部链的计数。"""
    code = strip_comments(text)

    line_starts = [0]
    for i, ch in enumerate(code):
        if ch == "\n":
            line_starts.append(i + 1)

    def line_of(pos):
        return bisect.bisect_right(line_starts, pos)

    found, total = [], 0
    toks = normalize_tokens(tokenize(code))
    last_name = [None]

    def flush(seg, name):
        nonlocal total
        if name:
            last_name[0] = name
        if not seg:
            return
        # 导入声明与语法声明不是证明体：`renaming (≤-trans to ≤N-trans)` 之类
        # 的重命名子句会把两个同名后缀 `trans` 的标识符连成一条假链，必须整体跳过。
        if seg[0][0] in ("open", "import", "module", "infix", "infixl", "infixr",
                         "syntax", "private", "postulate", "data", "record"):
            return
        # `,` / `;` 是元组与记录的分量分隔符，两侧是并列项而不是应用参数，
        # 传递链不可能跨过它：`(a , trans b (trans c d))` 里的两条链互不嵌套。
        # 不切分会让并列的 `<-≤-trans p q , <-≤-trans p r` 被当成父子而多算一步。
        for piece in split_items(seg):
            hit_piece(piece, name)

    def hit_piece(piece, name):
        nonlocal total
        items, _ = parse_items(piece, 0)
        root = node_of_seq(items)
        if root is None:
            return
        hits = []
        collect_roots(root, False, hits)
        for node in hits:
            total += 1
            steps = trans_nesting(node) + 1
            if steps >= min_steps:
                found.append({
                    "line": line_of(node.pos),
                    "name": name or last_name[0],
                    "head": node.head,
                    "steps": steps,
                })

    # `=` 是硬边界：左侧是函数头与模式，右侧是定义体。绑定名取左侧首 token，
    # 因此 `A≈B = …`、`scale-small X a e E h 0≤h cap = …` 这类含符号或带参数的
    # 定义名都能被正确归属（按行首正则切分会在 `A≈B` 上失效）。
    # `in`/`where` 同样切段：`let a = 1 in <body>` 若不切，`<body>` 会成为 `1` 的
    # 同级兄弟，链根被截断，步数少算一层。
    # 两者只在括号深度 0 处生效，否则 `≤ℝ-trans (let y = a in b) c` 这类参数里的
    # let 会把链从中间切断。
    seg, pending, depth = [], None, 0
    for tok in toks:
        t = tok[0]
        if t in ("(", "{", "⦃"):
            depth += 1
        elif t in (")", "}", "⦄"):
            depth = max(0, depth - 1)
        if depth == 0 and t == "=":
            flush(seg, pending)
            pending = seg[0][0] if seg else None
            seg = []
        elif depth == 0 and t == ":":
            # 类型签名 `f : 类型` 不是证明体。上一条定义若无 `=` 边界的补充，
            # 其函数体与下一条签名会连成一段，签名里的 `≈ℝ-trans` 之类会被
            # 当成函数体的传递子项。`:` 处切段即断开，签名本身也不再计入。
            # 签名左侧的定义名已进 seg，切段时一并丢弃，免得它被当成函数体的子项。
            flush(seg[:-1], pending)
            pending = None
            seg = []
        elif depth == 0 and t in ("in", "where"):
            flush(seg, pending)
            pending = None
            seg = []
        else:
            seg.append(tok)
    flush(seg, pending)
    return found, total


def audit_paths(paths, min_steps):
    files = []
    for p in paths:
        if os.path.isdir(p):
            for root, _dirs, names in os.walk(p):
                for nm in names:
                    if nm.endswith(".agda"):
                        files.append(os.path.join(root, nm))
        else:
            files.append(p)
    files.sort()

    report = {"files": {}, "min_steps": min_steps, "scanned": len(files),
              "total_chains": 0, "violations": 0}
    for path in files:
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
        found, total = audit_text(text, min_steps)
        report["total_chains"] += total
        report["violations"] += len(found)
        if found:
            found.sort(key=lambda d: (d["line"], -d["steps"]))
            report["files"][path] = found
    return report


SELFTEST = [
    # (源码, 期望的 (步数列表), 说明)
    ("f = ≤ℝ-trans a b\n", [2], "单个 trans = 2 步"),
    ("f = ≤ℝ-trans a (≤ℝ-trans b c)\n", [3], "右侧嵌套两层"),
    ("f = ≤ℝ-trans a (≤ℝ-trans b (≤ℝ-trans c d))\n", [4], "右侧嵌套三层"),
    ("f = ≤ℝ-trans (≤ℝ-trans a b) c\n", [3], "左侧嵌套"),
    ("f = *ℝ-≤-mono x y h (≤ℝ-trans a b) 0≤h\n", [2], "参数位里的链另起一根"),
    ("x = ≤ℝ-trans p q\ny = ≤ℝ-trans r s\n", [2, 2], "相邻两条语句不得误并为 3 步"),
    ("f = ≈ℝ-trans a (≈ℝ-trans b c)\n", [3], "≈ 链同样计"),
    ("f = beginℝ≤\n  a ≤ℝ⟨ p ⟩\n  b ≤ℝ∎\n", [], "已成链式的不产生条目"),
    ("-- ≤ℝ-trans a (≤ℝ-trans b c)\nf = ≤ℝ-trans a b\n", [2], "注释内容不参与计数"),
    ("f =\n  let\n    a = 1\n  in\n    ≈ℝ-trans s0\n      (≈ℝ-trans s1 (≈ℝ-trans s2 (≈ℝ-trans s3\n        (≈ℝ-trans s4 (≈ℝ-trans s5 s6)))))\n", [7],
     "let … in 之后的链不得被 in 截断"),
    ("f = g (λ x → ≤ℝ-trans a b) c\n", [2], "λ 绑定头不影响参数里的链"),
    ("f = ≈ℝ-trans (let y = a in ≈ℝ-trans p q) r\n", [2, 2],
     "参数里的 let：体内链另起一根，外层仍按 2 步"),
    ("f = ≤ℝ-trans\n      (mul-le-l c h e h≤jh 0≤c)\n      (≤ℝ-trans\n        (*ℝ-≤-mono c c4 e c≤c4 0≤e)\n        agcap)\n", [3],
     "多行排版下步数不变"),
]


def selftest():
    bad = 0
    for src, expect, note in SELFTEST:
        found, _ = audit_text(src, 2)
        got = sorted(d["steps"] for d in found)
        if got != sorted(expect):
            bad += 1
            print("FAIL  %-30s 期望 %s 实得 %s" % (note, expect, got))
        else:
            print("ok    %s" % note)
    if bad:
        print("selftest 失败 %d 例" % bad)
        return 1
    print("selftest 通过 %d 例" % len(SELFTEST))
    return 0


def load_baseline(path):
    counts = {}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if len(parts) != 2:
                continue
            counts[parts[0]] = int(parts[1])
    return counts


def write_baseline(path, report):
    rows = sorted((p, len(v)) for p, v in report["files"].items())
    with open(path, "w", encoding="utf-8") as fh:
        fh.write("# 链式证明存量基线：每文件违规条数（编译性能规则第 12 条）\n")
        fh.write("# 只减不增：清零一处就把该行删掉或减小；新增文件出现违规必须当次清零\n")
        for p, n in rows:
            fh.write("%s %d\n" % (p, n))
    return len(rows)


def main(argv):
    ap = argparse.ArgumentParser(description="Agda 链式证明步数审计（编译性能规则第 12 条）")
    ap.add_argument("paths", nargs="*", help="目录或 .agda 文件，可多个")
    ap.add_argument("--min-steps", type=int, default=3,
                    help="报告阈值（默认 3：2 步的链按规则保持原样）")
    ap.add_argument("--out", help="结果 JSON 路径")
    ap.add_argument("--baseline", help="存量基线文件；逐文件比对，超出即失败")
    ap.add_argument("--update-baseline", help="把当前结果写成基线文件")
    ap.add_argument("--show", type=int, default=40, help="人读输出最多列几条")
    ap.add_argument("--selftest", action="store_true", help="跑内置用例后退出")
    args = ap.parse_args(argv)

    if args.selftest:
        return selftest()
    if not args.paths:
        ap.error("需要至少一个路径")

    rep = audit_paths(args.paths, args.min_steps)
    rows = []
    for path, items in rep["files"].items():
        for it in items:
            rows.append((path, it))
    rows.sort(key=lambda r: (-r[1]["steps"], r[0], r[1]["line"]))

    print("files %d  files_with_violations %d  chains %d  violations(>=%d steps) %d"
          % (rep["scanned"], len(rep["files"]), rep["total_chains"], args.min_steps,
             rep["violations"]))
    for path, it in rows[:args.show]:
        print("  %-5d %-14s %s:%d" % (it["steps"], it["head"], path, it["line"]))
    if len(rows) > args.show:
        print("  ... 其余 %d 条见 JSON" % (len(rows) - args.show))

    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(rep, fh, ensure_ascii=False, indent=1)
        print("json -> %s" % args.out)

    if args.update_baseline:
        n = write_baseline(args.update_baseline, rep)
        print("baseline -> %s（%d 个文件）" % (args.update_baseline, n))

    if args.baseline:
        base = load_baseline(args.baseline)
        cur = dict((p, len(v)) for p, v in rep["files"].items())
        worse = [(p, cur[p], base.get(p, 0)) for p in cur if cur[p] > base.get(p, 0)]
        better = [p for p in base if cur.get(p, 0) < base[p]]
        for p, c, b in sorted(worse):
            print("REGRESS %s：%d 条，基线 %d" % (p, c, b))
        if better:
            print("note：%d 个文件低于基线，可下调 scripts/chain_baseline.txt" % len(better))
        if worse:
            return 1
        print("baseline 通过：无文件超出存量")
        return 0

    if args.update_baseline:
        return 0
    return 1 if rep["violations"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
