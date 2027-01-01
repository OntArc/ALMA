#!/usr/bin/env python3
# ------------------------------------------------------------------------
# Advisory style audit for the comment and layout rules
#
# 注释与版面规则的咨询性审计脚本
# ------------------------------------------------------------------------
#
# Usage: python3 scripts/agda_style_audit.py <files...> | --all
# 用法：python3 scripts/agda_style_audit.py <文件...> | --all
#
# Checks: file header shape, section-title rules, bilingual comment pairing,
# sentence-final periods, blank line between definitions, import grouping and
# alphabetical order, nested where/let, and per-definition bilingual comments.
# 检查项：文件头形态、章节标题规则、双语注释配对、段末句号、定义间空行、
# 导入分组与字母序、嵌套 where/let，以及每条定义的双语注释。
#
# Known limits: the blank-line and definition-head tests are heuristic, so a
# report entry is a lead to check by eye, not a proof of a violation.
# 已知边界：空行与定义头判据为启发式，报出项须目视复核，不等于已证违规。

import io
import os
import re
import sys
import json

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CJK = re.compile(r"[\u4e00-\u9fff]")
DASH = re.compile(r"^-{10,}$")
DEFHEAD = re.compile(r"^([A-Za-z][A-Za-z0-9'\-]*)(\s|:)")
STDLIB = ("Agda", "Data", "Relation", "Algebra", "Function", "Level", "Record",
          "Reflection", "IO", "Codata", "Size", "Foreign", "Prim", "StrictSize")


def lines_of(p):
    return io.open(p, encoding="utf-8").read().split("\n")


def is_cmt(l):
    s = l.strip()
    return s.startswith("--") and not DASH.match(s)


def cmt_body(l):
    return l.lstrip()[2:].strip()


def audit(path):
    L = lines_of(path)
    r = {}
    issues = []

    # ---- A. 文件头
    if not DASH.match(L[0].strip()):
        issues.append(("header", 1, "first line is not a rule"))
        j = 0
    else:
        j = None
        for k in range(1, len(L)):
            if DASH.match(L[k].strip()):
                j = k
                break
        if j is None:
            issues.append(("header", 1, "missing closing rule"))
            j = 0
    if j:
        segs = [[]]
        for k in range(1, j):
            if not is_cmt(L[k]):
                issues.append(("header", k + 1, "non-comment line in header"))
                continue
            b = cmt_body(L[k])
            if b == "":
                if segs[-1]:
                    segs.append([])
            else:
                segs[-1].append((k, b))
        segs = [s for s in segs if s]
        if len(segs) != 2:
            issues.append(("header", j, "header has %d segments, want 2" % len(segs)))
        else:
            en = [b for _, b in segs[0]]
            zh = [b for _, b in segs[1]]
            if any(CJK.search(x) for x in en):
                issues.append(("header", segs[0][0][0] + 1, "Chinese inside English segment"))
            if not any(CJK.search(x) for x in zh):
                issues.append(("header", segs[1][0][0] + 1, "Chinese segment has no Chinese"))
            if not en[0][:1].isupper():
                issues.append(("header", segs[0][0][0] + 1, "English segment not capitalised"))
        if j + 1 < len(L) and L[j + 1].strip() != "":
            issues.append(("header", j + 2, "no blank line after header"))
        if any(l.strip().startswith("-- The Agda standard library") for l in L[:j]):
            issues.append(("header", 1, "standard-library header in a local module"))

    # ---- B. 章节标题
    titles = [k for k in range(j + 1 if j else 1, len(L)) if DASH.match(L[k].strip())]
    titleblock = set()
    for t in titles:
        nxt = L[t + 1].strip() if t + 1 < len(L) else ""
        if DASH.match(nxt):
            issues.append(("title", t + 2, "double rule under a title"))
        k = t + 1
        while k < len(L) and L[k].strip() == "":
            k += 1
        blk = []
        while k < len(L) and is_cmt(L[k]):
            blk.append((k, cmt_body(L[k])))
            k += 1
        titleblock.update(range(t + 1, k))
        if k < len(L) and L[k].strip() != "":
            issues.append(("title", k + 1, "no blank line after title block"))
        segs = [[]]
        for ln, b in blk:
            if b == "":
                if segs[-1]:
                    segs.append([])
            else:
                segs[-1].append((ln, b))
        segs = [s for s in segs if s]
        if len(segs) == 2:
            if not any(CJK.search(b) for _, b in segs[1]):
                issues.append(("title", segs[1][0][0] + 1, "title Chinese segment has no Chinese"))
            if any(CJK.search(b) for _, b in segs[0]):
                issues.append(("title", segs[0][0][0] + 1, "Chinese inside title English segment"))
        elif len(segs) == 1 and blk and not any(CJK.search(b) for _, b in blk):
            issues.append(("title", t + 1, "title has English only"))
        r["titles"] = r.get("titles", 0) + 1

    # ---- C. 注释段
    skip = set()
    if j:
        skip.update(range(0, j + 1))
    skip |= titleblock
    paras = []
    k = 0
    while k < len(L):
        if k in skip or not is_cmt(L[k]):
            k += 1
            continue
        blk = []
        while k < len(L) and is_cmt(L[k]) and k not in skip:
            blk.append((k, cmt_body(L[k])))
            k += 1
        segs = [[]]
        for ln, b in blk:
            if b == "":
                if segs[-1]:
                    segs.append([])
            else:
                segs[-1].append((ln, b))
        paras.extend([s for s in segs if s])
    r["paras"] = len(paras)
    for idx, s in enumerate(paras):
        has = any(CJK.search(b) for _, b in s)
        if has and idx % 2 == 0:
            issues.append(("cmt", s[0][0] + 1, "Chinese segment at an even position"))
        if (not has) and idx % 2 == 1:
            issues.append(("cmt", s[0][0] + 1, "English segment at an odd position"))
        last = s[-1][1]
        if has:
            if not last.endswith("。"):
                issues.append(("cmt", s[-1][0] + 1, "Chinese paragraph lacks a full stop"))
        else:
            if not last.endswith("."):
                issues.append(("cmt", s[-1][0] + 1, "English paragraph lacks a period"))
            elif not s[0][1][:1].isupper():
                issues.append(("cmt", s[0][0] + 1, "English paragraph not capitalised"))

    # ---- D. 定义间空行
    for k in range(1, len(L)):
        if not DEFHEAD.match(L[k]) or k in skip:
            continue
        s = L[k]
        if s.startswith(("open import", "import", "module", "{-#", "open ")):
            continue
        p = k - 1
        if p < 0 or L[p].strip() == "" or is_cmt(L[p]) or L[p].strip().endswith(("where", "=", "→", "|")):
            continue
        if L[p].startswith((" ", "\t")):
            continue
        name = re.match(r"^([A-Za-z][A-Za-z0-9'\-]*)", s).group(1)
        if re.match(r"^" + re.escape(name) + r"\s*:", L[p]):
            continue
        pname = re.match(r"^([A-Za-z][A-Za-z0-9'\-]*)", L[p])
        if pname and pname.group(1) == name:
            continue
        issues.append(("blank", k + 1, "no blank line between definitions"))

    # ---- E. 导入分组与顺序
    mod = next((k for k, l in enumerate(L) if l.startswith("module ")), None)
    if mod is not None:
        k = mod + 1
        stmts = []
        cur = None
        while k < len(L):
            l = L[k]
            s = l.strip()
            if s == "":
                if cur:
                    stmts.append(cur)
                    cur = None
                k += 1
                continue
            if s.startswith(("open import ", "import ")):
                if cur:
                    stmts.append(cur)
                cur = [(k, s)]
                k += 1
                continue
            if cur and l.startswith("  "):
                cur[-1] = (cur[-1][0], cur[-1][1] + " " + s)
                k += 1
                continue
            break
        if cur:
            stmts.append(cur)
        names = []
        for st in stmts:
            m = re.match(r"(?:open\s+)?import\s+([^\s]+)", st[0][1])
            if m:
                names.append((st[0][0], m.group(1)))
        r["imports"] = len(names)
        std = [(ln, n) for ln, n in names if n.split(".")[0] in STDLIB]
        own = [(ln, n) for ln, n in names if n.split(".")[0] not in STDLIB]
        for grp, tag in ((std, "stdlib"), (own, "local")):
            ks = [n for _, n in grp]
            for a, b in zip(ks, ks[1:]):
                if a > b:
                    issues.append(("imp", grp[0][0] + 1, "%s order: %s > %s" % (tag, a, b)))
            if ks != sorted(ks) and ks == sorted(ks, reverse=True):
                issues.append(("imp", grp[0][0] + 1, "%s block is fully reversed" % tag))
        if std and own:
            laststd = max(ln for ln, _ in std)
            firstown = min(ln for ln, _ in own)
            if laststd < firstown:
                if L[laststd + 1].strip() != "":
                    issues.append(("imp", laststd + 2, "no blank line between stdlib and local imports"))
            else:
                if not any(L[ln].strip() == "" for ln in range(firstown, laststd + 1)):
                    issues.append(("imp", firstown + 1, "no blank line between stdlib and local imports"))
        for ln, n in names:
            if n.count(".") == 0:
                continue

    # ---- F. 嵌套 where / let
    def indent_of(l):
        return len(l) - len(l.lstrip(" "))

    for k, l in enumerate(L):
        if re.search(r"(^|\s)where\s*$", l.strip()):
            ind = indent_of(l)
            for kk in range(k + 1, len(L)):
                if L[kk].strip() == "":
                    continue
                if indent_of(L[kk]) <= ind:
                    break
                if re.search(r"(^|\s)where\s*$", L[kk].strip()) and indent_of(L[kk]) > ind:
                    issues.append(("nest", kk + 1, "nested where (outer :%d)" % (k + 1)))
                    break
    for k, l in enumerate(L):
        if re.search(r"\blet\s*$", l.strip()) or re.search(r"\blet\s+\S", l.strip()):
            ind = indent_of(l)
            for kk in range(k + 1, len(L)):
                if L[kk].strip() == "":
                    continue
                if re.search(r"(^|\s)in(\s|$)", L[kk].strip()) and indent_of(L[kk]) <= ind:
                    break
                if re.search(r"\blet\s*$", L[kk].strip()) and indent_of(L[kk]) > ind:
                    issues.append(("nest", kk + 1, "nested let (outer :%d)" % (k + 1)))
                    break

    # ---- G. 每条定义的双语注释
    seen = set()
    for k in range(1, len(L)):
        s = L[k]
        if not s or s[0] in " \t-" or is_cmt(s):
            continue
        if s.split(" ")[0] in ("module", "import", "open", "private", "infix", "infixl",
                               "infixr", "syntax", "macro"):
            continue
        m = re.match(r"^([A-Za-z][A-Za-z0-9'\-]*)", s)
        if not m:
            continue
        name = m.group(1)
        if name in seen:
            continue
        prev = k - 1
        while prev >= 0 and L[prev].strip() == "":
            prev -= 1
        if prev < 0:
            continue
        if DASH.match(L[prev].strip()):
            seen.add(name)
            continue
        if is_cmt(L[prev]):
            blk = []
            q = prev
            while q >= 0 and is_cmt(L[q]):
                blk.append(cmt_body(L[q]))
                q -= 1
            has_en = any(b and not CJK.search(b) for b in blk)
            has_zh = any(CJK.search(b) for b in blk)
            seen.add(name)
            if not (has_en and has_zh):
                issues.append(("decl", k + 1, "definition lacks a bilingual comment: %s" % name))
            continue
        if L[prev].rstrip().endswith(("→", "=", "|", "where", "then", "else")):
            continue
        seen.add(name)
        issues.append(("decl", k + 1, "definition has no comment: %s" % name))

    # ---- H. 回避项计数
    body = "\n".join(l for l in L if not is_cmt(l) and not DASH.match(l.strip()))
    r["subst"] = len(re.findall(r"(?<![\w'])(subst|with|rewrite)(?![\w'])", body))
    r["issues"] = issues
    return r


def main(argv):
    if not argv:
        print("usage: agda_style_audit.py <files...> | --all")
        return 2
    if argv[0] == "--all":
        files = []
        for d, _, fs in os.walk(os.path.join(ROOT, "src")):
            for f in fs:
                if f.endswith(".agda"):
                    files.append(os.path.join(d, f))
        files.sort()
    else:
        files = argv
    tot = {}
    for f in files:
        r = audit(f)
        rel = os.path.relpath(f, os.path.join(ROOT, "src")) if f.startswith(ROOT) else f
        print("%-52s lines %5d  titles %2d  paras %3d  imp %2d  avoid %3d  issues %3d"
              % (rel, len(lines_of(f)), r.get("titles", 0), r.get("paras", 0),
                 r.get("imports", 0), r.get("subst", 0), len(r["issues"])))
        for cat, ln, msg in r["issues"]:
            print("      [%s] :%d %s" % (cat, ln, msg))
            tot[cat] = tot.get(cat, 0) + 1
    print("TOTAL issues by kind:", json.dumps(tot, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
