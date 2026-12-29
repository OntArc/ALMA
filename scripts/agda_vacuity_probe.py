#!/usr/bin/env python3
"""Layer-2 vacuity probe for the ALMA Agda tree.

为什么要有第 2 层 / Why a second layer
-------------------------------------
第 1 层（`scripts/agda_vacuity.py`）只认「量级函数对字面常数」，别名转述、
自定义谓词的可居住性、一般复杂谓词的联合矛盾都查不到。本脚本把这些候选
落成可编译的**否定性命题**，由 Agda 判定。

关键口径（否则门禁是空的）/ The soundness rule
----------------------------------------------
命题 `(params) → P₁ → … → Pₙ → ⊥` 本身**总是**能通过类型检查——类型检查
只验形式，不验可居住性。因此本脚本把「探针通过」定义为：
    生成文件里**没有 goal**（证明体不含 `{! … !}`／`?`，输出不含
    `Goals:`／`UnsolvedInteractionMetas`／`Unsolved metas`），且 agda 返回 RC=0。
此时文件里存在一个真正的证明项，才 sound 地确认前提联合不可居住。
反之 RC≠0（含 RC=42 有 goal、超时、缺名字）一律记「待判」，不得记「成立」。

生成方式 / How the probe is built
---------------------------------
探针 = 目标模块**目标声明之前的前导文本**（原样复制，故作用域与选项完全
一致）+ 待证命题；结论用库的 `⊥`，前导文本未导入时补一条
`open import Data.Empty using (⊥)`（不用本地空类型，否则 `⊥ !=< ⊥probe`）。
「没有 goal」的判据见 `body_hole` / `has_hole`：`{! … !}`、`?`、
`Goals:`、`UnsolvedInteractionMetas`、`Unsolved metas` 任一命中即记待判，
只有 RC=0 且以上全无、且证明体已填，才记 proved。前导文本止于目标声明之前，
故探针不可能引用被测定理自身（杜绝循环）。本脚本不含任何自动证明：证明
项由人/agent 填入 `--body`，这正是「把组合型否定性证明落成定理」的入口。

用法 / Usage
------------
    python3 scripts/agda_vacuity_probe.py list  [--root src]
    python3 scripts/agda_vacuity_probe.py gen   --decl Mod.Name:decl [--body "<term>"]
    python3 scripts/agda_vacuity_probe.py gen   --from-vac <vac.json> --only v3
    python3 scripts/agda_vacuity_probe.py run   <probe.agda ...>

缓存 / Cache
------------
`run` 把判定写入 `--cache`（缺省 $VACUITY_CACHE，否则 `~/.vacuity_cache.json`），键为
「模块 + 声明 + 前导文本 + 前提文本 + 证明项」的 sha1，避免重复编译。
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agda_vacuity as vac  # noqa: E402

PROBE_DIR = (os.environ.get('VACUITY_PROBE_DIR')
             or os.path.join(os.path.expanduser('~'), '.vacuity_probe'))  # 仓外，避免污染 git 工作区
DEFAULT_CACHE = (os.environ.get('VACUITY_CACHE')
                 or os.path.join(os.path.expanduser('~'), '.vacuity_cache.json'))
DEFAULT_AGDA = os.environ.get('AGDA') or 'agda'   # 可执行名，由 --agda 覆盖
MODULE_LINE = re.compile(r'^module\s+\S+\s+where\s*$')
OPTIONS_LINE = re.compile(r'^\{-#\s*OPTIONS\b.*#-\}\s*$')


def module_of(root, path):
    rel = os.path.relpath(path, root)
    return rel[:-5].replace(os.sep, '.')


def index_modules(root):
    """basename -> [module] 映射，供 --from-vac（JSON 只存文件名）使用。"""
    idx = {}
    for dirpath, _, files in os.walk(root):
        for fn in sorted(files):
            if fn.endswith('.agda'):
                p = os.path.join(dirpath, fn)
                idx.setdefault(fn, []).append(module_of(root, p))
    return idx


def locate(root, module, decl):
    """返回 (文件路径, 目标声明行号(1 基), 前导文本行列表, 声明名)。"""
    path = os.path.join(root, module.replace('.', os.sep) + '.agda')
    if not os.path.exists(path):
        raise SystemExit('no such module file: %s' % path)
    lines = open(path, encoding='utf-8').read().split('\n')
    for i, ln in enumerate(lines):
        m = vac.SIG.match(ln)
        if m and m.group(1) == decl and not ln.lstrip().startswith('--'):
            return path, i + 1, lines[:i], decl
    raise SystemExit('declaration %s not found in %s' % (decl, module))


def signature_text(lines, start_idx):
    """拼接目标声明的签名块，丢掉块内注释行，避免行注释吞掉后文。"""
    buf, j = [lines[start_idx]], start_idx + 1
    while j < len(lines):
        ln = lines[j]
        if ln and not ln[0].isspace() and not ln.lstrip().startswith('--'):
            break
        if not ln.lstrip().startswith('--'):
            buf.append(ln)
        j += 1
    return ' '.join(buf)


def premise_segments(raw):
    """按顶层 → 分段，返回前提段列表（与第 1 层同一口径，含结论脊停手）。"""
    text = raw.replace('->', '→')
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
        if t.startswith(vac.KEYWORD_HEADS):
            break
    return [t for t in prem if t]


def preamble_has_bottom(preamble):
    """前导文本（去掉注释后）是否已有库的 ⊥ / is the library ⊥ already in scope?"""
    # `⊥-elim` 里也含 ⊥，但它绑定的是消去子，不是空类型本身。
    # `⊥-elim` also contains ⊥, but that name is the eliminator, not the empty type.
    return bool(re.search(r'(?<![\w\-])⊥(?![\w\-])', strip_comments('\n'.join(preamble))))


def strip_comments(text):
    """去掉行注释与块注释；注释里的记号不是作用域内名字。

    Strip line/block comments: a token inside a comment is not in scope.
    """
    text = re.sub(r'\{-.*?-\}', ' ', text, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', text)


def build_probe(root, module, decl, body=None, probe_dir=None):
    """构造探针；probe_dir 缺省时用模块级 PROBE_DIR（可由 --probe-dir 覆盖）。"""
    probe_dir = probe_dir or PROBE_DIR
    path, line, preamble, name = locate(root, module, decl)
    sig = signature_text(open(path, encoding='utf-8').read().split('\n'), line - 1)
    raw = strip_comments(sig.split(':', 1)[1] if ':' in sig else '')
    segs = premise_segments(raw)
    prem = ' → '.join(segs)
    if not prem.strip():
        raise SystemExit('%s:%s has no premises to probe' % (module, decl))
    digest = hashlib.sha1(('%s|%s|%s|%s|%s' % (module, decl, ''.join(preamble), prem, body)).encode('utf-8')).hexdigest()[:10]
    probe_module = 'VacuityProbe.H%s' % digest
    parts = []
    for ln in preamble:
        if MODULE_LINE.match(ln.strip()) and ln and not ln[0].isspace():
            parts.append('module %s where' % probe_module)
            # 结论固定用库的 ⊥；前导文本未导入时补一条最小导入。
            # Conclusion always uses the library ⊥; import it if the preamble does not.
            if not preamble_has_bottom(preamble):
                parts.append('open import Data.Empty using (⊥)')
        else:
            parts.append(ln)
    text = '\n'.join(parts).rstrip('\n')
    text += '\n\n------------------------------------------------------------------------\n'
    text += '-- 候选命题：前提联合是否不可居住 / candidate: are the premises jointly uninhabitable?\n'
    text += 'probe : %s → ⊥\n' % prem.strip()
    text += 'probe = %s\n' % (body if body else '{!!}')
    outdir = os.path.join(probe_dir, 'VacuityProbe')
    os.makedirs(outdir, exist_ok=True)
    outpath = os.path.join(outdir, 'H%s.agda' % digest)
    open(outpath, 'w', encoding='utf-8').write(text)
    return {'module': module, 'decl': decl, 'path': outpath, 'probe_module': probe_module,
            'premises': prem.strip(), 'body': body, 'has_hole': body_hole(body), 'text': text}


def body_hole(body):
    """证明项文本本身是否含未填的坑（`{! … !}`、`?`、空格）。

    只看 `{!!}` 会漏 `{! x !}` 与 `?`，两者都会让 agda 报「未解」，但若误判为
    已填而 RC 又为 0，就会把待判冒充 proved。
    """
    if body is None:
        return True
    if not body.strip():
        return True
    # 单独出现的 `?` 才是坑；`_≤?_` 这类判定子里的 `?` 是合法记号，不误报。
    # A standalone `?` is a hole; the `?` inside `_≤?_` is legitimate.
    return bool(re.search(r'\{!|(?<![\w≤<>≡!′])[?](?![\w′])', body))


def has_hole(out):
    """agda 输出里是否残留 goal / 未解 meta（任一命中即视为未填）。"""
    markers = ('{!', 'Goals:', 'UnsolvedInteractionMetas', 'Unsolved metas')
    return any(mk in out for mk in markers)


def compile_probe(probe, root, agda=None, probe_dir=None, timeout=900):
    """编译一条探针。agda 为可执行名/路径，缺省用 DEFAULT_AGDA；不改动 PATH。"""
    agda = agda or DEFAULT_AGDA
    probe_dir = probe_dir or PROBE_DIR
    cmd = [agda, '-i', root, '-i', probe_dir, probe['path']]
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        rc, err = p.returncode, (p.stdout + p.stderr)
    except subprocess.TimeoutExpired:
        return 'timeout', 'exceeded %d s' % timeout
    goals = has_hole(err)
    if rc == 0 and not goals and not probe['has_hole']:
        return 'proved', 'premises uninhabitable (no goals, RC=0)'
    first = ''
    code = ''
    for ln in err.split('\n'):
        if 'error:' in ln:
            first = ln.strip()
            m = re.search(r'\[([A-Za-z]+)\]', first)
            code = m.group(1) if m else ''
            break
    # 只有「坑未填」才是待判；其他 error 一律是生成器/作用域问题，必须暴露。
    # Only an unsolved hole means 待判; any other error is a generator/scope defect.
    if code and code != 'UnsolvedInteractionMetas':
        return 'error', first[:240]
    if probe['has_hole'] or goals or code == 'UnsolvedInteractionMetas':
        return 'goal', '命题形式合法，证明未填（待判）'
    tail = ' | '.join(x.strip() for x in err.strip().split('\n') if x.strip())[:300]
    return 'pending', 'RC=%d: %s' % (rc, tail)


def load_cache(path):
    return json.load(open(path, encoding='utf-8')) if os.path.exists(path) else {}


def key_of(probe):
    # 键含前导文本（build_probe 的 digest 同口径），仅改前提集合不会命中旧判定。
    # The key covers the preamble text as well, matching build_probe's digest.
    return hashlib.sha1(('%s|%s|%s|%s|%s' % (probe['module'], probe['decl'],
                                             probe['premises'], probe['body'],
                                             probe.get('text', ''))).encode('utf-8')).hexdigest()


def cmd_list(args):
    root = args.root
    total = 0
    for mod, line, name, text in vac.declarations(root):
        raw = text.split(':', 1)[1] if ':' in text else ''
        prem, _ = vac.split_top(raw)
        if not prem.strip():
            continue
        total += 1
        print('%-40s %-32s %s' % (mod, name, prem.strip()[:110]))
    print('DECLS_WITH_PREMISES=%d' % total, file=sys.stderr)


def cmd_gen(args):
    root = args.root
    probes = []
    if args.decl:
        module, _, decl = args.decl.partition(':')
        probes.append(build_probe(root, module, decl, args.body, probe_dir=args.probe_dir))
    else:
        data = json.load(open(args.from_vac, encoding='utf-8'))
        idx = index_modules(root)
        bucket = {'v3': 'v3_zero_consumer_advisory', 'v2': 'v2_magnitude_floor',
                  'v1': 'v1_joint_contradiction'}[args.only]
        for item in data.get(bucket, []):
            mods = idx.get(item['file'], [])
            if len(mods) != 1:
                print('skip %s:%s (ambiguous module)' % (item['file'], item['decl']), file=sys.stderr)
                continue
            probes.append(build_probe(root, mods[0], item['decl'], None, probe_dir=args.probe_dir))
    for p in probes:
        print('PROBE %s  %s:%s' % (p['path'], p['module'], p['decl']))
        print('  premises: %s' % p['premises'][:160])
    return probes


def cmd_run(args):
    cache = load_cache(args.cache)
    ok = True
    for path in args.paths:
        probe = {'path': path, 'module': '', 'decl': '', 'premises': '', 'body': None,
                 'has_hole': True, 'text': ''}
        text = open(path, encoding='utf-8').read()
        probe['text'] = text
        # 前提可跨行，故用 [\s\S] 而非 '.'
        # Premises may span lines, so match with [\s\S] rather than '.'.
        m = re.search(r'^probe : ([\s\S]*?) → ⊥\s*$', text, re.M)
        probe['premises'] = (m.group(1) if m else '').strip()
        probe['decl'] = os.path.basename(path)
        # 证明体取 `probe = ` 之后到文件末尾（体可跨行，可带尾注释）。
        # The body is everything after `probe = ` (may span lines, may carry comments).
        bm = re.search(r'^probe = ([\s\S]*)$', text, re.M)
        raw_body = bm.group(1) if bm else None
        probe['has_hole'] = body_hole(raw_body)
        probe['body'] = raw_body if bm else None
        k = key_of(probe)
        if k in cache and not args.force:
            verdict, why = cache[k]['verdict'], cache[k]['why'] + ' (cached)'
        else:
            verdict, why = compile_probe(probe, args.root, agda=args.agda,
                                          probe_dir=args.probe_dir)
            cache[k] = {'verdict': verdict, 'why': why, 'file': os.path.basename(path),
                        'premises': probe['premises'][:200]}
            json.dump(cache, open(args.cache, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
        print('%-10s %-40s %s' % (verdict, os.path.basename(path), why))
        ok = ok and verdict == 'proved'
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=('list', 'gen', 'run'))
    ap.add_argument('paths', nargs='*')
    ap.add_argument('--root', default='src')
    ap.add_argument('--decl', default=None, help='Mod.Name:decl')
    ap.add_argument('--body', default=None, help='proof term for the probe')
    ap.add_argument('--from-vac', dest='from_vac', default=None)
    ap.add_argument('--only', default='v3', choices=('v1', 'v2', 'v3'))
    ap.add_argument('--cache', default=DEFAULT_CACHE)
    ap.add_argument('--probe-dir', dest='probe_dir', default=PROBE_DIR,
                    help='探针落盘目录（缺省 $VACUITY_PROBE_DIR 或 ~/.vacuity_probe）')
    ap.add_argument('--agda', default=DEFAULT_AGDA,
                    help='agda 可执行名或绝对路径（缺省 $AGDA 或 agda）')
    ap.add_argument('--force', action='store_true')
    args = ap.parse_args()
    if args.cmd == 'list':
        cmd_list(args)
        return 0
    if args.cmd == 'gen':
        cmd_gen(args)
        return 0
    args.paths = args.paths or []
    return cmd_run(args)


if __name__ == '__main__':
    sys.exit(main())
