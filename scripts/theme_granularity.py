"""Theme granularity audit for the Real subtree.

Reports, for src/Real, the two agreed metrics:
  A' = files with at most 3 top-level declarations (0-decl structural files included)
  B' = files with exactly 1 declaration, or at most 3 declarations within 150 lines
and, for every B' file, whether any other module imports it (consumer count).
"""
import os, re, sys

ROOT = os.path.join('src', 'Real')
SRC = 'src'
PAT = re.compile(r'^[^\s\-{][^:]*?\s:\s')
STRUCT = re.compile(r'^(record|data|module|open|private|instance|field|constructor)\b')


def walk(root):
    for dp, _, fs in os.walk(root):
        for f in fs:
            if f.endswith('.agda'):
                yield os.path.join(dp, f)


files = sorted(walk(ROOT))
decls_of = {}
lines_of = {}
for p in files:
    txt = open(p, encoding='utf-8').read().splitlines()
    lines_of[p] = len(txt)
    decls_of[p] = [ln for ln in txt if PAT.match(ln) and not STRUCT.match(ln)]

A = [p for p in files if len(decls_of[p]) <= 3]
B = [p for p in files if 1 <= len(decls_of[p]) <= 3 and (len(decls_of[p]) == 1 or lines_of[p] <= 150)]

modname = {}
for p in walk(SRC):
    txt = open(p, encoding='utf-8').read()
    m = re.search(r'^module\s+([\w\.]+)\s+where', txt, re.M)
    if m:
        modname[p] = m.group(1)

consumers = {p: 0 for p in files}
for p, mod in modname.items():
    txt = open(p, encoding='utf-8').read()
    for q in files:
        if q == p or q not in modname:
            continue
        if re.search(r'^open import\s+' + re.escape(modname[q]) + r'\b', txt, re.M) or \
           re.search(r'^import\s+' + re.escape(modname[q]) + r'\b', txt, re.M):
            consumers[q] += 1

print('Real files      :', len(files))
print("A' (decls <= 3) :", len(A))
print("B' (1 decl, or <=3 and <=150 lines):", len(B))
free = [p for p in B if consumers[p] == 0]
print("B' with no consumer:", len(free))
print('--- B\' list (lines, decls, consumers, path, decls)')
for p in sorted(B, key=lambda q: lines_of[q]):
    print('%4d %2d %2d  %-58s %s' % (lines_of[p], len(decls_of[p]), consumers[p],
                                     p.replace('\\', '/'), ','.join(
                                         d.split(':')[0].strip() for d in decls_of[p][:3])))
