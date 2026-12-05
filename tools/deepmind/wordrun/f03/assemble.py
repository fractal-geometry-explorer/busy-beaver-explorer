#!/usr/bin/env python3
"""Build one Lean file proving IsHalt A <-> IsHalt B for two machines whose PR 61 proof files share
all definitions. A's file is copied whole; from B's file only the declarations that depend (by name,
transitively) on B's machine are kept, renamed with suffix _B, and they reuse A's definitions."""
import re, sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..'))
from extract import strip_block_comments, head_kind

A, B, OUT, FINAL = sys.argv[1:5]
srcA = open(A).read()
srcB = open(B).read()
nsA = re.search(r'^namespace (\S+)', srcA, re.M).group(1)
nsB = re.search(r'^namespace (\S+)', srcB, re.M).group(1)

def chunks_keep(src):
    src = strip_block_comments(src)
    lines = src.split('\n')
    res, cur, inmut = [], [], False
    for l in lines:
        if inmut:
            cur.append(l)
            if l.strip() == 'end' and not l[:1].isspace(): inmut = False
            continue
        if l.strip() == 'mutual':
            if cur: res.append(cur)
            cur = [l]; inmut = True; continue
        if l and not l[0].isspace() and not l.startswith(('|', ')', 'termination_by', 'decreasing_by', 'where', '--')):
            if cur: res.append(cur)
            cur = [l]
        else:
            cur.append(l)
    if cur: res.append(cur)
    return res

# B: portion after its namespace line
bodyB = srcB.split('namespace ' + nsB, 1)[1]
bodyB = bodyB.rsplit('end ' + nsB, 1)[0]
ch = chunks_keep(bodyB)
DECL = ('def', 'abbrev', 'theorem', 'lemma', 'inductive', 'structure', 'instance', 'mutual')
items = []
for c in ch:
    kind, rest = head_kind(c[0])
    text = '\n'.join(c)
    names = []
    if kind == 'mutual':
        for l in c[1:]:
            k2, r2 = head_kind(l)
            if k2 in DECL and l[:1].isalpha():
                names.append(r2[len(k2):].split()[0])
    elif kind in DECL and kind != 'instance':
        names = [rest[len(kind):].split()[0]]
    items.append(dict(kind=kind, names=names, text=text))

def mentions(text, n):
    return re.search(r'(?<![\w.\'])' + re.escape(n) + r'(?![\w\'])', text) is not None

seeds = {'target_tm', 'target', 'machine'}
keep = set()
changed = True
while changed:
    changed = False
    for it in items:
        if it['kind'] not in DECL or any(n in keep for n in it['names']): continue
        if any(n in seeds for n in it['names']) or any(mentions(it['text'], n) for n in seeds | keep):
            keep.update(it['names']); changed = True
# drop the final goal theorem (it would duplicate A's statement shape; not needed)
keep.discard('is_word_run_cryptid')
out = []
for it in items:
    if it['kind'] in DECL:
        if not any(n in keep for n in it['names']): continue
        t = it['text']
        for n in sorted(keep, key=len, reverse=True):
            t = re.sub(r'(?<![\w.\'])' + re.escape(n) + r'(?![\w\'])', n + '_B', t)
        out.append(t)
    elif it['kind'] in ('end',) and it['text'].strip() == 'end':
        out.append(it['text'])
    elif it['kind'] in ('module', 'import') or it['text'].startswith(('public import', 'import', '@[expose]')):
        continue
    elif it['kind'] == '' and not it['text'].strip():
        continue
    else:
        out.append(it['text'])   # open, section, variable, local macro, set_option, ...
sys.stderr.write('kept %d B declarations\n' % len(keep))

body = srcA.rstrip()
assert body.endswith('end ' + nsA)
res = body + '\n\nnamespace ' + nsB + '\nopen ' + nsA + '\n' + '\n\n'.join(out) + '\n\n' + open(FINAL).read() + '\nend ' + nsB + '\n'
open(OUT, 'w').write(res)
print(sorted(keep)[:50], len(keep))
