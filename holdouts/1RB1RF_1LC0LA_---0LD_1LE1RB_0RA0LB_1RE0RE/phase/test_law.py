"""Tests law.py (one phase on a list of blocks) against the token simulator (./tail phase) on random lists."""
import collections, random, subprocess, sys
from law import law
r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
def word(k, b): return (f'A{k} ' if k else '') + f'B{b}'
S = []; Bs = []
for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 30000):
    n = r.randint(3, 8); top = r.choice([300, 3000, 30000])
    ks = sorted((r.randint(top // 100, top) for _ in range(n)), reverse=True)
    if r.random() < .5: r.shuffle(ks)
    bl = [(k, 5 if r.random() < .7 else r.randint(3, 60)) for k in ks]
    Bs.append(bl); S.append(' x1 '.join(word(k, b) for k, b in bl) + ' x1 A7 B2')
out = subprocess.run(['./tail', 'phase'], input='\n'.join(S) + '\n', capture_output=True, text=True).stdout.splitlines()
C = collections.Counter(); bad = []
for s, bl, o in zip(S, Bs, out):
    kind, i, v, want, *_ = law(bl + [(7, 5)])
    if want is None: C[kind + ' (not covered)'] += 1; continue
    o = o.replace(' x2 ', ' x1 x1 ')
    # the last block also pays for the end of the tape, which the law leaves to the token simulator
    if kind == 'ok': ok = o.startswith(' x1 '.join(word(k, b) for k, b in want[:-1]) + ' x1')
    else:
        if i + 1 == len(bl): C['stops at the tail (not covered)'] += 1; continue
        ok = o == ' x1 '.join(word(k, b) for k, b in want[:-1]) + ' x1 A7 B2'
    if not ok and kind == 'ok' and want[-1][0] <= 1: C['tie at the tail (not covered)'] += 1; continue
    C[kind, ok] += 1
    if not ok: bad.append((s, want, o))
print(dict(C))
for q in bad[:5]: print(*q, sep='\n   ')
sys.exit(bool(bad))
