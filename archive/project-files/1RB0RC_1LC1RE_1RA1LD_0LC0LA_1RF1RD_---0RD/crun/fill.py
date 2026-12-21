import sys, math
tmpl, log, out = sys.argv[1:4]
def sci(x):
    e = int(math.floor(math.log10(x))); m = x / 10**e
    if round(m, 1) >= 10: m /= 10; e += 1
    return f"{m:.1f}·10^{e}"
checks, close = [], []
for l in open(log):
    p = l.split()
    if not p: continue
    if p[0] in ('at', 'END'): checks.append((int(p[1]), int(p[2]), int(p[3]), p[4], int(p[5]), int(p[6]), int(p[7])))
    if p[0] == 'close': close.append((int(p[2]), p[3], int(p[5])))
P, F, S = checks[-1][:3]
pick, seen = [], set()
for c in checks:
    k = c[0] // 10**10
    if (k in (1, 10, 100) or (k >= 1000 and k % 1000 == 0) or (k > 100 and k % 100 == 0 and k < 1000)) and c[0] % 10**10 < 10**9 and k not in seen:
        seen.add(k); pick.append(c)
if pick[-1] != checks[-1]: pick.append(checks[-1])
tab = '| passes | frames | machine steps | zigzag start |\n|---|---|---|---|\n' + '\n'.join(
    f"| {p:,} | {f:,} | {sci(s)} | {t}({a:,}, {j:,}, {r:,}) |" for p, f, s, t, a, j, r in pick)
newc = [c for c in close if c[0] > 180000000000 and abs(c[2]) <= 2]
cl = '.' if not newc else '; after 1.8·10^11 passes: ' + ', '.join(f"{c[1]} at pass {c[0]:,} (d = {c[2]:+d})" for c in newc) + '.'
s = open(tmpl).read().replace('{RUNTABLE}', tab).replace('{RUNP}', f'{P:,}').replace('{RUNS}', sci(S)).replace('{RUNCLOSE}', cl)
open(out, 'w').write(s)
print(P, sci(S), len(pick), cl)
