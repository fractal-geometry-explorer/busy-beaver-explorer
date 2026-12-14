# Merging-pair table: for every interior merge saved by merges.cpp (W=1500), run the real phase and the other phase of the
# travel rhythm from the saved tape, follow the 000 the turn leaves, and record the excursion (turn points) and the
# state of the next head that reaches the 000.  Output: one JSON line per (merge, phase).
# usage: python3 mergetable.py MACHINE merges.txt L|R > rows.jsonl
import sys, json, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__))))

from tm import parse
M, f, dirc = sys.argv[1], sys.argv[2], sys.argv[3]
T = parse(M); dr = -1 if dirc == 'L' else 1
def cycle():
    pairs = set()
    for st0 in range(6):
        for off in range(2):
            t = [(i+off) % 2 for i in range(200)]; p = 100; st = st0; seen = []; ok = True
            for k in range(40):
                tr = T[(st, t[p])]
                if tr is None or tr[1] != dr: ok = False; break
                seen.append((st, t[p])); w, d, ns = tr; t[p] = w; p += d; st = ns
            if ok: pairs |= set(seen[20:])
    return pairs
CY = cycle()
def run(t, p, st, maxn=5_000_000):
    t = list(t); n = 0; p0 = p; blk = None; turns = []; lastd = None
    def is000(c): return t[c-1] == 1 and t[c] == 0 and t[c+1] == 0 and t[c+2] == 0 and t[c+3] == 1
    while 2 < p < len(t)-3 and n < maxn:
        tr = T[(st, t[p])]
        if tr is None: return dict(out='HALT_EARLY', turns=turns, n=n)
        w, d, ns = tr
        if lastd is not None and d != lastd: turns.append(p - p0)
        lastd = d
        t[p] = w; p += d; st = ns; n += 1
        if blk is None and abs(p-p0) >= 10:
            cs = [c for c in range(p0-10, p0+10) if is000(c)]
            if not cs: return dict(out='no000', turns=turns, n=n)
            blk = cs[0]
        if blk is not None:
            if not is000(blk): return dict(out='destroyed', turns=turns, n=n, blk=blk-p0)
            if (dr < 0 and d == -1 and p == blk+3) or (dr > 0 and d == 1 and p == blk-1):
                a = 'ABCDEF'[st]; h = False
                for k in range(60):
                    tr = T[(st, t[p])]
                    if tr is None: h = True; break
                    w, d, ns = tr; t[p] = w; p += d; st = ns
                return dict(out='return', state=a, halts=h, turns=turns, n=n, blk=blk-p0)
    return dict(out='out' if n < maxn else 'loop', turns=turns, n=n)
for ln in open(f):
    a = ln.split()
    if len(a) < 4 or a[0] == 'HALT': continue
    n, s, x, w = int(a[0]), a[1], int(a[2]), a[3]; W = len(w)//2
    side = w[W-4-20:W-4] if dr < 0 else w[W+5:W+25]
    if set(side) == {'0'}: continue
    t = [int(c) for c in w]; r = t[W]
    for st in range(6):
        if (st, r) not in CY and 'ABCDEF'[st] != s: continue
        res = run(t, W, st)
        res.update(step=n, pos=x, real=s, phase='ABCDEF'[st], isreal=('ABCDEF'[st] == s), inrhythm=((st, r) in CY))
        # tape as seen from the pair, slow side first: for L the slow side is left of the pair
        if dr < 0:
            fast = w[W:W+400]; slow = w[W-4-200:W-4][::-1]
        else:
            fast = w[W-399:W+1][::-1]; slow = w[W+5:W+205]
        res['fast'] = fast; res['slow'] = slow
        print(json.dumps(res))
