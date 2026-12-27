"""Shape of the round words of 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD (27 December 2026).

For rounds 10..N-1 (exact, via rounds.py) check and report:
  * blocks: every word w_k splits into blocks 1+0* of five kinds only, x=10 y=100 u=110 v=1100 z=1000,
    with 19 allowed neighbour pairs (never vu vv vz zu zv zz) and never the triples uxu uxv uxz vyu vyv vyz zyu zyv zyz;
  * end: the word ends in the single cell 1, and the round's call reaches it: the number of calls that arrive there.

  * random: random words of that grammar ending in 1, given 1..3000 calls; when the calls reach the end cell, is the
    output again in the grammar, and does any call halt?

Usage: python3 shape.py 1500 | python3 shape.py random 20000
"""
import re, sys, collections
import rounds as R

BL = {'10': 'x', '100': 'y', '110': 'u', '1100': 'v', '1000': 'z'}
PAIRS = set('xx xy yx yy xu vx uy yu uu zx xv uv yv yz zy vy uz xz ux'.split())
NOTRI = set('uxu uxv uxz vyu vyv vyz zyu zyv zyz'.split())

arrivals = [0]
_direct = R.direct_call
def counted(w, maxsteps=10**9):
    arrivals[0] += 1
    return _direct(w, maxsteps)
R.direct_call = counted

def main(n):
    bad = 0; ends = collections.Counter()
    for k, t, w in R.rounds(n):
        got = arrivals[0]; arrivals[0] = 0      # calls that reached the end in the round that made w_k
        if k < 10: continue
        ends[got] += 1
        ps = re.findall(r'1+0*', w)
        if ps[-1] != '1' or any(p not in BL for p in ps[:-1]): bad += 1; print('blocks fail', k); continue
        s = ''.join(BL[p] for p in ps[:-1])
        if any(s[i:i+2] not in PAIRS for i in range(len(s) - 1)) or any(s[i:i+3] in NOTRI for i in range(len(s) - 2)):
            bad += 1; print('grammar fail', k)
    print('rounds 10..%d: %d failures; calls arriving at the end cell: %d..%d' % (n - 1, bad, min(ends), max(ends)))

def ok(w):
    ps = re.findall(r'1+0*', w)
    if not ps or ps[-1] != '1' or any(p not in BL for p in ps[:-1]): return False
    s = ''.join(BL[p] for p in ps[:-1])
    return all(s[i:i+2] in PAIRS for i in range(len(s) - 1)) and not any(s[i:i+3] in NOTRI for i in range(len(s) - 2))

def rand(n, seed=1):
    import random
    random.seed(seed); inv = {v: k for k, v in BL.items()}; succ = collections.defaultdict(list)
    for p in PAIRS: succ[p[0]].append(p[1])
    stat = collections.Counter()
    for _ in range(n):
        s = 'x'
        while len(s) < 40:
            c = random.choice(succ[s[-1]])
            if s[-2:] + c not in NOTRI: s += c
        w = ''.join(inv[c] for c in s) + '1'; arrivals[0] = 0
        try: v = R.calls(w, random.randint(1, 3000)).rstrip('0')
        except RuntimeError: stat['halt'] += 1; continue
        stat[('reaches end' if arrivals[0] else 'dies inside', 'grammar kept' if ok(v) else 'grammar broken')] += 1
    print(dict(stat))

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'random': rand(int(sys.argv[2]))
    else: main(int(sys.argv[1]) if len(sys.argv) > 1 else 1500)
