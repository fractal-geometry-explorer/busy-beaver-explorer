"""Far-window closure for the Lean pass with the body in D. Tape (nearest first) = u ++ fw, u all passing (the carry
reaches fw), u's last group g in Dpass. fw (nearest first, at most K groups) is the far window. One carry:
pre = u ++ takeWhile fw, turn at dropWhile fw:
 - stop at fw[i], i>0, or a C-turn at fw[0]: fw' = Rs*(passed fw groups) [+ MRs(last passed, P) for E] ++ turn output
 - E-turn at fw[0] (P = p+1): fw' = [(P, g.1+2/3)] ++ rest, and the (2,1)s of MRs(g,P) go to the body
 - all of fw passes: E with P = 1 at the end: MRs(fw last, 1)
 - overflow (all pass but a leftmost 1.q, q%3=1): record the slot (the group just nearer than it).
fw' longer than K: its nearest groups move to the body and must lie in D. usage: farD.py K SEEDS(far-first lines) [--with33]
With --with33 the deep set also holds 3.3, 2.4 and 3.6 (lean/FarEnd2.lean): `slot_farD.py 3 slot_farD2_seeds.txt --with33`
gives the 14 far shapes of RF2 in slot_farD_K3.txt (kept as slot_RF2.txt)."""
import sys, collections
K = int(sys.argv[1]) if __name__ == '__main__' else 0
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
DP = [(2,2),(2,3),(2,5),(3,5),(4,3)]
if '--with33' in sys.argv:
    D |= {(3,3),(2,4),(3,6)}; DP += [(3,3),(3,6)]
def isPass(g): return g[0] >= 1 and g[1] >= 2 and g[1] % 3 != 1
def Rs(g):
    p, q = g
    return [(2,1)]*(q//3-1)+[(2,p+1)] if q % 3 == 0 else [(2,1)]*(q//3)+[(2,p)]
def MRs(g, P):
    p, q = g
    return [(2,1)]*(q//3-1)+[(P,p+3)] if q % 3 == 0 else [(2,1)]*(q//3)+[(P,p+2)]
def P_(s):
    out = []
    for x in s.split():
        if x.startswith('W'): out += [(2, 2)] * int(x[1:])
        else: out.append(tuple(map(int, x.split('.'))))
    return out
F = lambda w: ' '.join('%d.%d' % g for g in w)
def step(fw, g):
    """fw nearest first; returns (pushed_to_body, new fw) or ('overflow', slot) or ('stuck', None)"""
    i = 0
    while i < len(fw) and isPass(fw[i]): i += 1
    pre, rest = fw[:i], fw[i:]
    if not rest:   # whole tape passes: E with P=1 at the end, pre[-1] is the leftmost
        out = [x for h in pre[:-1] for x in Rs(h)] + MRs(pre[-1], 1)
        return [], out
    p, q = rest[0]
    if p == 1 and q % 3 == 1 and len(rest) == 1: return 'overflow', (pre[-1] if pre else g)
    if p >= 2 and q == 1:
        P = p + 1
        if pre: return [], [x for h in pre[:-1] for x in Rs(h)] + MRs(pre[-1], P) + rest[1:]
        m = MRs(g, P); return m[:-1], [m[-1]] + rest[1:]      # (2,1)s of MRs(g,P) go to the body
    if p >= 2 and q >= 4 and q % 3 == 1:
        return [], [x for h in pre for x in Rs(h)] + [(2,1)]*((q-4)//3) + [(p+1,3)] + rest[1:]
    return 'stuck', None
if __name__ == '__main__':
    seeds = set()
    for l in open(sys.argv[2]):
        if l.strip(): seeds.add(tuple(reversed(P_(l.strip())[:K])))      # far-first -> nearest first
    seen = set(); todo = list(seeds); slots = collections.Counter(); ev = collections.Counter(); par = {s: None for s in seeds}
    while todo:
        fw = todo.pop()
        if fw in seen: continue
        seen.add(fw)
        for g in DP:
            a, b = step(list(fw), g)
            if a == 'overflow':
                slots['%d.%d' % b] += 1
                if b not in ((2,5),(2,6)): ev['BAD slot %d.%d' % b] += 1
                continue
            if a == 'stuck': ev['stuck ' + F(fw)] += 1; continue
            if len(b) > K: a = a + b[:len(b)-K]; b = b[len(b)-K:]
            for x in a:
                if x not in D: ev['pushed %d.%d' % x] += 1
            nb = tuple(b)
            if nb not in seen: par.setdefault(nb, fw); todo.append(nb)
    print('seeds', len(seeds), 'states', len(seen)); print('overflow slots', dict(slots)); print('events', dict(ev))
    open('slot_farD_K%d.txt' % K, 'w').write('\n'.join(F(s) for s in sorted(seen)) + '\n')
