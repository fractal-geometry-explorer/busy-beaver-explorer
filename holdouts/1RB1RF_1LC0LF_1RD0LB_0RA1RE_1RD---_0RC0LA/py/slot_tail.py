# Far parts S ++ (3.2 2.1)^k ++ end, end 5.2 1.3 or 6.8 1.3 (nearest first) with the repeat count k left open, as lean/TailInv.lean checks
# them: S keeps no deep groups (leading groups of Dset2 are dropped), any passing deep group g may stand in front.
# A pass that turns inside g::S carries the tail along (FarTail.pass_append); when g::S all passes, one unit is eaten
# (FarTail.pass_eat), and with no unit left the pass is computed on g::S ++ 5.2 1.3.
# usage: python3 slot_tail.py slot_tail_seeds.txt
#   prints the tail states (the list RT of lean/TailInv.lean) and the far parts with which they leave the tail form;
#   those are seeds for slot_farD.py --with33 (see slot_farD2_seeds.txt).
import sys
D2 = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3),(3,3),(2,4),(3,6)}
DP2 = [(2,2),(2,3),(2,5),(3,5),(4,3),(3,3),(3,6)]
U = [(3,2),(2,1)]; ENDS = [((5,2),(1,3)), ((6,8),(1,3))]
def isPass(g): p, q = g; return p >= 1 and q >= 2 and q % 3 != 1
def Rs(g):
    p, q = g
    return [(2,1)]*(q//3-1) + [(2,p+1)] if q % 3 == 0 else [(2,1)]*(q//3) + [(2,p)]
def MRs(g, P):
    p, q = g
    return [(2,1)]*(q//3-1) + [(P,p+3)] if q % 3 == 0 else [(2,1)]*(q//3) + [(P,p+2)]
def turn(rest):
    if not rest: return ('inr', 1, [])
    p, q = rest[0]
    if p >= 2 and q == 1: return ('inr', p+1, rest[1:])
    if p >= 2 and q >= 4 and q % 3 == 1: return ('inl', [(2,1)]*((q-4)//3) + [(p+1,3)] + rest[1:])
    return None
def pass1(gs):
    """Pass.pass on the frame <1, gs>: (e, gs') or None."""
    i = 0
    while i < len(gs) and isPass(gs[i]): i += 1
    pre, rest = gs[:i], gs[i:]; t = turn(rest)
    if t is None: return None
    if t[0] == 'inl': return (3, [x for h in pre for x in Rs(h)] + t[1])
    P, r = t[1], t[2]
    if not pre: return (1, [(P,2)] + r)
    return (3, [x for h in pre[:-1] for x in Rs(h)] + MRs(pre[-1], P) + r)
def canon(l):
    j = 0
    while j < len(l) and l[j] in D2: j += 1
    return tuple(l[j:])
def F(S): return ' '.join('%d.%d' % x for x in reversed(S))
if __name__ == '__main__':
    seeds = []
    for line in open(sys.argv[1]):
        if not line.strip(): continue
        fw = [tuple(map(int, x.split('.'))) for x in line.split()][::-1]
        E = tuple(fw[-2:]); assert E in ENDS
        rest = fw[:-2]
        while rest[-2:] == U: rest = rest[:-2]
        seeds.append((canon(rest), E))
    seen = set(); todo = list(seeds); exits = set(); bad = []
    while todo:
        st = todo.pop()
        if st in seen: continue
        seen.add(st); S, E = st; E = list(E)
        for g in DP2:
            l = [g] + list(S)
            if not all(isPass(x) for x in l):
                r = pass1(l)
                if r is None or r[0] != 3: bad.append((F(S), g)); continue
                nxt = [canon(r[1])]
            else:
                r = pass1(l + U); nxt = [canon(r[1])]
                r0 = pass1(l + E)
                if r0 is None or r0[0] != 3: bad.append((F(S), g, 'k=0')); continue
                if r0[1][-2:] == E: nxt.append(canon(r0[1][:-2]))
                else: exits.add(F(r0[1]))
            for s in nxt:
                if (s, tuple(E)) not in seen: todo.append((s, tuple(E)))
    print('tail states', len(seen), 'problems', bad)
    for S, E in sorted(seen, key=lambda x: (x[1], len(x[0]))): print('  S:', F(S), '| end', F(E))
    print('exits (far first):'); [print(' ', e) for e in sorted(exits)]
