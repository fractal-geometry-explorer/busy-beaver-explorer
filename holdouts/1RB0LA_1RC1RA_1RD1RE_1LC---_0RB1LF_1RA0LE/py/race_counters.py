# The race between charges and scars as two counters (README "The race as two counters").
# For one scar (an interior lone 1 with a finite gap z) the two counters are
#   v = (z - 2) / 4   the visits of the head that the scar still survives, and
#   d                 the number of token slots between the scar and the nearest charge on its left
#                     (slots going left: gap, chain, gap, chain, ..., head gap, open block, closed blocks;
#                      the missing blocks beyond the left end count as charged, so d is always finite).
# They are recorded at the scar's birth and at each visit (S standing at the scar).
#
#   python3 py/race_counters.py lives dump.txt lives.pkl [cap]   follow every P line of a dump (c/plant.c or
#                                                                 `race dump`) from the birth of its scar
#   python3 py/race_counters.py fit planted.pkl real.pkl          every linear invariant a*d + b*v + c >= 0
#   python3 py/race_counters.py induct dump.txt [cap]             is d >= 4v + 1 kept by the token rules?
import sys, os, copy, pickle
from collections import Counter

class Cfg:
    __slots__ = ('isD', 'L', 'c', 'g', 'R')   # L far..near; R far..near as [k, z]; z, g None = blank

def parse(line):
    a = line.split()
    n, a = int(a[1]), a[3:]
    x = Cfg(); x.isD = int(a[0]); nL = int(a[1]); x.c = int(a[2]); g = int(a[3]); x.g = None if g < 0 else g
    x.L = [int(v) for v in a[4:4 + nL]]; a = a[4 + nL:]; nR = int(a[1]); a = a[2:]
    x.R = [[int(a[2 * i]), None if int(a[2 * i + 1]) < 0 else int(a[2 * i + 1])] for i in reversed(range(nR))]
    return n, x

def pop(x): return x.L.pop() if x.L else 0

def push_chain(x, k, g):
    if g is None: x.R = [[k, None]]
    elif g == 2: x.R[-1][0] += k
    else: x.R.append([k, g - 1])

def step(x):
    """the token rules of README "The charge life cycle", in place; returns the rule's name"""
    if x.isD:
        if x.c & 1:
            push_chain(x, (x.c + 1) // 2, x.g); x.isD = 0; x.c = 1; x.g = 0; return 'Dodd'
        b2 = pop(x); b3 = pop(x); push_chain(x, x.c // 2, x.g); x.c = b3 + 3; x.g = b2 + 1; return 'Deven'
    k, z = x.R[-1]
    if z is None: x.L.append(x.c + 1); x.isD = 1; x.c = 2 * k; x.g = None; x.R = []; return 'Send'
    if z == 2: x.L.append(x.c + 1); x.c = 2 * k - 1; x.R.pop(); return 'S2'
    if z == 1 or z == 3: return 'HALT'
    if z >= 4: x.L.append(x.c + 1); x.isD = 1; x.c = 2 * k; x.g = z - 3; x.R.pop(); return 'Sgap'
    k2, z2 = x.R[-2]
    if k == 1:
        b2 = pop(x); b3 = pop(x); x.R.pop(); x.R[-1][0] = k2 + (x.c - 1) // 2; x.isD = 1; x.c = b3 + 3; x.g = b2 + 1
        return 'Sdef1'
    if k2 >= 2: x.R.pop(); x.R[-1][0] = k2 - 1; x.isD = 1; x.c += 4; x.g = 2 * k - 3; return 'Sdef'
    if z2 is None: x.R = []; x.isD = 1; x.c += 4; x.g = None; return 'SdefL'
    if z2 == 0: return 'ODD'
    x.R.pop(); x.R.pop(); x.isD = 1; x.c += 4; x.g = 2 * k - 4 + z2; return 'BROKEN'

def isdanger(x):
    return (not x.isD) and len(x.R) >= 2 and x.R[-1][1] == 0 and x.R[-1][0] >= 2 and x.R[-2][0] == 1 \
        and x.R[-2][1] is not None

def charged(kind, v):
    if kind == 'b': return v % 4 == 0
    if kind == 'k': return v % 2 == 0
    if kind == 'z': return v is not None and v % 4 == 0
    if kind == 'cD': return v % 4 in (0, 3)
    if kind == 'cS': return v % 4 == 3
    return v is not None and v % 4 == 1          # head gap

def distance(x, i, visit):
    """slots between the scar R[i] and the nearest charge on its left"""
    seq = [None] if visit else []                # at a visit the head stands in the (empty) gap slot
    for j in range(i + 1, len(x.R)):
        seq += [('z', x.R[j][1]), ('k', x.R[j][0])]
    if x.isD: seq.append(('g', x.g))
    seq.append(('cD' if x.isD else 'cS', x.c))
    seq += [('b', b) for b in reversed(x.L)]
    for d, t in enumerate(seq):
        if t and charged(*t): return d
    return len(seq)                              # the left end

def life(x, cap):
    """x: S at a defect whose next chain has length 2 (a scar birth). Returns (outcome, macro steps, events);
    an event is (tag, macro step, z, d, len(L))."""
    assert step(x) == 'Sdef'
    i = len(x.R) - 1; ev = []
    def rec(tag, n): ev.append((tag, n, x.R[i][1], distance(x, i, tag == 'visit'), len(x.L)))
    rec('birth', 0)
    for n in range(1, cap):
        if isdanger(x): rec('danger', n); return 'danger', n, ev
        if not x.isD and len(x.R) == i + 1: rec('visit', n)
        r = step(x)
        if r in ('HALT', 'ODD', 'BROKEN'): return r, n, ev
        inhead = x.isD and x.c == 2 and len(x.R) == i and x.g is not None
        if not inhead and (len(x.R) <= i or x.R[i][0] != 1): return 'closed', n, ev
    return 'timeout', cap, ev

def vd(e): return ((e[2] - 2) // 4, e[3])

def cmd_lives(dump, out, cap=3e6):
    res = []
    for line in open(dump):
        if line[0] != 'P': continue
        n, x = parse(line)
        if not (len(x.R) >= 2 and x.R[-1][1] == 0 and x.R[-2][0] == 2): continue
        res.append((n,) + life(x, int(float(cap))))
    pickle.dump(res, open(out, 'wb'))
    print(len(res), 'lives:', dict(Counter(r[1] for r in res)))

def cmd_fit(planted, real):
    import numpy as np
    P = pickle.load(open(planted, 'rb')); Rl = pickle.load(open(real, 'rb'))
    tr, bad, init, safe, doomed, used = set(), set(), set(), [], [], 0
    for n, o, s, ev in P + Rl:
        if o not in ('closed', 'danger') or ev[0][2] % 4 != 2: continue     # ordinary gaps only
        used += 1; pts = [vd(e) for e in ev]
        tr.update(zip(pts, pts[1:]))
        if o == 'danger': bad.add(pts[-1]); doomed += pts
        else: safe += pts
    for n, o, s, ev in Rl:
        assert o == 'closed'; init.update(vd(e) for e in ev)
        print('real scar born at macro step', n, ': (v, d) =', [vd(e) for e in ev])
    print(used, 'lives,', len(tr), 'distinct steps (v,d) -> (v,d), Danger at', sorted(bad))
    print('states (v, d) seen both in a life that closed and in one that reached Danger:', sorted(set(safe) & set(doomed)))
    S = np.array([a for a, b in tr], float); D = np.array([b for a, b in tr], float)
    B = np.array(sorted(bad), float); I = np.array(sorted(init), float); sol = []
    for a in range(-30, 31):
        for b in range(-30, 31):
            fS = a * S[:, 1] + b * S[:, 0]; fD = a * D[:, 1] + b * D[:, 0]
            lo = -(a * I[:, 1] + b * I[:, 0]).min(); hi = -(a * B[:, 1] + b * B[:, 0]).max()
            for c in range(int(np.ceil(lo)), int(np.ceil(hi))):    # real states >= 0, Danger < 0
                if np.all((fS + c < 0) | (fD + c >= 0)): sol.append((a, b, c))
    print('invariants a*d + b*v + c >= 0 (|a|, |b| <= 30) kept by every recorded step, true at the real states,')
    print('false at Danger:', len(sol), '; with a = 1:', [s for s in sol if s[0] == 1])
    try:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
        from budgetlp import trace
        names = ['v', 'd']
        print('budgetlp separate, states of closed lives against states of Danger lives:')
        trace.separate([dict(zip(names, p)) for p in safe], names, bad_points=[dict(zip(names, p)) for p in doomed])
    except ImportError as e:
        print('(budgetlp not run:', e, ')')

def cmd_induct(dump, cap=3e5):
    C = Counter(); ex = []
    for line in open(dump):
        if line[0] != 'P': continue
        n, x0 = parse(line); z = x0.R[-2][1]
        if x0.R[-2][0] != 2 or z is None or z % 4 != 2 or z < 6: continue
        v = (z - 2) // 4
        for extra in range(10):                  # charge one left block (b -> b + 2) at d = 4v + 1 + extra
            j = 4 * v + extra                    # depth of the block (1 = nearest); at the birth it has d = j + 1
            if j < 1 or j > len(x0.L) or x0.L[-j] % 4 == 0: continue
            x = copy.deepcopy(x0); x.L[-j] += 2
            o, s, ev = life(x, int(float(cap)))
            if ev[0][3] != j + 1: C['another charge is nearer'] += 1; continue
            pts = [vd(e) for e in ev]; viol = any(d - 4 * v_ - 1 < 0 for v_, d in pts)
            C[(o, 'bound broken' if viol else 'bound kept')] += 1
            if o == 'danger' and len(ex) < 5: ex.append((n, z, j, s, pts))
    for k, c in sorted(C.items(), key=str): print(k, c)
    for e in ex: print('planted at macro step %d, gap %d, charged block at depth %d: Danger after %d steps, (v, d) = %s' % e)

if __name__ == '__main__':
    {'lives': cmd_lives, 'fit': cmd_fit, 'induct': cmd_induct}[sys.argv[1]](*sys.argv[2:])
