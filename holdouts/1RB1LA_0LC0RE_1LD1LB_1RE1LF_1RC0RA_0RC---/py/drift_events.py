"""How births and mergers set K and the drift Delta of the base-4 wall counter 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---
(9 December 2026).  Checks the rules of lean/Events.lean on the exact digit model (digits.py: every sweep a symbolic
run of the machine).

For neighbours l r:  K = phase l + run r + [r >= S2] mod 4,  Delta = life r - 4 life l + phase r,
life(p, a) = 4 (a + [p >= 2]) + 2 - p.  Both are unchanged while l and r live (lean/Invariant.lean, lean/Drift.lean).
A *standard* state has only walls S0..S3 after the left end [0]S.  The rules (x dies, w y x z v as in Events.lean):

  birth          new pair (lowest, newborn): K = 3, Delta = 4 L - 16 r - 6
  y in S3 (K=3)  x goes:        (w,y') K-1, Delta-4;   (y',z) K = K(x,z),   Delta = D(y,x) + D(x,z) - 6
  y in S2 (K=2)  x goes, birth: (w,y') K-1, Delta-4;   (y',z) K = K(x,z)+1, Delta = D(y,x) + D(x,z) + 2
  y in S0 (K=0)  x, z go, birth:(w,y') K+rz, Delta + D(x,z) - 2;  (y',v) K = K(z,v), Delta = D(y,x) + D(z,v) - 10
  y in S1 (K=1)  x, z go:       (w,y') K+rz-1, Delta + D(x,z) - 6; (y',v) K = K(z,v), Delta = D(y,x) + D(z,v) - 14
                 (rz = z's run at x's death = (D(x,z) - 2)/4; halts instead when rz <= 2)

usage: python3 drift_events.py rules N SEED      N random quiet neighbourhoods  [0]S [u] w y [0]S1 [rz]S3 (S3)^m
       python3 drift_events.py live STEPS SWEEPS  from the last sample before STEPS (direct run), every change of the
                                                 neighbour invariants between standard states, checked
       python3 drift_events.py danger STEPS SECONDS   exact macro run (macro4.py twin) from the sample before STEPS;
                                                 lists every dangerous triple y x z seen at a landing point: K(y,x) = 1
                                                 and x dying before both neighbours (Delta(y,x) < 0 < Delta(x,z))
       python3 drift_events.py top P CYCLES SECONDS   the same scan on the top P digits of the top-part forecast
                                                 (forecast.py run saved P 3 CYCLES SECONDS), at every overflow
"""
import os, sys, random
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import digits as D

SP = D.SPEC
SP.shapes.update({'U': [(2, 3)], 'V': [(3, 1)]})
for a in range(1, 8):
    for b in range(1, 24):
        if (a, b) != (1, 2) and not any(v == [(a, b)] for v in SP.shapes.values()):
            SP.shapes['W%d%d' % (a, b)] = [(a, b)]
SP.order = sorted(SP.shapes.items(), key=lambda kv: -len(kv[1]))
PH = {'S0': 0, 'S1': 1, 'S2': 2, 'S3': 3}


def life(p, a): return 4 * (a + (p >= 2)) + 2 - p
def Kp(l, r): return (PH[l[0]] + r[1] + (PH[r[0]] >= 2)) % 4
def Dp(l, r): return life(PH[r[0]], r[1]) - 4 * life(PH[l[0]], l[1]) + PH[r[0]]
def std(d): return d[0] == ('S', 0) and all(w in PH for w, _ in d[1:])
def pairs(d): d = d[1:]; return [(Kp(d[i], d[i + 1]), Dp(d[i], d[i + 1])) for i in range(len(d) - 1)]
def show(d): return ' '.join(f'[{k}]{s}' for s, k in d)


def predict(pre, j, kind):
    """Pair list after the death of x, where pre[j] is the pair (y, x); births not included."""
    P = list(pre); yx = P[j]; xz = P[j + 1] if j + 1 < len(P) else None
    wy = P[j - 1] if j >= 1 else None; zv = P[j + 2] if j + 2 < len(P) else None
    out = P[:max(j - 1, 0)]
    if kind in (3, 2):
        if wy: out.append(((wy[0] - 1) % 4, wy[1] - 4))
        if xz: out.append(((xz[0] + (kind == 2)) % 4, yx[1] + xz[1] + (-6 if kind == 3 else 2)))
        out += P[j + 2:]
    else:
        rz = (xz[1] - 2) // 4
        if wy: out.append(((wy[0] + rz - 1 + (kind == 0)) % 4, wy[1] + xz[1] - (2 if kind == 0 else 6)))
        if zv: out.append((zv[0], yx[1] + zv[1] - (10 if kind == 0 else 14)))
        out += P[j + 3:]
    return out


def to_standard(s, limit):
    for i in range(limit):
        r = SP.sweep(s)
        if r[0] != 'ok': return r[0], s, i
        s = r[1]
        if std(s[1]): return 'ok', s, i + 1
    return 'limit', s, limit


def rules(n, seed):
    random.seed(seed); c = Counter(); bad = []
    R = random.randint; PL = list(PH)
    for _ in range(n):
        top = random.random() < 0.25
        head = [('S', 0)] + ([] if top else [(random.choice(PL[:3]), R(5000, 50000))])
        w = (random.choice(PL), R(500, 5000)); y = (random.choice(PL), R(20, 400))
        dg = head + [w, y, ('S1', 0), ('S3', R(20, 400))] + [('S3', R(40, 400)) for _ in range(R(0, 3))]
        kind = PH[y[0]]; pre = pairs(dg); j = len(head)
        res, s, _ = to_standard((False, dg, R(30, 300) * 4 + 3, 'E'), 20000)
        if res != 'ok': c[(kind, res)] += 1; continue
        nd = s[1]; post = pairs(nd)
        if s[2] == 1 and nd[-1][0] == 'S1': post = post[:-1]
        pr = predict(pre, j, kind); nn = max(j - 1, 0) + 2
        ok = post[:nn] == pr[:nn]
        tag = 'ok' if ok else ('X5 carry ran off the top' if kind == 0 and top and w[0] == 'S3' else 'MISMATCH')
        c[('K(y,x)=%d' % kind, tag)] += 1
        if tag == 'MISMATCH' and len(bad) < 5: bad.append((show(dg), show(nd), pre, post, pr))
    for k, v in sorted(c.items(), key=str): print(*k, v)
    for b in bad: print('MISMATCH', *b, sep='\n  ')


def live(steps, sweeps):
    last = None
    for st, cells in D.direct_samples(SP, steps): last = (st, cells)
    a = SP.parse_cells(last[1]); s = (a[0], list(a[1]), a[2], a[3])
    prev = s if std(s[1]) else None; c = Counter()
    for i in range(sweeps):
        r = SP.sweep(s)
        if r[0] != 'ok': print('STOP', i, r[0]); break
        s = r[1]
        if not std(s[1]): continue
        if prev is not None:
            pre, post = pairs(prev[1]), pairs(s[1])
            if pre != post:
                d = prev[1]; j = len(d) - 1
                while d[j][0] == 'S3': j -= 1
                born = s[2] == 1 and s[1][-1][0] == 'S1'
                pb = post[:-1] if born else post
                if d[j] == ('S1', 0) and j >= 2:              # x = d[j] dies; pair (y, x) has index j - 2
                    kind = PH[d[j - 1][0]]; pr = predict(pre, j - 2, kind)
                    ok = pb[:j] == pr[:j]
                    tag = 'death K=%d' % kind
                elif born:
                    x, z = s[1][-2], s[1][-1]
                    ok = pb == pre and post[-1] == (3, 4 * z[1] - 16 * x[1] - 6)
                    tag = 'birth'
                else:
                    ok, tag = False, 'other'
                c[(tag, 'ok' if ok else 'MISMATCH')] += 1
                if not ok: print('MISMATCH', i, tag, show(prev[1]), '->', show(s[1]))
        prev = s
    for k, v in sorted(c.items()): print(*k, v)


def danger(steps, seconds):
    import time
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                    '1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA', 'py'))
    sys.setrecursionlimit(10000)
    import macro4 as M
    M.use('twin')
    seen, allk = {}, {}
    st, T = M.start_state(steps); done = 0; cyc = M.Cycles(); t0 = time.time(); n = 0
    while time.time() - t0 < seconds:
        st2, s2, k = M.advance(st)
        if s2 is None: print('STOP', T, st2); break
        cyc.add(M.LASTKEY[0], st, s2, k)
        st, T, done = st2, T + s2, done + k
        r = cyc.try_skip(st)
        if r: st, T, done = r[0], T + r[1], done + r[2]
        n += 1; d = st[1]
        for i in range(1, len(d) - 1):
            y, x, z = d[i - 1], d[i], d[i + 1]
            if y[0] in PH and x[0] in PH and z[0] in PH:
                kk, dyx, dxz = Kp(y, x), Dp(y, x), Dp(x, z)
                allk.setdefault((kk, dyx), T)
                if kk == 1 and dyx < 0 < dxz and (dyx, dxz) not in seen:
                    seen[(dyx, dxz)] = (T, done, len(d) - 1 - i)
    print('end: step %.4e, sweeps %.4e, %d landing points; %d neighbour pairs seen, by K = 0..3: %s; %d dangerous triples' % (
        float(T), float(done), n, len(allk), [sum(1 for q, _ in allk if q == j) for j in range(4)], len(seen)))
    for (dyx, dxz), (T0, sw, pos) in sorted(seen.items(), key=lambda kv: kv[1][0]):
        print('first seen at step %.3e (sweep %.3e): Delta(x,z) = %d, Delta(y,x) = %d, x %d digits from the bottom' % (
            float(T0), float(sw), dxz, dyx, pos))


def top(P, cycles, seconds):
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..',
                                    '1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA', 'py'))
    sys.setrecursionlimit(10000)
    import forecast as F
    seen, allk, N = {}, set(), [0]
    orig = F.next_overflow

    def scan(st, maxsec):
        r = orig(st, maxsec)
        if isinstance(r, tuple) and len(r) == 4 and isinstance(r[1], list):
            d = r[1][:P]; N[0] += 1
            for i in range(1, len(d) - 1):
                y, x, z = d[i - 1], d[i], d[i + 1]
                if y[0] in PH and x[0] in PH and z[0] in PH:
                    kk, a, b = Kp(y, x), Dp(y, x), Dp(x, z)
                    allk.add((kk, a))
                    if kk == 1 and a < 0 < b and (a, b) not in seen: seen[(a, b)] = (N[0], i)
        return r
    F.next_overflow = scan
    F.main(['1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---', 'run', 'saved', str(P), '3', str(cycles), str(seconds)])
    print('top %d digits at %d overflow snapshots: %d neighbour pairs seen, by K = 0..3: %s; %d dangerous triples' % (
        P, N[0], len(allk), [sum(1 for q, _ in allk if q == j) for j in range(4)], len(seen)))
    for (a, b), (n, i) in sorted(seen.items(), key=lambda kv: kv[0][1]):
        print('Delta(x,z) = %d, Delta(y,x) = %d, first at snapshot %d, x at index %d from the top' % (b, a, n, i))


if __name__ == '__main__':
    if sys.argv[1] == 'rules': rules(int(sys.argv[2]), int(sys.argv[3]))
    elif sys.argv[1] == 'top': top(int(sys.argv[2]), sys.argv[3], sys.argv[4])
    elif sys.argv[1] == 'danger': danger(int(float(sys.argv[2])), float(sys.argv[3]))
    else: live(int(float(sys.argv[2])), int(float(sys.argv[3])))
