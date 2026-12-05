"""Is the defect sea's end zone affine over GF(2)?  (lead 22, 5 December 2026)

Superposition test on the real machine.  Take a D-turn record x (pairs read from the right end, 1 = defect pair 00),
flip on-lattice bulk slots d1, d2 (pair index = 2 mod 3, below the lowest off-lattice defect), run the four tapes
x, x+d1, x+d2, x+d1+d2 for n D-turns and XOR the four pair vectors (right-aligned, missing pairs = 0).  An affine map
gives XOR 0 everywhere.  The bulk part (below the zone) always gives 0 (the bulk lemma V -> V/(1+z) is linear); the
question is the zone.  `canon`: some trip where all four tapes are clean lattice (even length, no off-lattice defect)
below a nonzero XOR, so the nonlinearity is visible in the bulk's own slot coordinates.

  gcc -O2 -o drec c/drec.c && gcc -O2 -o prun c/prun.c        (binaries in the current directory)
  python3 py/linearity.py superpose MACHINE T0,T0,.. TRIALS N SEED [only00]
  python3 py/linearity.py degree MACHINE SEED N                (k-th order differences, k = 2..5, after N trips)
  python3 py/linearity.py example MACHINE T0 I1 I2             (top pairs and final transducer state, 4 runs)
For the sibling use its mirror 1LB1LD_1RC0RC_0LD0RB_1LF0RE_0LD---_0LA1LC with `only00`."""
import sys, subprocess, random, os, itertools
env = dict(os.environ)
def run(M, tape, n):
    out = subprocess.run(['./prun', M, str(n)], input=tape, capture_output=True, text=True, env=env).stdout.split('\n')
    recs = []
    for l in out:
        p = l.split()
        if not p: continue
        if p[0] in ('HALT', 'OOB'): recs.append(p[0]); break
        recs.append(p[2])
    return recs
def enc(c):
    N = len(c); return [1 if c[N-2-2*j:N-2*j] == '00' else 0 for j in range(N//2)]
def flip(c, fp):
    N = len(c); p = N-2-2*fp; c = list(c); assert c[p+1] == '0'; c[p] = '1' if c[p] == '0' else '0'; return ''.join(c)
def offlat(c):
    return [j for j, b in enumerate(enc(c)) if b and j > 0 and j % 3 != 2]
def records(M, a, b):
    src = subprocess.run(['./drec', M, '100000000000', str(a), str(b)], capture_output=True, text=True).stdout.split('\n')
    return {int(l.split()[0]): l.split()[3] for l in src if l}
def xorv(vs):
    e = [enc(x) for x in vs]; m = max(map(len, e)); d = [0]*m
    for x in e: d = [a ^ b for a, b in zip(d, x + [0]*(m-len(x)))]
    return d
def superpose(M, T0s, NTR, n, seed):
    random.seed(seed); recs = records(M, min(T0s), max(T0s))
    st = dict(trials=0, bulkbreak=0, nonaffine=0, canon=0, halt=0); firsts = []
    for T0 in T0s:
        tape = recs[T0]
        if not tape.endswith('00') or len(tape) % 2: continue
        ol = offlat(tape); zb = min(ol) if ol else len(tape)//2
        for _ in range(NTR):
            i1, i2 = random.sample([k for k in range(2, zb-6) if k % 3 == 2], 2)
            V = [run(M, t, n) for t in (tape, flip(tape, i1), flip(tape, i2), flip(flip(tape, i1), i2))]
            st['trials'] += 1; first = None; canon = False; bb = False; ms = None
            for t in range(n):
                r = [x[t] if t < len(x) else None for x in V]
                if any(x in (None, 'HALT', 'OOB') for x in r): st['halt'] += ('HALT' in r); break
                sup = [j for j, b in enumerate(xorv(r)) if b]
                if not sup: continue
                bb |= min(sup) < zb; ms = min(sup) if ms is None else min(ms, min(sup))
                if first is None: first = t+1
                if all(len(x) % 2 == 0 for x in r) and min(sup) < min([min(offlat(x)) if offlat(x) else 10**9 for x in r]):
                    canon = True
            st['bulkbreak'] += bb; st['nonaffine'] += first is not None; st['canon'] += canon; firsts.append(first)
            print(' T0', T0, 'top', len(tape)//2, 'zone bottom', zb, 'flips', i1, i2, 'first nonzero trip', first,
                  'lowest nonzero pair', ms, 'canon', canon, flush=True)
    print(M, st)
def degree(M, seed, n):
    random.seed(seed); recs = records(M, 200, 2002); res = {}
    for T0 in [200, 201, 202, 501, 502, 1000, 1001, 2001, 2002]:
        tape = recs[T0]
        if not tape.endswith('00') or len(tape) % 2: continue
        ol = offlat(tape); zb = min(ol) if ol else len(tape)//2
        for k in (2, 3, 4, 5):
            for _ in range(2):
                fl = random.sample([i for i in range(2, zb-6) if i % 3 == 2], k); outs = []
                for S in itertools.product((0, 1), repeat=k):
                    tp = tape
                    for s, f in zip(S, fl):
                        if s: tp = flip(tp, f)
                    r = run(M, tp, n); outs.append(r[n-1] if len(r) >= n else None)
                if None in outs or any(x in ('HALT', 'OOB') for x in outs): continue
                res.setdefault(k, []).append(sum(xorv(outs)) > 0)
    for k in sorted(res): print('order', k, 'difference nonzero in', sum(res[k]), 'of', len(res[k]))
T = {('F',0):(0,'F'), ('F',1):(1,'B'), ('B',0):(0,'E'), ('B',1):(0,'E'), ('E',0):(0,'D'), ('E',1):(None,'TB'),
     ('D',0):(1,'B'), ('D',1):(0,'F')}
def final(v):
    q = 'B'
    for j, b in enumerate(v):
        o, q = T[(q, b)]
        if q == 'TB': return 'turn-back@%d' % j
    return q
def example(M, T0, i1, i2):
    tape = records(M, T0, T0)[T0]; top = len(tape)//2
    V = [[t] + run(M, t, 4) for t in (tape, flip(tape, i1), flip(tape, i2), flip(flip(tape, i1), i2))]
    for t in range(4):
        print('trip', t)
        for name, v in zip(['x', 'x+d1', 'x+d2', 'x+d1+d2'], V):
            e = enc(v[t])
            print('  %-8s pairs %d  final state %-14s pairs from index %d: %s' % (name, len(e), final(e), top-5, ''.join(map(str, e[top-5:]))))
if __name__ == '__main__':
    a = sys.argv
    if len(a) > 6 and a[1] == 'superpose': env['ONLY00'] = '1'
    if a[1] == 'superpose': superpose(a[2], list(map(int, a[3].split(','))), int(a[4]), int(a[5]), int(a[6]))
    if a[1] == 'degree': degree(a[2], int(a[3]), int(a[4]))
    if a[1] == 'example': example(a[2], int(a[3]), int(a[4]), int(a[5]))
