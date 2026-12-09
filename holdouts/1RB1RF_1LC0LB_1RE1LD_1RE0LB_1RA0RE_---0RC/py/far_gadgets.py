"""FarGad.lean generator. The far end after the collision, with whatever tape X lies beyond the words a step touches.

Every lemma here is cut where the head leaves a fixed prefix P to the right. If it leaves in state E, that is one
E-send into the rest X (`ESendB`, the head comes back onto the last prefix cell in B); leaving in any other state is
not allowed (the generator then puts one more zero word `0110` into the prefix, i.e. the lemma asks for it). So
each lemma holds for every X, given the E-sends X receives (`ESn w X X'`).

* `garr<i>`: a walking defect `2 0` arriving at the far counter `1011 ds` followed by c zero words and any X
  (k <= 4, all 121 blocks): after two trips, `1^2 1011 ds' Rg X'` with X' = X after w <= 5 E-sends.
* `harr<i>`: the same at a far counter with a hole (`1011 ds 0110 t`, k <= 3, t a block digit).
* `garr4x<i>`: the same at the gadget shape `1011 t 0110 1101 1011`.
* `x4`: an E-send into `0110 1101 1011 X` is four E-sends into X.
* `s3halt<k>`: a trip into `1011 2^k 1011 0010` halts (the up-counter shape with lowest digit 1).

Usage: python3 py/far_gadgets.py > lean/FarGadGen.part (the generated block), --check, --table."""
import sys, os, itertools
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
BW = ['0011', '0001', '0111']
ZW = '0110'
def LB(s): return '[' + ', '.join('true' if c == '1' else 'false' for c in s) + ']'
def words(P): return [P[i:i+4] for i in range(0, len(P), 4)]

def segs(P, s_in, s_out):
    """One pass over prefix P entered on its first cell in s_in, until the head leaves to the left in s_out.
    Returns ('ok', segments, P', sends), ('need', state), ('halt', h, tape) or ('exit', state)."""
    t = [int(c) for c in P]; h = 0; st = s_in; n = 0; cur = None; out = []; zw = 0
    while True:
        if h < 0:
            if st != s_out: return ('exit', st)
            out.append((cur, 'L', ''.join(map(str, t)), n)); return ('ok', out, ''.join(map(str, t)), zw)
        if h == len(t):
            if st != 'E': return ('need', st)
            out.append((cur, 'E', ''.join(map(str, t))[::-1], n)); zw += 1
            h -= 1; st = 'B'; n = 0; cur = ''.join(map(str, t))[::-1]; continue
        o = T[(st, t[h])]
        if o is None: return ('halt', h, ''.join(map(str, t)))
        t[h], d, st = o; h += d; n += 1

defs = []; names = {}
def wn(s):
    if s not in names:
        names[s] = 'Gq%d' % len(names); defs.append('def %s : List Bool := %s' % (names[s], LB(s)))
    return names[s]

lem = []
def chain(nm, P, r, s_in, s_out, evars):
    """Segment lemmas for one pass and the proof term (consuming the E-send hypotheses evars in order)."""
    _, sg, P2, zw = r
    for j, (cur, kind, w, n) in enumerate(sg):
        a = ('⟨L, app %s R, .%s⟩' % (wn(P), s_in)) if cur is None else ('(onL (app %s L) R .B)' % wn(cur))
        b = ('⟨app %s L, R, .E⟩' % wn(w)) if kind == 'E' else ('onL L (app %s R) .%s' % (wn(w), s_out))
        lem.append('theorem %s_%d (L R : Tape) : steps %d %s = some (%s) := rfl' % (nm, j, n, a, b))
    def pr(j, k):
        if sg[j][1] == 'L': return 'R_of (%s_%d _ _) (Reaches.refl _)' % (nm, j)
        return 'R_of (%s_%d _ _) ((%s _).trans (%s))' % (nm, j, evars[k], pr(j + 1, k + 1))
    return pr(0, 0)

def two_trips(P):
    """Absorb zero words until both trips only leave the prefix in E. Returns (P0, c, r1, r2) or a failure."""
    c = 0
    while c <= 12:
        P0 = P + ZW * c
        r1 = segs(P0, 'F', 'C')
        if r1[0] == 'ok':
            r2 = segs(r1[2], 'F', 'C')
            if r2[0] == 'ok': return P0, c, r1, r2
            if r2[0] != 'need': return ('fail2', r2)
        elif r1[0] != 'need': return ('fail1', r1)
        c += 1
    return ('fail', 'too many zero words')

def tape_of(ws, X):
    """Readable Lean tape for words ws then X: 1001^i 1011 block words region X, if it has that shape."""
    i = 0
    while i < len(ws) and ws[i] == '1001': i += 1
    if i < len(ws) and ws[i] == '1011':
        j = i + 1
        while j < len(ws) and ws[j] in BW: j += 1
        ds2 = [BW.index(w) for w in ws[i+1:j]]
        return 'twl (List.replicate %d 1) (app W1011 (bwl %s (app %s %s)))' % (i, ds2, LB(''.join(ws[j:])), X), (i, ds2, ws[j:])
    return 'app %s %s' % (LB(''.join(ws)), X), None

table = []
def arrival(nm, far, lhs_of_c, label):
    """far: the far-end words (starting with 1011) in front of X. lhs_of_c(c): Lean tape for the arrival start."""
    P = '1011' + '1000' + far
    r = two_trips(P)
    if len(r) == 2 or r[0] in ('fail', 'fail1', 'fail2'):
        table.append((label, 'FAIL', r)); return
    P0, c, r1, r2 = r
    w1, w2 = r1[3], r2[3]
    ev = ['e%d' % (i + 1) for i in range(w1 + w2)]
    p1 = chain(nm + 'a', P0, r1, 'F', 'C', ev[:w1])
    p2 = chain(nm + 'b', r1[2], r2, 'F', 'C', ev[w1:])
    ws = words(r2[2])
    rhs, shape = tape_of(ws, "X'")
    table.append((label, c, w1 + w2, ' '.join(ws)))
    body = ''.join('  obtain ⟨Y%d, e%d, h⟩ := h.uncons\n' % (i + 1, i + 1) for i in range(w1 + w2))
    body += '  obtain rfl := h.eq0\n'
    body += '  exact Trips.succ (fun L => %s)\n    (Trips.succ (fun L => %s) (Trips.zero _))' % (p1, p2)
    lem.append('/-- %s: %d zero word(s) used, %d E-send(s) into the rest, after: %s. -/\ntheorem %s (X X\' : Tape) (h : ESn %d X X\') :\n    Trips 2 (%s) (%s) := by\n%s'
               % (label, c, w1 + w2, ' '.join(ws), nm, w1 + w2, lhs_of_c(c), rhs, body))

def bws(ds): return ''.join(BW[d] for d in ds)
def rz(c, X='X'): return X if c == 0 else 'rep %d zw6 %s' % (c, X)

# ---- arrivals at the plain far counter, any rest ----
i = 0
for k in range(5):
    for ds in itertools.product(range(3), repeat=k):
        arrival('garr%d' % i, '1011' + bws(ds),
                lambda c, ds=ds: 'twl [2, 0] (app W1011 (bwl %s (%s)))' % (list(ds), rz(c)), 'plain %s' % (''.join(map(str, ds)) or '-'))
        i += 1
# ---- arrivals at a far counter with a hole ----
i = 0
for k in range(1, 4):
    for ds in itertools.product(range(3), repeat=k):
        for td in range(3):
            arrival('harr%d' % i, '1011' + bws(ds) + ZW + BW[td],
                    lambda c, ds=ds, td=td: 'twl [2, 0] (app W1011 (bwl %s (app zw6 (bwl [%d] (%s)))))' % (list(ds), td, rz(c)),
                    'hole %s|%d' % (''.join(map(str, ds)), td))
            i += 1
# ---- arrivals at the x4 gadget shape ----
G4 = ZW + '1101' + '1011'
for td in range(3):
    arrival('garr4x%d' % td, '1011' + BW[td] + G4,
            lambda c, td=td: 'twl [2, 0] (app W1011 (bwl [%d] (app G4 (%s))))' % (td, rz(c)), 'gadget %d' % td)

# ---- the x4 gadget: one E-send in, four E-sends into the rest ----
r = segs(G4, 'E', 'B')
assert r[0] == 'ok' and r[3] == 4 and r[2] == G4, r
p = chain('x4s', G4, r, 'E', 'B', ['e1', 'e2', 'e3', 'e4'])
lem.append('/-- **The x4 gadget**: an E-send into `0110 1101 1011 X` is four E-sends into X, back in B. -/\n'
           'theorem x4 (X X\' : Tape) (h : ESn 4 X X\') : ESendB (app G4 X) (app G4 X\') := by\n'
           + ''.join('  obtain ⟨Y%d, e%d, h⟩ := h.uncons\n' % (j, j) for j in range(1, 5))
           + '  obtain rfl := h.eq0\n  exact fun L => %s' % p)

# ---- the up-counter shape with lowest digit 1 halts ----
for k in range(1, 5):
    P = '1011' + BW[2] * k + '1011' + '0010'
    r = segs(P, 'F', 'C')
    assert r[0] == 'halt', r
    _, h, tp = r
    # count the steps to the halting configuration
    t = [int(c) for c in P]; hh = 0; st = 'F'; n = 0
    while T[(st, t[hh])] is not None:
        t[hh], d, st = T[(st, t[hh])]; hh += d; n += 1
    assert 0 <= hh < len(t) and st == 'F' and t[hh] == 0
    left = ''.join(map(str, t[:hh]))[::-1]; right = ''.join(map(str, t[hh:]))
    lem.append('theorem s3halt%d_eval (L R : Tape) : steps %d ⟨L, app %s R, .F⟩ = some ⟨app %s L, app %s R, .F⟩ := rfl'
               % (k, n, LB(P), LB(left), LB(right)))
    lem.append('/-- The up-counter shape `1011 2^%d 1011 U` with U = 1 (mod 3): the next trip halts. -/\n'
               'theorem s3halt%d (L R : Tape) : TM.Halts trans ⟨L, twl [2] (bwl (List.replicate %d 2) (app W1011 (app %s R))), .F⟩ :=\n'
               '  ⟨%d, _, s3halt%d_eval L R, rfl⟩' % (k, k, k, LB('0010'), n, k))

GEN = '\n'.join(defs) + '\n\n' + '\n'.join(lem) + '\n'
if __name__ == '__main__':
    if '--check' in sys.argv:
        src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'FarGad.lean')).read()
        assert GEN in src, 'lean/FarGad.lean does not contain the generated block'
        print('FarGad.lean matches the generator (%d arrivals)' % len(table))
    elif '--table' in sys.argv:
        for row in table: print(*row)
    else:
        print(GEN, end='')
