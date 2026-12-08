"""FarArr.lean helper. (1) L5: a walking defect `2 0` (words 1011 1000) arriving at the far counter farT ds Z
(k = len ds <= 4): the two trips after which the far counter has its standard shape again (1^2, 1011, block words
0011/0001/0111, then a region of words, then the zero words). (2) L6: the defect at the row end forms the far
counter. Every trip is cut where the head leaves the prefix to the right (always in E, into pure zero words or the
blank: zwalk) and comes back (in B). Prints the generated Lean block; --check compares it with lean/FarArr.lean;
--table prints the arrival table."""
import sys, os, itertools
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
BW = ['0011', '0001', '0111']
def LB(s): return '[' + ', '.join('true' if c == '1' else 'false' for c in s) + ']'

def segs(P, Zbig=None):
    """Cut one trip on prefix P (rest: zero words then blank, abstract). Returns list of segments
    (start, kind, word, steps), the new prefix, number of zwalks; or None if the head leaves in another state."""
    t = [int(c) for c in P]; h = 0; st = 'F'; n = 0; cur = None; out = []; zw = 0
    while True:
        if h < 0:
            if st != 'C': return None
            out.append((cur, 'L', ''.join(map(str, t)), n)); return out, ''.join(map(str, t)), zw
        if h == len(t):
            if st != 'E': return None
            out.append((cur, 'E', ''.join(map(str, t))[::-1], n)); zw += 1
            h -= 1; st = 'B'; n = 0; cur = ''.join(map(str, t))[::-1]; continue
        o = T[(st, t[h])]
        if o is None: return None
        t[h], d, st = o; h += d; n += 1

def absorb_trip(P):
    """Like segs but absorbing zero words when the head reaches the prefix end in another state."""
    while True:
        r = segs(P)
        if r is not None: return P, r
        P = P + '0110'

def words(P): return [P[i:i+4] for i in range(0, len(P), 4)]

defs = []; names = {}
def wn(s):
    if s not in names:
        names[s] = 'Pa%d' % len(names); defs.append('def %s : List Bool := %s' % (names[s], LB(s)))
    return names[s]

lem = []
def trip_lemma(nm, P, r, rest):
    """rest(k) gives the Lean tape after k zwalks."""
    sg, P2, zw = r
    for j, (cur, kind, w, n) in enumerate(sg):
        a = ('⟨L, app %s R, .F⟩' % wn(P)) if cur is None else ('(onL (app %s L) R .B)' % wn(cur))
        b = ('⟨app %s L, R, .E⟩' % wn(w)) if kind == 'E' else ('onL L (app %s R) .C' % wn(w))
        lem.append('theorem %s_%d (L R : Tape) : steps %d %s = some (%s) := rfl' % (nm, j, n, a, b))
    def pr(j, k):
        if sg[j][1] == 'L': return 'R_of (%s_%d _ _) (Reaches.refl _)' % (nm, j)
        return 'R_of (%s_%d _ _) ((zwalk (%s) _).trans (%s))' % (nm, j, zarg(k), pr(j + 1, k + 1))
    return pr(0, 0), P2, zw

def zarg(k): return 'Z' if k == 0 else 'Z + %d' % k

# ---- L5 ----
table = []
for k in range(5):
    for ds in itertools.product(range(3), repeat=k):
        P = '1011' + '1000' + '1011' + ''.join(BW[d] for d in ds)
        # absorb as needed over both trips, then rebuild with the absorbed words up front
        Q = P; c = 0
        for _ in range(2):
            Q2, r = absorb_trip(Q); c += (len(Q2) - len(Q)) // 4; Q = r[1]
        P0 = P + '0110' * c
        idx = len(table); nm = 'farr%d' % idx
        r1 = segs(P0); assert r1
        pr1, P1, w1 = trip_lemma(nm + 'a', P0, r1, None)
        r2 = segs(P1); assert r2
        # zwalk count shifts the Z in the second trip
        sg2, P2, w2 = r2
        for j, (cur, kind, w, n) in enumerate(sg2):
            a = ('⟨L, app %s R, .F⟩' % wn(P1)) if cur is None else ('(onL (app %s L) R .B)' % wn(cur))
            b = ('⟨app %s L, R, .E⟩' % wn(w)) if kind == 'E' else ('onL L (app %s R) .C' % wn(w))
            lem.append('theorem %sb_%d (L R : Tape) : steps %d %s = some (%s) := rfl' % (nm, j, n, a, b))
        def pr2(j, kk):
            if sg2[j][1] == 'L': return 'R_of (%sb_%d _ _) (Reaches.refl _)' % (nm, j)
            return 'R_of (%sb_%d _ _) ((zwalk (%s) _).trans (%s))' % (nm, j, zarg(kk), pr2(j + 1, kk + 1))
        ws = words(P2); i = 0
        while ws[i] == '1001': i += 1
        assert ws[i] == '1011'
        j = i + 1
        while j < len(ws) and ws[j] in BW: j += 1
        ds2 = [BW.index(w) for w in ws[i+1:j]]; reg = ''.join(ws[j:])
        table.append((ds, c, ds2, ws[j:], w1 + w2, i))
        mid = 'app %s (rep (%s) zw6 blank)' % (wn(P1), zarg(w1))
        lhs = 'twl [2, 0] (farT %s (Z + %d))' % (list(ds).__repr__(), c) if c else 'twl [2, 0] (farT %s Z)' % (list(ds).__repr__())
        rhs = 'twl (List.replicate %d 1) (app W1011 (bwl %s (app %s (rep (%s) zw6 blank))))' % (i, ds2.__repr__(), LB(reg), zarg(w1 + w2))
        lem.append('/-- Arrival at the block %s (k = %d): %s. -/\ntheorem %s (Z : Nat) :\n    Trip (%s) (%s) ∧\n    Trip (%s) (%s) :=\n  ⟨fun _ => %s,\n   fun _ => %s⟩' % (
            list(ds), k, 'after two trips the block %s, region %s, %d zero word(s) absorbed, %d added' % (ds2, ' '.join(ws[j:]) or 'empty', c, w1 + w2),
            nm, lhs, mid, mid, rhs, pr1, pr2(0, w1)))

# ---- L6: the defect at the row end, with the blank made explicit ----
PAD = 48
def bsim(P):
    t = [int(c) for c in P] + [0] * PAD; h = 0; st = 'F'; n = 0
    while h >= 0:
        assert h < len(t)
        t[h], d, st = T[(st, t[h])]; h += d; n += 1
    assert st == 'C'
    return ''.join(map(str, t)), n
f1, n1 = bsim('1011' + '1000' + '1')
q1 = f1.rstrip('0'); q1 += '0' * ((-len(q1)) % 4)
f2, n2 = bsim(q1[4:])
q2 = f2.rstrip('0'); q2 += '0' * ((-len(q2)) % 4)
assert q1 == '100110111011' and q2 == '10011011' + '0011' * 4, (q1, q2)
lem.append('theorem form1_eval (L : Tape) : steps %d ⟨L, app %s (app (List.replicate %d false) blank), .F⟩ =\n    some (onL L (app %s (app (List.replicate %d false) blank)) .C) := rfl'
           % (n1, LB('101110001'), PAD, LB(q1), PAD - (len(q1) - 9)))
lem.append('theorem form2_eval (L : Tape) : steps %d ⟨L, app %s (app (List.replicate %d false) blank), .F⟩ =\n    some (onL L (app %s (app (List.replicate %d false) blank)) .C) := rfl'
           % (n2, LB(q1[4:]), PAD, LB(q2), PAD - (len(q2) - len(q1[4:]))))
GEN = '\n'.join(defs) + '\n\n' + '\n'.join(lem) + '\n'
if __name__ == '__main__':
    if '--check' in sys.argv:
        src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'FarArr.lean')).read()
        assert GEN in src, 'lean/FarArr.lean does not contain the generated block'
        print('FarArr.lean matches the generator (%d arrivals)' % len(table))
    elif '--table' in sys.argv:
        for ds, c, ds2, reg, w, a in table: print(''.join(map(str, ds)) or '-', '->', ''.join(map(str, ds2)) or '-', ' '.join(reg) or '.', 'absorbed', c, 'added', w, 'ones', a)
    else:
        print(GEN, end='')
