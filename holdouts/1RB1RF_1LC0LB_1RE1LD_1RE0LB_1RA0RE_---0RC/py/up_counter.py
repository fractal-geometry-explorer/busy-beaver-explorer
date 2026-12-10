"""UpCounter.lean generator: a walking defect `2 0` arriving at the up-counter shape `1011 ds 1011 X` (k <= 4).

The prefix is `1011 1000 1011 ds 1011`. Every time the head leaves it to the right it does so in C (checked: any
other state is a failure): that is one C-send into X (`CSendB`, back in B onto the last prefix cell). So each lemma
`uarr<i>` holds for every X, given the sends X receives in order (`Sq l X X'`, true = C-send, false = E-send).
All C-sends come before all E-sends; with `csn_up` and `ezw` the lowest digit of U stays 0.

Usage: python3 py/up_counter.py > block (the generated part of lean/UpCounter.lean), --check, --table."""
import sys, os, itertools
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
BW = ['0011', '0001', '0111']
def LB(s): return '[' + ', '.join('true' if c == '1' else 'false' for c in s) + ']'
def words(P): return [P[i:i+4] for i in range(0, len(P), 4)]

def segs(P, s_in, s_out):
    """One pass over P entered on its first cell in s_in until the head leaves to the left in s_out; leaving to the
    right is allowed only in C or E (a C-send or E-send into X, back in B)."""
    t = [int(c) for c in P]; h = 0; st = s_in; n = 0; cur = None; out = []; cs = []
    while True:
        if h < 0:
            if st != s_out: return ('exit', st)
            out.append((cur, 'L', ''.join(map(str, t)), n)); return ('ok', out, ''.join(map(str, t)), cs)
        if h == len(t):
            if st not in ('C', 'E'): return ('need', st)
            out.append((cur, st, ''.join(map(str, t))[::-1], n)); cs.append(st)
            h -= 1; st = 'B'; n = 0; cur = ''.join(map(str, t))[::-1]; continue
        o = T[(st, t[h])]
        if o is None: return ('halt', h, ''.join(map(str, t)))
        t[h], d, st = o; h += d; n += 1

defs = []; names = {}
def wn(s):
    if s not in names:
        names[s] = 'Uq%d' % len(names); defs.append('def %s : List Bool := %s' % (names[s], LB(s)))
    return names[s]

lem = []; table = []
def sql(sq): return '[' + ', '.join('true' if c == 'C' else 'false' for c in sq) + ']'
def chain(nm, P, r, evars, s_out='C'):
    _, sg, P2, cs = r
    for j, (cur, kind, w, n) in enumerate(sg):
        a = ('⟨L, app %s R, .F⟩' % wn(P)) if cur is None else ('(onL (app %s L) R .B)' % wn(cur))
        b = ('⟨app %s L, R, .%s⟩' % (wn(w), kind)) if kind in ('C', 'E') else ('onL L (app %s R) .%s' % (wn(w), s_out))
        lem.append('theorem %s_%d (L R : Tape) : steps %d %s = some (%s) := rfl' % (nm, j, n, a, b))
    def pr(j, k):
        if sg[j][1] == 'L': return 'R_of (%s_%d _ _) (Reaches.refl _)' % (nm, j)
        return 'R_of (%s_%d _ _) ((%s _).trans (%s))' % (nm, j, evars[k], pr(j + 1, k + 1))
    return pr(0, 0)

def tape_of(ws, X):
    i = 0
    while i < len(ws) and ws[i] == '1001': i += 1
    if i < len(ws) and ws[i] == '1011':
        j = i + 1
        while j < len(ws) and ws[j] in BW: j += 1
        ds2 = [BW.index(w) for w in ws[i+1:j]]
        rest = ''.join(ws[j:])
        inner = ('app %s %s' % (LB(rest), X)) if rest else X
        return 'twl (List.replicate %d 1) (app W1011 (bwl %s (%s)))' % (i, ds2, inner)
    return 'app %s %s' % (LB(''.join(ws)), X)

i = 0
for k in range(5):
    for ds in itertools.product(range(3), repeat=k):
        nm = 'uarr%d' % i; i += 1
        P = '1011' + '1000' + '1011' + ''.join(BW[d] for d in ds) + '1011'
        r1 = segs(P, 'F', 'C')
        assert r1[0] == 'ok', (ds, r1)
        r2 = segs(r1[2], 'F', 'C')
        assert r2[0] == 'ok', (ds, r2)
        sq = r1[3] + r2[3]; w1, w2 = len(r1[3]), len(r2[3])
        ev = ['e%d' % (j + 1) for j in range(w1 + w2)]
        p1 = chain(nm + 'a', P, r1, ev[:w1])
        p2 = chain(nm + 'b', r1[2], r2, ev[w1:])
        ws = words(r2[2])
        table.append((''.join(map(str, ds)) or '-', ''.join(sq) or '-', ' '.join(ws)))
        body = ''.join('  obtain ⟨Y%d, e%d, h⟩ := h.uncons%s\n' % (j + 1, j + 1, sq[j]) for j in range(w1 + w2))
        body += '  obtain rfl := h.eq0\n'
        body += '  exact Trips.succ (fun _ => %s)\n    (Trips.succ (fun _ => %s) (Trips.zero _))' % (p1, p2)
        lhs = 'twl [2, 0] (app W1011 (bwl %s (app W1011 X)))' % list(ds)
        lem.append('/-- up-counter %s: sends into X %s, after: %s. -/\ntheorem %s (X X\' : Tape) (h : Sq %s X X\') :\n'
                   '    Trips 2 (%s) (%s) := by\n%s' % (table[-1][0], table[-1][1], ' '.join(ws), nm, sql(sq), lhs,
                                                      tape_of(ws, "X'"), body))

# ---- the k = 0 shapes and the trip that comes back in B ----
# Sa: `1000 1101 1011` (three phases under trips); Sb: `1011 1101 1011`, whose trip comes back in B (`TripB`);
# Sc: `1000 0110 1101 1011` (two phases), what Sb leaves once the row word in front has absorbed the B (`TripB.row`);
# Sd: `1011 0110 1101 1011`, the k = 0 gadget shape, which trips and arrivals keep.
SH = [('sa0', '100011011011'), ('sa1', '100001011011'), ('sa2', '100111011011'), ('sb', '101111011011'),
      ('sc0', '1000011011011011'), ('sc1', '1001111011011011'), ('sd', '1011011011011011')]
def body_of(sq):
    b = ''.join('  obtain ⟨Y%d, e%d, h⟩ := h.uncons%s\n' % (j + 1, j + 1, sq[j]) for j in range(len(sq)))
    return b + '  obtain rfl := h.eq0\n'
ktable = []
for nm, P in SH:
    r = segs(P, 'F', 'C'); kind = 'Trip'; so = 'C'
    if r[0] != 'ok':
        r = segs(P, 'F', 'B'); kind = 'TripB'; so = 'B'
    assert r[0] == 'ok', (nm, r)
    sq = r[3]; ev = ['e%d' % (j + 1) for j in range(len(sq))]
    pf = chain(nm + 't', P, r, ev, so)
    ktable.append((nm, 'trip', kind, ''.join(sq) or '-', ' '.join(words(r[2]))))
    lem.append('/-- %s `%s`: a trip (%s), sends into X %s, after: `%s`. -/\ntheorem %s_trip (X X\' : Tape) (h : Sq %s X X\') :\n'
               '    %s (app %s X) (app %s X\') := by\n%s  exact fun _ => %s'
               % (nm, ' '.join(words(P)), kind, ''.join(sq) or '-', ' '.join(words(r[2])), nm, sql(sq), kind, wn(P), wn(r[2]), body_of(sq), pf))
    A = '1011' + '1000' + P
    r1 = segs(A, 'F', 'C'); assert r1[0] == 'ok', (nm, r1)
    r2 = segs(r1[2], 'F', 'C'); assert r2[0] == 'ok', (nm, r2)
    sq = r1[3] + r2[3]; ev = ['e%d' % (j + 1) for j in range(len(sq))]
    p1 = chain(nm + 'a', A, r1, ev[:len(r1[3])]); p2 = chain(nm + 'b', r1[2], r2, ev[len(r1[3]):])
    ktable.append((nm, 'arrival', 'Trips 2', ''.join(sq) or '-', ' '.join(words(r2[2]))))
    lem.append('/-- %s: a walking defect arriving, sends into X %s, after: `%s`. -/\ntheorem %s_arr (X X\' : Tape) (h : Sq %s X X\') :\n'
               '    Trips 2 (twl [2, 0] (app %s X)) (app %s X\') := by\n%s'
               '  exact Trips.succ (fun _ => %s)\n    (Trips.succ (fun _ => %s) (Trips.zero _))'
               % (nm, ''.join(sq) or '-', ' '.join(words(r2[2])), nm, sql(sq), wn(P), wn(r2[2]), body_of(sq), p1, p2))

# ---- arrivals during the up-counter's first overflows halt ----
# An arrival that leaves `1011 t^j 0000 1011` (19 of the 121 above) starts a top word that trips take
# 0000 -> 0110 -> 0001 within the next 2*3^j trips. A second arrival in that window halts for 19 of the 80 blocks
# (j <= 3), whatever X is: the head never leaves the prefix.
def halt_run(P):
    t = [int(c) for c in P]; h = 0; st = 'F'; n = 0
    while True:
        assert 0 <= h < len(t), 'left the prefix'
        o = T[(st, t[h])]
        if o is None: return n, ''.join(map(str, t[:h]))[::-1], ''.join(map(str, t[h:]))
        t[h], d, st = o; h += d; n += 1
htable = []; hi = 0
for top in ['0000', '0110']:
    for j in range(4):
        for ds in itertools.product(range(3), repeat=j):
            P = '1011' + ''.join(BW[d] for d in ds) + top + '1011'
            A = '1011' + '1000' + P
            r1 = segs(A, 'F', 'C')
            if r1[0] == 'ok':
                r2 = segs(r1[2], 'F', 'C')
                if r2[0] != 'halt': continue
                assert r1[3] == []
                H = r1[2]
            elif r1[0] == 'halt': H = A
            else: continue
            nm = 'tarr%d' % hi; hi += 1
            n, lf, rt = halt_run(H)
            htable.append((nm, top, ''.join(map(str, ds)) or '-', 'trip 2' if H != A else 'trip 1'))
            lem.append('theorem %s_eval (L R : Tape) : steps %d ⟨L, app %s R, .F⟩ = some ⟨app %s L, app %s R, .F⟩ := rfl'
                       % (nm, n, wn(H), LB(lf), LB(rt)))
            if H == A:
                lem.append('/-- An arrival at `%s X` halts in its first trip, for every X. -/\n'
                           'theorem %s (L X : Tape) : TM.Halts trans ⟨L, twl [2, 0] (app %s X), .F⟩ :=\n  ⟨%d, _, %s_eval L X, rfl⟩'
                           % (' '.join(words(P)), nm, wn(P), n, nm))
            else:
                p1 = chain(nm + 'a', A, r1, [])
                lem.append('/-- An arrival at `%s X` halts in its second trip, for every X. -/\n'
                           'theorem %s (X : Tape) : Trip (twl [2, 0] (app %s X)) (app %s X) ∧\n'
                           '    ∀ L, TM.Halts trans ⟨L, app %s X, .F⟩ :=\n  ⟨fun _ => %s, fun L => ⟨%d, _, %s_eval L X, rfl⟩⟩'
                           % (' '.join(words(P)), nm, wn(P), wn(H), wn(H), p1, n, nm))

GEN = '\n'.join(defs) + '\n\n' + '\n'.join(lem) + '\n'
if __name__ == '__main__':
    if '--check' in sys.argv:
        src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'UpCounter.lean')).read()
        assert GEN in src, 'lean/UpCounter.lean does not contain the generated block'
        print('UpCounter.lean matches the generator (%d arrivals)' % len(table))
    elif '--table' in sys.argv:
        for row in table: print(*row)
        for row in ktable: print(*row)
        for row in htable: print(*row)
    else:
        print(GEN, end='')
