"""Tail.lean helper: the A- and E-send of each of the 9 phases of the 3-word end counter, cut where the head leaves
the counter to the right. Every exit is in F and every return in C (a trip through the tail), except the A-send at
phase 7 (the carry, Carry.lean). Prints the generated Lean block; --check compares it with lean/Tail.lean."""
import sys, os
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
PK = [''.join(str((x >> k) & 1) for k in range(12)) for x in [2595, 2995, 3003, 2851, 2611, 2619, 2979, 2867, 2875]]
def L_(s): return '[' + ', '.join('true' if c == '1' else 'false' for c in s) + ']'
def seg(t, h, st):
    n = 0
    while 0 <= h < 12:
        t[h], d, st = T[(st, t[h])]; h += d; n += 1
    return h, st, n
defs, names, out = [], {}, []
def wn(s):
    if s in PK: return 'pk 3 %d' % PK.index(s)
    if s not in names:
        names[s] = 'U%d' % len(names); defs.append('def %s : List Bool := %s' % (names[s], L_(s)))
    return names[s]
summary = []
for i in range(9):
    for s0 in 'AE':
        if (i, s0) == (7, 'A'): continue
        t = [int(c) for c in PK[i]]; h, st, n = seg(t, 0, s0); pcs = []; cur = None
        while h == 12:
            assert st == 'F'
            Xr = ''.join(map(str, t))[::-1]; pcs.append((cur, 'F', Xr, n))
            h, st, n = seg(t, 11, 'C'); cur = Xr
        assert h == -1 and st == 'D'
        P2 = ''.join(map(str, t)); pcs.append((cur, 'D', P2, n)); j = len(pcs) - 1
        nm = 'send%d%s' % (i, s0)
        for k, (c, kind, res, n) in enumerate(pcs):
            a = ('⟨L, app (pk 3 %d) R, .%s⟩' % (i, s0)) if c is None else ('(onL (app (%s) L) R .C)' % wn(c))
            b = ('⟨app (%s) L, R, .F⟩' % wn(res)) if kind == 'F' else ('onL L (app (%s) R) .D' % wn(res))
            out.append('theorem %s_%d (L R : Tape) : steps %d %s = some (%s) := rfl' % (nm, k, n, a, b))
        Ts = ' '.join('T%d' % k for k in range(j + 1))
        hyps = ''.join(' (h%d : Trip T%d T%d)' % (k + 1, k, k + 1) for k in range(j))
        def pr(k):
            if k == j: return 'R_of (%s_%d _ _) (Reaches.refl _)' % (nm, k)
            return 'R_of (%s_%d _ _) ((h%d _).trans (%s))' % (nm, k, k + 1, pr(k + 1))
        doc = 'no trip: the tail is untouched' if j == 0 else '%d trip(s) through the tail' % j
        out.append('/-- Phase %d, %s-send: %s. -/\ntheorem %s %s%s :\n    RB .%s (app (pk 3 %d) T0) (app (%s) T%d) := by\n  intro L\n  obtain ⟨k, hk⟩ := (%s : Reaches ⟨L, app (pk 3 %d) T0, .%s⟩ (onL L (app (%s) T%d) .D))\n  exact ⟨k, .D, Or.inr rfl, hk⟩'
                   % (i, s0, doc, nm, ('(%s : Tape)' if j == 0 else '{%s : Tape}') % Ts, hyps, s0, i, wn(P2), j, pr(0), i, s0, wn(P2), j))
        summary.append((i, s0, j, PK.index(P2) if P2 in PK else wn(P2)))
GEN = '\n'.join(defs) + '\n\n' + '\n'.join(out) + '\n'
if __name__ == '__main__':
    if '--check' in sys.argv:
        src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Tail.lean')).read()
        assert GEN in src, 'lean/Tail.lean does not contain the generated step lemmas'
        print('Tail.lean matches the generator;', ', '.join('%d%s:%s trips->%s' % s for s in summary))
    else:
        print(GEN, end='')
