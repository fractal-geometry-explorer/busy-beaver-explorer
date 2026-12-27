"""Write lean/OneUnit.lean: the closed system of a single unit (onebody.py), each arrival of the head as a window rule.
usage: python3 genunit.py out.lean"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import onebody
from macro import T
S = 'ABCDEF'; PAD = 24
ll = lambda c: '[' + ', '.join('true' if x else 'false' for x in c) + ']'
st = lambda c: ''.join(map(str, c))
seen, halts, far, edges, left = onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)
assert not halts and not far and not left and len(seen) == 25
out = []; n = 0; mx = 0
for c, side in sorted(seen, key=lambda x: (x[1], len(x[0]), x[0])):
    for key, lab in onebody.arrivals(c):
        if lab[0] != side: continue
        cells, hp, s, _, _ = key; vlo, vhi, pex, s2, ex, steps, ivs = onebody.step(key)
        assert all((o, ex) in seen for _, o in ivs)
        t = list(cells)
        for _ in range(PAD): t.insert(0, 1 - t[0]); t.append(1 - t[-1])
        p0 = PAD + hp; q = t[:]; p = p0; z = s; a = b = p0
        for _ in range(steps):
            w = T[(z, q[p])]; q[p] = w[0]; p += w[1]; z = w[2]; a = min(a, p); b = max(b, p)
        assert p == PAD + pex and z == s2
        # the window: the cells visited, the cluster before and the clusters after, one background cell around each
        a = min([a, PAD + 2] + [PAD + x - 1 for x, o in ivs]); b = max([b, PAD + 3 + len(c)] + [PAD + x + len(o) for x, o in ivs])
        n += 1; mx = max(mx, steps)
        after = ' and '.join('`%s`' % st(o) for _, o in ivs) or 'no unit (plain background)'
        out.append('''/-- Unit `%s`, head arriving from the %s in state %s: after %d steps it leaves to the %s, and %s is left. -/
theorem unit_%s_%s (L R : Tape) :
    steps %d ⟨app %s L, app %s R, .%s⟩ =
      some ⟨app %s L, app %s R, .%s⟩ := rfl
''' % (st(c), 'left' if side == 'L' else 'right', S[s], steps, 'left' if ex == 'L' else 'right', after, st(c), side + S[s], steps,
       ll(t[a:p0][::-1]), ll(t[p0:b + 1]), S[s], ll(q[a:p][::-1]), ll(q[p:b + 1]), S[s2]))
hdr = '''import Machine

/-!
# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB: a single unit is a closed system

A unit alone in alternating background, met by the travelling head again and again.  The head comes back on the side
where it left.  From the right it can arrive in one state only (the background fixes it), from the left in two.
Starting from the unit `11100` with the head on its left, exactly 25 pairs (unit, side of the head) occur, and these
are their %d meetings, each on a window that holds the unit before and everything that is left after.  In each of them
the head leaves again, and every unit that is left, with the side where the head left, is one of the 25 pairs: so a
unit that meets no other unit never halts, whatever the phases in which the head arrives.  Each rule is proved here
by `rfl` (kernel); that the 25 pairs are closed under the rules is read off the table by `units/genunit.py`, which
generated this file.
-/

namespace H138104
open TM

set_option maxRecDepth 100000

''' % n
open(sys.argv[1], 'w').write(hdr + '\n'.join(out) + '\nend H138104\n'); print('rules', n, 'max steps', mx)
