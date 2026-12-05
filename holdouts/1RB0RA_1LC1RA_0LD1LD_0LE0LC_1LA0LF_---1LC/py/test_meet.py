"""Tests of py/meet.py (the table of rules at left turns).
python3 holdouts/<M>/py/test_meet.py

1. `canon` keeps the cells and is idempotent, on random run lists;
2. the frames `c/macro.c emit` prints for the first 2*10^6 steps are the plain simulator's tapes at those steps
   (cell for cell, both sides), and each one is the end of the rule that matched the frame before (the rule's end
   configuration, with the values of its variables, equals the next frame cell for cell), unless a phase jump
   came in between.
"""
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import meet  # noqa: E402
from meet import canon, parse_frame, Table, match  # noqa: E402
from bbtools.symtm import Rep, Ctx, Blank  # noqa: E402

CELLS = {'Z': '0', 'O': '1', 'T': '10'}


def bits(runs):
    return ''.join(CELLS[k] * n for k, n in runs)


def test_canon():
    rnd = random.Random(1)
    for _ in range(3000):
        rs = [(rnd.choice('ZOT'), rnd.choice([1, 1, 1, 2, 2, 3, 4, 5, 9])) for _ in range(rnd.randint(1, 9))]
        c = canon(rs)
        assert bits(c) == bits(rs), (rs, c)
        assert canon(c) == c, (rs, c)
        assert all(n >= 2 for k, n in c if k == 'T')
        assert all(a[0] != b[0] for a, b in zip(c, c[1:])), c


def plain_tapes(steps):
    """tape (left cells, right cells from the head) right after each E0 step, up to `steps`."""
    tb = meet.m.table
    tape, pos, st = {}, 0, 0
    out = {}
    for n in range(1, steps + 1):
        b = tape.get(pos, 0)
        w, d, s = tb[st][b]
        tape[pos] = w
        pos += d
        if st == 4 and b == 0:
            cells = [k for k, v in tape.items() if v] + [pos]
            lo, hi = min(cells), max(cells)
            out[n] = (''.join(str(tape.get(i, 0)) for i in range(lo, pos)).lstrip('0'),
                      ''.join(str(tape.get(i, 0)) for i in range(pos, hi + 1)).rstrip('0'))
        st = s
    return out


def inst(tokens, vals):
    out = []
    for t in tokens:
        if isinstance(t, int):
            out.append(str(t))
        elif isinstance(t, Rep):
            n = t.n.k + sum(a * vals[v] for v, a in t.n.c.items())
            out.append(''.join(map(str, t.word)) * n)
        else:
            assert isinstance(t, (Ctx, Blank))
    return ''.join(out)


def same(a, b):
    """two frames (left, lend, right, rend) agree: equal sides where both are complete, else the shorter one is the
    part nearest the head of the other."""
    (l1, f1, r1, g1), (l2, f2, r2, g2) = a, b
    if f1 and f2:
        ok = l1 == l2
    else:
        ok = l1.endswith(l2) if len(l1) >= len(l2) else l2.endswith(l1)
    if g1 and g2:
        ok &= r1 == r2
    else:
        ok &= r1.startswith(r2) if len(r1) >= len(r2) else r2.startswith(r1)
    return ok


def test_frames(steps=2 * 10 ** 6):
    meet.build_macro()
    plain = plain_tapes(steps)
    tab = Table.load()
    p = subprocess.run([meet.MACRO, f"={steps}", "emit"], capture_output=True, text=True, check=True)
    pred, checked, jumps, vsplain = None, 0, 0, 0
    for line in p.stdout.splitlines():
        if not line.startswith("F"):
            continue
        n, j, (L, lend), (R, rend) = parse_frame(line)
        left, right = bits(L), bits(R)
        if lend:
            left = left.lstrip('0')
        if rend:
            right = right.rstrip('0')
        if j:
            jumps += 1
            pred = None
            continue
        if n in plain:                      # not right after a phase jump
            vsplain += 1
            assert same((left, lend, right, rend), (plain[n][0], True, plain[n][1], True)), n
        if pred is not None:
            assert same((left, lend, right, rend), pred), (n, left[-60:], right[:60], pred[0][-60:], pred[2][:60])
            checked += 1
        c = tab.find(L, lend, R, rend)
        assert c is not None, n
        v = match(c, L, lend, R, rend)
        # the rule's end, with the cells beyond the pattern (none here: both sides end within the pattern or
        # continue as given)
        lrest = bits(L[:len(L) - len(c.lp)])
        rrest = bits(R[len(c.rp):])
        pl, pr = lrest + inst(c.fin.left, v), inst(c.fin.right, v) + rrest
        pred = (pl.lstrip('0') if lend else pl, lend, pr.rstrip('0') if rend else pr, rend)
    assert checked > 150 and vsplain > 150, (checked, vsplain)
    print(f"frames: {vsplain} equal to the plain simulator's tape, {checked} rule applications checked cell for "
          f"cell, {jumps} phase jumps")


if __name__ == "__main__":
    test_canon()
    print("canon: ok")
    test_frames()
    print("ALL OK")
