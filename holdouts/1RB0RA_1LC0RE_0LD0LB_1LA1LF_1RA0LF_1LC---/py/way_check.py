"""Check a way to a halt written by c/reach.cpp, with the plain run-length simulator rsim.py.

Every line of the file is a tape: "state head | runs left of the head | runs right of it", nearest runs next to the bars,
a length of T or more standing for all lengths of T or more with the same remainder mod M.  Checked for every line: the
machine goes on from it to the next line, where before every move the long runs may be given other lengths that they
stand for; the first line is the blank tape, and the last one goes on to a halt.  So a set of tapes that contains the blank tape, is
closed under the machine, and sees a length of T or more only through its remainder mod M contains a halting tape.

usage: python3 py/way_check.py FILE T [M]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rsim import Sim  # noqa: E402

FILE, T = sys.argv[1], int(sys.argv[2])
M = int(sys.argv[3]) if len(sys.argv) > 3 else 4


def parse(line):
    a, left, right = line.split("|")
    st, h = a.split()
    return "ABCDEF".index(st), int(h), [int(x) for x in left.split()], [int(x) for x in right.split()]


def concrete(tape, addl, addr):
    """A simulator on one tape the line stands for: M * addl cells more in every long run on the left, addr on the right."""
    s = Sim()
    s.st, s.h, left, right = tape
    b = 1                                           # the first cell that is not blank
    for n in left:
        s.L.append([b, n + (M * addl if n >= T else 0)])
        b ^= (n - 1) & 1
    e = 1                                           # the last cell that is not blank
    for n in reversed(right):
        b = e ^ ((n - 1) & 1)
        s.R.append([b, n + (M * addr if n >= T else 0)])
        e = b
    return s


def tape_of(s):
    left, right = [list(r) for r in s.L], [list(r) for r in s.R]
    if left and left[0][0] == 0:                    # visited cells that are blank again
        left[0][1] -= 1
    if right and right[0][0] ^ ((right[0][1] - 1) & 1) == 0:
        right[0][1] -= 1

    def f(r):
        return [n if n < T else T + (n - T) % M for _, n in r if n]
    return s.st, s.h, f(left), f(right[::-1])


def one_move(tape):
    """The tapes (None: a halt) that one move leads to, the long runs as short as possible or longer, by side."""
    out = []
    for addl, addr in ((0, 0), (9, 9), (0, 9), (9, 0)):
        s = concrete(tape, addl, addr)
        t = tape_of(s) if s.step() else None
        if t not in out:
            out.append(t)
    return out


def goes_on(tape, nxt):
    """nxt is the next tape, or None for a halt."""
    front = [tape]
    for _ in range(100):
        front = [u for t in front for u in one_move(t)]
        if nxt in front:
            return True
        front = [t for t in front if t is not None]
    return False


tapes = [parse(x) for x in open(FILE)]
assert tapes[0] == (0, 0, [], []), "does not start on the blank tape"
bad = [i for i, t in enumerate(tapes) if not goes_on(t, tapes[i + 1] if i + 1 < len(tapes) else None)]
print("%d tapes, longest %d runs; %s" % (len(tapes), max(len(t[2]) + len(t[3]) for t in tapes),
      "every step holds and the last one halts" if not bad else "%d steps fail, first at line %d" % (len(bad), bad[0] + 1)))
sys.exit(1 if bad else 0)
