"""The 64-sweep cycle of the low part of 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA, as Lean theorems.

usage: python3 py/cycle64.py        writes lean/Cycle64.lean (checked by lean/check.sh)

The low part is the tape up to separator 6:   n0 S1 n1 S2 n2 S3 n3 S4 n4 S5 n5 S6   (blocks of 011 and separators),
followed by the long block n6.  `py/walls.py cycle 6 1024 64` finds that it returns to the same state every 64
sweeps.  This script proves each piece of that cycle for every length of the long blocks: n0 = 2a+4 or 2a+5,
n2 = 2b+4 or 2b+5 (a, b any natural numbers), and any tape R beyond the first four blocks of n6.  A piece is a run

  * from the start of a sweep (head in D at the left end), or from the wall coming back through n6
    (D on the first of two 1s, four blocks 100 on its left, two blocks 011 and any tape R on its right),
  * to the end of the sweep (D at the left end again), or to the wall leaving through n6
    (A or D at the far side of the four blocks, about to read R).

The pieces are found by the symbolic simulator `tools/py/bbtools/symtm.py` and proved from `rfl` steps and the
crossing lemmas; Lean's kernel is the judge.  The script also checks, on numbers, that the state at the end of each
sweep is the state the next sweep's theorem starts from (same separators and short blocks, same parities), so the
64 sweeps close up.  `py/cycle64glue.py` composes the pieces into one theorem in Lean, with the condition that the tape
beyond n6 hands the wall back as the left-going wave as a hypothesis.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
sys.path.insert(0, HERE)
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import Blank, Config, Ctx, Rep, prove_trace, rules_file, run  # noqa: E402
import walls  # noqa: E402

M = "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA"
NS = "H26127"
T0, P, J = 1024, 64, 6
A, D = 0, 3


def block(n, v):
    return "(011011)^%s+2" % v + (" 011" if n % 2 else "")


def start_string(t):
    n0, d1, n1, d2, n2, d3, n3, d4, n4, d5, n5, d6 = t
    lit = lambda n: " ".join(["011"] * n)
    cells = lambda d: " ".join(d)
    return " ".join(["0^inf D>", block(n0, "a"), cells(d1), lit(n1), cells(d2), block(n2, "b"), cells(d3), lit(n3),
                     cells(d4), "(011011)^%d" % (n4 // 2) + (" 011" if n4 % 2 else ""), cells(d5), lit(n5),
                     cells(d6), "011 011 011 011 R"])


def instantiate(tokens, env):
    out = []
    for t in tokens:
        if isinstance(t, Rep):
            out += list(t.word) * int(t.n.subs(env))
        elif isinstance(t, int):
            out.append(t)
    return "".join(map(str, out))


def low_state(tk):
    """Separators and short blocks exact, long blocks by parity."""
    return tuple(x if isinstance(x, str) or x < 50 else x % 2 for x in tk[:2 * J])


def collect(on_piece=None):
    """The 64 sweeps: [(low part at the start, [(name, start, end) of each piece], low part at the end, for a = 3, b = 4)]."""
    m = Machine.parse(M)
    real = walls.Sim()
    for _ in range(T0):
        real.sweep()
    cut = walls.Cut(walls.lift(real.right_tokens()[:2 * J]) + [walls.BIG])
    data, env = [], {"a": 3, "b": 4}
    at_end = lambda c: not c.steps.is_zero() and c.state == D and c.left == [Blank()]
    at_exit = lambda c: not c.steps.is_zero() and c.state in (A, D) and c.right == [Ctx("R")]
    stop = lambda c: at_end(c) or at_exit(c)
    for j in range(P):
        t = cut.right_tokens()[:2 * J]
        cfg = Config.parse(start_string(t))
        k, pieces = 0, []
        while True:
            name = "sweep%02d" % j + ("" if k == 0 else "_back%d" % k)
            trace = []
            fin = run(m, cfg.copy(), stop, trace=trace)
            what = ("the wall leaves through n6 in state %s" % "ABCDEF"[fin.state]) if at_exit(fin) \
                else "the sweep ends with D at the left end"
            src = "Sweep %d of the cycle (sweep number %d mod 64)" % (j, (T0 + j) % P) if k == 0 \
                else "Sweep %d, the wall back from beyond n6 for the %s time" % (j, ["first", "second", "third", "fourth"][k - 1])
            doc = "%s; low part %s (n0 = 2a+%d, n2 = 2b+%d): %s." % (
                src, " ".join("n" if isinstance(x, int) and x > 50 else str(x) for x in t), 4 + t[0] % 2, 4 + t[4] % 2, what)
            pieces.append((name, cfg, fin))
            if on_piece:
                on_piece(name, cfg, fin, trace, doc)
            if at_end(fin):
                break
            k += 1
            cfg = Config(fin.left, D, [1, 1, 0, 1, 1, 0, 1, 1, Ctx("R")])
        # closing check on numbers: the end of this sweep against the start of the next
        cut.sweep()
        nxt = cut.right_tokens()[:2 * J]
        got = walls.tok(instantiate(fin.right, env), walls.PR)
        big = lambda tk: [x if isinstance(x, str) or (i not in (0, 4)) else x % 2 for i, x in enumerate(tk[:2 * J])]
        want = big([x if isinstance(x, str) or x < 50 else x for x in nxt])
        assert big(got) == want, (j, got[:2 * J], nxt)
        data.append((t, pieces, got))
    assert low_state(cut.right_tokens()) == low_state(walls.lift(real.right_tokens())), "the cycle does not close"
    return data


def main():
    thms = []
    data = collect(lambda name, cfg, fin, trace, doc: thms.append(
        prove_trace(name, cfg, fin, trace, doc=doc, count_first=True, max_seg=48)))
    pieces, exits = len(thms), len(thms) - P
    table = [(j, got[0] - 10 - t[0] % 2, got[4] - 12 - t[4] % 2, len(ps) - 1) for j, (t, ps, got) in enumerate(data)]
    d0 = sum(r[1] for r in table)
    d2 = sum(r[2] for r in table)
    doc = __doc__.split("usage:")[0].strip().replace("as Lean theorems.", "piece by piece.") + f"""

{pieces} pieces: the {P} sweeps, and {exits} returns of the wall from beyond n6 (in the sweeps numbered
{", ".join(str((T0 + r[0]) % P) for r in table if r[3])} mod 64).  Over the cycle n0 grows by {d0} and n2 by {d2}; the separators,
the short blocks n1, n3, n5 and n4 come back to where they were.  Each theorem holds for all a, b and every tape R.
`Cycle64Glue.lean` composes them.

Generated by `py/cycle64.py` from symbolic runs (`tools/py/bbtools/symtm.py`)."""
    with open(os.path.join(HERE, "..", "lean", "Cycle64.lean"), "w") as f:
        f.write(rules_file("Machine", NS, thms, "# " + doc))
    print(f"{pieces} theorems ({P} sweeps, {exits} returns); n0 + {d0}, n2 + {d2} over the cycle; closing check passed")


if __name__ == "__main__":
    main()
