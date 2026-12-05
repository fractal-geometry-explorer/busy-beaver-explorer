"""Write lean/Gliders.lean: the visits of the head to each glider shape of the particle model (py/particles.py),
as theorems about the machine, generated with bbtools.symtm.prove and checked by Lean's kernel.

Each theorem starts with state A on the leftmost cell, the left end `0 0 0 1 1 0 0`, a+1 background words
1^8 00, the glider, b+2 words, and then either an unknown tape R (the glider turns the head back), a glider 1^16 00
that turns it back (the glider lets the head through), or the right end 1^12 (an odd return).  It ends at the next
return of the head to the left end (for an odd return: the fourth visit of state A to the left end, after the new
glider is born), for every a and b, with the exact number of steps.

usage: python3 holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/gliders_lean.py   (rewrites lean/Gliders.lean)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import particles as P  # noqa: E402
import sweeps  # noqa: E402

W, PRE = P.W, P.PRE
SHAPES = {   # name: (cells, what the model calls it)
    "g0": ("1" * 16 + "00", "16.2"), "g1": ("111100" + "1" * 12 + "00", "4.2 12.2"), "g2": ("1" * 20 + "00", "20.2"),
    "g3": ("111100111100", "4.2 4.2"), "g4": ("1" * 12 + "00", "12.2"), "g5": ("11110000111100", "4.4 4.2"),
    "g6": ("111100", "4.2"),
    "h1": ("11110011001100", "4.2 2.2 2.2"), "h2": ("1" * 10 + "00110" + "0", "10.2 2.2"), "h3": ("11111100", "6.2"),
    "h4": ("1" * 8 + "0000111100", "8.4 4.2"),
}


def sim(cells, rets, keep):
    pad = 30
    tape = [int(x) for x in "0" * pad + cells + "0" * 80]
    st = {"mn": pad, "r": 0, "in": False}

    def stop(c, p, s, k):
        if p >= pad + 10:
            st["in"] = True
        st["mn"] = min(st["mn"], p)
        if st["in"] and s == 0 and p == st["mn"]:
            st["r"] += 1
            if st["r"] == rets:
                return "RET"
        return None

    c, p, s, k, mx, r = P.run_window(tape, pad, 0, stop)
    return "".join(map(str, c[p:pad + len(cells)])) if keep else "".join(map(str, c[p:])).rstrip("0")


def tokens(s):
    """A cell string from the left end: literals and ('W', n) for runs of background words."""
    assert s.startswith(PRE)
    rest, toks, lit, i = s[len(PRE):], [], "", 0
    while i < len(rest):
        if rest.startswith(W, i):
            n = 0
            while rest.startswith(W, i):
                n += 1
                i += 10
            if lit:
                toks.append(lit)
                lit = ""
            toks.append(("W", n))
        else:
            lit += rest[i]
            i += 1
    if lit:
        toks.append(lit)
    return toks


def text(toks):
    out = []
    for t in toks:
        if isinstance(t, tuple):
            v, k = t[1], t[2]
            out.append(f"(1111111100)^{v if k == 0 else f'{v}+{k}' if v else k}")
        else:
            out.append(" ".join(t))
    return " ".join(out)


def symbolic(make_cells, rets, keep, vars_):
    """End configuration for every a (and b): run two instances and see which word runs grow with which variable."""
    ts = []
    for a, b in ((2, 3), (3, 5)):
        ts.append(tokens(sim(make_cells(a, b), rets, keep)))
    out = []
    for x, y in zip(*ts):
        if isinstance(x, tuple):
            d = y[1] - x[1]
            if d == 1 and "a" in vars_:
                out.append(("W", "a", x[1] - 2))
            elif d == 2 and "b" in vars_:
                out.append(("W", "b", x[1] - 3))
            elif d == 0:
                out.append(("W", "", x[1]))
            else:
                raise ValueError((x, y))
        else:
            assert x == y
            out.append(x)
    return text(out)


def rule(name, doc, D, tail, rets, right):
    sp = lambda s: " ".join(s)
    start = f"0^inf A> {sp(PRE)} (1111111100)^a+1 {sp(D)} (1111111100)^b+2 {sp(tail)} {'R' if right else '0^inf'}"
    end = (f"0^inf A> {sp(PRE)} " + symbolic(lambda a, b: PRE + W * (a + 1) + D + W * (b + 2) + tail, rets, right, "ab")
           + (" R" if right else " 0^inf"))
    return (name, doc, start.replace("  ", " "), end)


def end_rule(name, doc, E, rets):
    sp = lambda s: " ".join(s)
    start = f"0^inf A> {sp(PRE)} (1111111100)^a+1 {sp(E)} 0^inf"
    end = f"0^inf A> {sp(PRE)} " + symbolic(lambda a, b: PRE + W * (a + 1) + E, rets, False, "a") + " 0^inf"
    return (name, doc, start, end)


def rules():
    out = []
    for nm in ["g0", "g1", "g3", "g5", "g6", "h1", "h2", "h4"]:
        D, sh = SHAPES[nm]
        out.append(rule(f"{nm}_turn", f"The glider {nm} (`{sh}`) turns the head back and becomes the next shape of its "
                        "cycle; the tape beyond it is not read.", D, "", 1, True))
    for nm in ["g2", "g4", "h3"]:
        D, sh = SHAPES[nm]
        out.append(rule(f"{nm}_pass", f"The glider {nm} (`{sh}`) lets the head through; the head turns at the next "
                        "glider (here g0) and on the way back leaves the next shape of the cycle.", D,
                        SHAPES["g0"][0] + W, 1, True))
    for nm in ["g2", "g4"]:
        D, sh = SHAPES[nm]
        out.append(rule(f"{nm}_pass_odd", f"An odd return: the head passes the glider {nm} (`{sh}`), reaches the right "
                        "end `1^12`, which grows by 3 cells; the return sweep comes back shifted by 3 cells, leaves the "
                        "glider in another shape (g3, or h1 for g4), and at the left end a new glider g1 is born "
                        "(the fourth visit of state A to the left end).", D, "1" * 12, 4, False))
    out.append(end_rule("end_carry", "The right end `1^12` reached: it grows by 3 cells and leaves g6 next to the word "
                        "`1^4`; the return is odd and the left end emits a new glider g1.", "1" * 12, 4))
    out.append(end_rule("end_absorb", "The right end `1^4 00 1^4` (g6 next to `1^4`) turns the head back and becomes "
                        "`1^12` again.", "111100" + "1111", 1))
    return [tuple(r) + ({"rotate": True},) for r in out]


if __name__ == "__main__":
    t = sweeps.rules_lean(P.M, "H3389", rules(),
                          "Glider visits of " + P.M + " (the particle model of `py/particles.py`), generated by "
                          "`py/gliders_lean.py` with `bbtools.symtm.prove`; do not edit by hand.")
    with open(os.path.join(HERE, "..", "lean", "Gliders.lean"), "w") as f:
        f.write(t)
