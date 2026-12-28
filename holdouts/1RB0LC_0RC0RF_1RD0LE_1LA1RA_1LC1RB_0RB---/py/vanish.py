"""Generate ../lean/VanishData.lean: a short gate between two long gates is used up when the marker comes in.

usage: python3 vanish.py > ../lean/VanishData.lean      (1 s)

The part behind the front is A | short gate | B | rest: A = (0010)^n 0 f, the short gate 0010 0 g, B = (0010)^m 0 b.  If n + f is
odd, the marker coming to A leaves the short gate without a word, and after 4 or 8 visits A and B are one gate
(short_gate.py).  If n + f is even, the short gate stays without a word until the marker comes to it (lean/UsedUp.lean).  What one visit from the left does is a WALK here.  It is found as in front_change.py: small examples
cell by cell, the front of the rest as linear forms, rules on blocks and loops between the visits to the rest, and hints
for the checks of lean/Walk.lean.  Nothing here has to be right for the proof.
"""
import re
import sys

from front_change import (LOOPS, STOP, TABLE, Rules, as_rule, base, compress, counts, fit, flat, hints, ops_text, runs_text, segs_text,
                          shift, show, side, steps_of, sweeps_text, tables_text, tokens, wrap)
from bbtools.symtm import Config, ProofError
from tick import M

W = "0010"
SHORT_LOOPS = LOOPS[:2] + [
    (["1011", "1", "0", "0", "0111", "0", "1", "1", "0", "1", "0", "1", "1", "0"], "(1011)^a+1 100 (0111)^b+1 011010110", 4, (1, 1), None)]


def walk(X):
    """One visit `L 1 B> X rest`: the visits to the rest as in `front_change.visits`, and Y in `L C> 1 1 Y rest`."""
    left, right, state, out = [1], [int(x) for x in reversed(X)], "B", []
    for _ in range(10 ** 6):
        if state == "B" and left[-1] == 1 and left[-4:] != [0, 1, 1, 1]:
            r = "".join(map(str, reversed(right)))
            if r in ("0010", "001010"):
                left.pop()
                out.append(("".join(map(str, left)), "visit" if r == W else "mark"))
                right, state = [int(x) for x in reversed("11010")], "C"
        if not right:
            right = [0, 1, 0, 0]
        write, move, state = TABLE[state, right.pop()]
        if move == "R":
            left.append(write)
            continue
        right += [write, left.pop()]
        if not left:
            r = "".join(map(str, reversed(right)))
            assert state == "C" and r.startswith("11")
            return out, r[2:]
    raise ValueError(X)


def right_tokens(s):
    """Cells and runs of two or more words 0010."""
    out = []
    for x in re.split(r"((?:0010){2,})", s):
        out += [(W, len(x) // 4)] if x.startswith(W + W) and len(x) % 4 == 0 else list(x)
    return out


# ---- the walks ---------------------------------------------------------------------------------------------------------

def cross(r, f, g):
    """The marker comes to A with n = 4 c + r words; behind the short gate a rest that has lent its first word."""
    return lambda c, d: "001010" + W * (4 * c + r) + "0" + f + "010" + "0" + g + "010"


def small(cells):
    """A with n = c words, and then the cells that were left of the short gate."""
    return lambda c, d: W * c + cells


def merge(e, seam, end):
    """A with n = c words, the seam, B with m = 2 d + e words and what stands behind it."""
    return lambda c, d: W * c + seam + W * (2 * d + e - 1) + end


WALKS = [(f"cross{r}{f}{g}", cross(r, f, g)) for f in "01" for r in range(4) if (r + int(f)) % 2 for g in "01"]
WALKS += [(f"empty{i}", small(x)) for i, x in enumerate(("00000010", "00110010", "00011010", "01001110", "00001110", "00111110"))]
WALKS += [(f"wait{i}", small(x)) for i, x in enumerate(("00001010", "00111010"))]
WALKS += [(f"{name}{e}", merge(e, seam, end)) for name, seam, end in
          (("joinA0", "1010", "00010"), ("joinA1", "1010", "01010"), ("joinM", "001010", "0101010"), ("joinW", "001010", "0000010")) for e in (0, 1)]
# the short gate gives off its last word, and stays as `0 g`
WALKS += [(f"down{r}{f}{g}", cross(r, f, g)) for f in "01" for r in range(4) if (r + int(f)) % 2 == 0 for g in "01"]
WALKS += [(f"{name}{g}", small(x + f"0{g}010")) for name, x in (("hand", "0001110"), ("clear", "0101010"), ("turn", "0001010")) for g in "01"]


def edge(before, after, wrap_before, wrap_after, sweeps, whole):
    """A stretch at the start or at the end of a walk: its rule text, the hints and the forms for its letters."""
    for off in (1, 2, 3, 4, 5, 6, 8):
        got = as_rule(before, after, off)
        try:
            return got[:2] + (hints(sweeps, wrap_before(got[0]), wrap_after(got[1]), whole=whole, apart=2 if whole else 0), got[2])
        except (ProofError, ValueError, AssertionError, IndexError):
            continue
    raise ValueError((before, after))


def right_side(text):
    return side(Config.parse(f"L A> {text} R").right, False)


def left(text):
    return side(list(reversed(Config.parse(f"L {text} B> 0 R").left)), True)


def groups(kind, steps, found):
    """What the rest gets: groups of words off and visits (a form), the marker between them (`path` in lean/FrontPath.lean)."""
    out = [(0, (0, 0, 0))]

    def add(k, t):
        out[0] = (out[0][0] + k, tuple(x + y for x, y in zip(out[0][1], t)))
    for step in reversed([(".piece", kind, None)] + [(s[0], found[s[1]][2] if s[0] == ".piece" else None, s[2]) for s in steps]):
        if step[0] == ".loop":
            add(0, step[2][3])
        elif step[1] == "mark":
            add(1, (0, 0, 0))
            out.insert(0, (0, (0, 0, 0)))
        else:
            add(int(step[1] == "word"), (1, 0, 0))
    return out


HEAD = f"""import Walk

/-! The visits by which a gate of one word between two long ones vanishes, for {M}: data for the checks of
`Vanish.lean`.  Generated by `py/vanish.py`; do not edit by hand. -/

namespace H104920.Vanish

open TM

local notation "O" => false
local notation "I" => true
"""


def main():
    rules, sweeps, walks, edges = Rules("L"), [], [], {"entry": [], "exit": [], "still": []}

    def number(kind, x):
        if x not in edges[kind]:
            edges[kind].append(x)
        return edges[kind].index(x)
    for name, build in WALKS:
        shapes = []

        def example(c, d):
            V, Y = walk(build(c, d))
            X, Y = right_tokens(build(c, d)), right_tokens(Y)
            shapes.append((X, Y))
            return V, counts(X) + counts(Y)
        path, numbers = fit(example)
        numbers = iter(numbers)
        X, Y = [flat([t if isinstance(t, str) else (t[0], next(numbers)) for t in T]) for T in shapes[0]]
        enter, leave = (lambda s: f"L 1 B> {s} 0 0 R"), (lambda s: f"L C> 1 1 {s} 0 0 R")
        if not path:
            a, b, ops, args = edge(X, Y, enter, leave, sweeps, True)
            number("still", (a, b, ops))
            continue
        kind = path[0][1]
        a, b, ops, args = edge(X, flat(path[0][0]), enter, lambda s: f"L {s} {STOP[kind]}", sweeps, True)
        i = number("entry", (a, b, ops, kind))
        steps = steps_of(rules, SHORT_LOOPS, path)
        a, b, ops, args2 = edge(flat(path[-1][0]), Y, lambda s: f"L {s} C> 1 1 0 1 0 0 0 R", leave, sweeps, False)
        walks.append((name, i, args, steps, number("exit", (a, b, ops)), args2, groups(kind, steps, rules.found)))
    out = tables_text(rules, SHORT_LOOPS, sweeps)
    for i, (a, b, ops, kind) in enumerate(edges["entry"]):
        out.append(f"/-- `L 1 B> {show(a)}` to the first visit, with `L {show(b)}` -/\ndef entry{i} : Entry :=\n"
                   + wrap(f"⟨.{kind}, {runs_text(right_side(a))}, {runs_text(left(b))}, {ops_text(ops)}⟩"))
    for i, (a, b, ops) in enumerate(edges["exit"]):
        out.append(f"/-- from the last visit, with `L {show(a)}`, to `L C> 11 {show(b)}` -/\ndef exit{i} : Exit :=\n"
                   + wrap(f"⟨{runs_text(left(a))}, {runs_text(right_side(b))}, {ops_text(ops)}⟩"))
    for i, (a, b, ops) in enumerate(edges["still"]):
        out.append(f"/-- `L 1 B> {show(a)}` to `L C> 11 {show(b)}`, without a visit to the rest -/\ndef still{i} : Exit :=\n"
                   + wrap(f"⟨{runs_text(right_side(a))}, {runs_text(right_side(b))}, {ops_text(ops)}⟩"))
    for k in edges:
        name = {"entry": "entries", "exit": "exits", "still": "stills"}[k]
        out.append(f"def {name} : List {'Entry' if k == 'entry' else 'Exit'} := [" + ", ".join(f"{k}{i}" for i in range(len(edges[k]))) + "]")
    for group in ("cross", "empty", "wait", "join", "down", "hand", "turn"):
        part = [x for x in walks if x[0].startswith(group)]
        least = base([l for x in part for l in x[2] + x[5] + [l for s in x[3] for l in s[2]] + [t for _, t in x[6]]])
        print(group, "c and d from", least, file=sys.stderr)
        for name, i, args, steps, j, args2, gs in part:
            def forms(ls):
                return "[" + ", ".join(str(shift(l, least)) for l in ls) + "]"
            segs = "[]" if not steps else "[\n" + segs_text(steps, least) + "]"

            def visits(l):  # `path` adds only what there is
                l = shift(l, least)
                return l if any(l[1:]) else [x for x in l[:1] if x]
            out.append(f"def {name} : Walk :=\n  ⟨{i}, {forms(args)}, {segs}, {j}, {forms(args2)},\n    ["
                       + ", ".join(f"({k}, {visits(t)})" for k, t in gs) + "]⟩")
    out.append("def walks : List Walk :=\n" + wrap("[" + ", ".join(x[0] for x in walks) + "]"))
    sys.stdout.write("\n\n".join([HEAD.rstrip("\n"), sweeps_text(sweeps)] + out) + "\n\nend H104920.Vanish\n")


if __name__ == "__main__":
    main()
