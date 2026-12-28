"""Generate ../lean/ChangeData.lean: the paths of a change of the front in the run from state D.

usage: python3 front_change.py > ../lean/ChangeData.lean      (about a minute; the 16 cases go to stderr)

When the first gate has one word left, the run from the start form

    0^inf (1110)^K 1101 B> 001110 0010 0 (0010)^m 0 f f' ...        (K even; f f' the flag of the second gate)

comes back to the start form with K' = K + m + s words (lean/FrontChange.lean).  How this goes depends only on K % 8, m % 2
and the flag.  For each of these 16 cases the script

1. runs four small examples cell by cell and writes down the front at every visit to the part behind it, stretches that
   repeat as one entry (`compress`);
2. reads off the counts as linear forms in K // 8 and m // 2, the fourth example being the test (`fit`);
3. finds for each step from one visit to the next a rule on blocks (`Rules`); the 16 cases together need 32, and 5 loops;
4. writes the hints for the checks of lean/FrontPath.lean: which cells to fetch and which sweeps to use (`hints`).

Nothing here has to be right for the proof: Lean checks the pieces and the paths.  The table `cases` in
lean/FrontChange.lean (s, and the operations on the part behind) is written by hand from the output of `path`.
"""
import itertools
import re
import sys

from tick import M, prove
from bbtools.machine import Machine
from bbtools.symtm import Blank, Config, Ctx, ProofError, Rep, run, same_config

MACHINE = Machine.parse(M)
TABLE = {(q, b): None if s[3 * b:3 * b + 3] == "---" else (int(s[3 * b]), s[3 * b + 1], s[3 * b + 2])
         for q, s in zip("ABCDEF", M.split("_")) for b in (0, 1)}
CASES = list(itertools.product((0, 2, 4, 6), (0, 1), (0, 1)))
BASE_C, BASE_D = 8, 20       # the examples have K = 8 c + r, m = 2 d + e with c, d from here on


# ---- the examples ----------------------------------------------------------------------------------------------------

def behind(r):
    """The cells `r` from the head on, if they are copies of 0010 up to the end of the front: (marker in front?, copies)."""
    mark = r.startswith("001010")
    if mark:
        r = r[6:]
    return (mark, len(r) // 4) if r == "0010" * (len(r) // 4) else None


def visits(K, m, f):
    """The visits to the part behind the front, [(tape left of the head without its last 1, "visit" or "mark")], and K'."""
    left = [int(x) for x in "1110" * K + "1101"]
    right = [int(x) for x in reversed("001110" + "0010" + "0" + "0010" * m + "0" + ("1010" if f else ""))]
    state, out = "B", []
    while True:
        if state == "B" and left[-1] == 1 and left[-4:] != [0, 1, 1, 1]:
            r = "".join(map(str, reversed(right)))
            if out and r.startswith("001110") and behind(r[6:]) == (False, len(r) // 4 - 1):
                front = "".join(map(str, left)).lstrip("0")
                if front == "1110" * (len(front) // 4 - 1) + "1101":
                    return out, len(front) // 4 - 1
            got = behind(r)
            if got:
                assert got in ((True, 0), (False, 1))
                left.pop()
                out.append(("".join(map(str, left)).lstrip("0"), "mark" if got[0] else "visit"))
                right, state = [int(x) for x in reversed("11010")], "C"
        if not right:
            right = [0, 1, 0, 0]
        write, move, state = TABLE[state, right.pop()]
        if move == "R":
            left.append(write)
        else:
            right += [write, left.pop() if left else 0]


def tokens(s):
    """Cells as single characters and runs (word, n) of two or more copies of a word with three 1s."""
    out, i = [], 0
    while i < len(s):
        w = s[i:i + 4]
        if len(w) == 4 and w.count("1") == 3 and s[i + 4:i + 8] == w:
            n = 2
            while s[i + 4 * n:i + 4 * n + 4] == w:
                n += 1
            out.append((w, n))
            i += 4 * n
        else:
            out.append(s[i])
            i += 1
    return out


def shape(T):
    return tuple(t if isinstance(t, str) else t[0] for t in T)


def counts(T):
    return [t[1] for t in T if not isinstance(t, str)]


def compress(V):
    """[(tokens, "visit" | "mark" | the change of the counts in a loop, times)]"""
    if not V:
        return []
    S = [(tokens(left), kind) for left, kind in V]

    def delta(i):
        (a, _), (b, kind) = S[i - 1], S[i]
        return tuple(y - x for x, y in zip(counts(a), counts(b))) if shape(a) == shape(b) and kind == "visit" else None

    out, i = [S[0] + (1,)], 1
    while i < len(S):
        d, e = delta(i), i
        if d and any(d):
            while e + 1 < len(S) and delta(e + 1) == d:
                e += 1
        out.append((S[e][0], d, e - i + 1) if e > i else S[i] + (1,))
        i = e + 1
    return out


def fit(example):
    """The path of a case and the forms of some numbers, counts as forms (n, x, y) for n + x c + y d.  `example(c, d)` gives
    the visits and the numbers."""
    P = []
    for c, d in ((BASE_C, BASE_D), (BASE_C + 1, BASE_D), (BASE_C, BASE_D + 1), (BASE_C + 2, BASE_D + 3)):
        V, numbers = example(c, d)
        P.append((compress(V), numbers))

    def form(a, b, g, x):
        l = (a - (b - a) * BASE_C - (g - a) * BASE_D, b - a, g - a)
        assert l[0] + l[1] * (BASE_C + 2) + l[2] * (BASE_D + 3) == x
        return l
    path = []
    assert len({len(p) for p, _ in P}) == 1
    for four in zip(*(p for p, _ in P)):
        assert len({(shape(T), kind) for T, kind, _ in four}) == 1
        forms = iter([form(*x) for x in zip(*(counts(T) for T, _, _ in four))])
        path.append(([t if isinstance(t, str) else (t[0], next(forms)) for t in four[0][0]], four[0][1],
                     form(*(n for _, _, n in four))))
    return path, [form(*x) for x in zip(*(numbers for _, numbers in P))]


# ---- rules from one visit to the next --------------------------------------------------------------------------------

STOP = {"visit": "1 B> 0010 00 R", "word": "1 B> 0010 00 R", "mark": "1 B> 001010 00 R"}


def flat(T):
    """Runs of constant length as cells."""
    out = []
    for t in T:
        out.extend(t[0] * t[1][0] if not isinstance(t, str) and t[1][1:] == (0, 0) else [t])
    return out


class Rules:
    """The rules found so far, `start` being what stands left of the front: [(left side before, left side after, kind)].  The kind `word` is a visit for which the front
    takes in a second word of the part behind."""

    def __init__(self, start="0^inf"):
        self.start, self.tried, self.found = start, {}, []

    def get(self, a, b, kind):
        """A rule for the step from `a` to `b` that leaves as much as possible of their common part alone: its number, the
        forms to put in for its variables, and the length of that part."""
        n = 0
        while n < min(len(a), len(b)) and a[n] == b[n]:
            n += 1
        for n in range(n, -1, -1):
            for how, off in itertools.product(("mark",) if kind == "mark" else ("visit", "word"), (1, 2, 3, 4, 5, 6, 8)):
                got = self.attempt(a[n:], b[n:], how, self.start if n == 0 else "L", off)
                if got:
                    return got + (n,)
        raise ValueError((a, b, kind))

    def attempt(self, a, b, kind, start, off):
        got = as_rule(a, b, off)
        if got is None:
            return None
        before, after, args = got
        key = (f"{start} {before}".rstrip(), f"{start} {after}".rstrip(), kind)
        if key not in self.tried:
            try:
                prove(M, "rule", f"{key[0]} {back(kind)}", f"{key[1]} {STOP[kind]}", rotate=True, count_first=True, max_moves=1500)
                self.tried[key] = len(self.found)
                self.found.append(key)
            except (ProofError, ValueError):
                self.tried[key] = None
        return None if self.tried[key] is None else (self.tried[key], args)


def as_rule(a, b, off):
    """The step from the tokens `a` to `b` with a letter for the count of each run of `a`, `off` or more of its words kept: both
    as rule text, and the forms to put in for the letters."""
    old = counts(a)
    same = [next((i for i, x in enumerate(old) if x[1:] == l[1:]), None) for l in counts(b)]
    if None in same:
        return None
    least = [off + max([0] + [old[i][0] - l[0] for l, j in zip(counts(b), same) if j == i]) for i in range(len(old))]
    new = [(i, least[i] + l[0] - old[i][0]) for l, i in zip(counts(b), same)]

    def text(T, runs):
        runs = iter(runs)
        return " ".join(t if isinstance(t, str) else "({})^{}+{}".format(t[0], *next(runs)) for t in T)
    return (text(a, zip("abcd", least)), text(b, [("abcd"[i], n) for i, n in new]),
            [(l[0] - o, l[1], l[2]) for l, o in zip(old, least)])


def back(kind):
    """The head back from a visit; for `word` the piece needs a second word of the part behind."""
    return "C> 1 1 0 1 0 " + ("0 0 1 0 " if kind == "word" else "") + "0 0 R"


# ---- hints for the checks in lean/FrontPath.lean ---------------------------------------------------------------------

def form_of(n):
    out = [n.k] + [n.c.get(v, 0) for v in "abm"]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


def side(T, rev):
    """Tokens of `symtm`, nearest first, as runs (word, form)."""
    out, cells = [], []
    for t in T:
        if isinstance(t, int):
            cells.append(t)
        elif isinstance(t, Rep):
            if cells:
                out.append((tuple(cells), (1,)))
                cells = []
            if not t.n.is_zero():
                out.append((tuple(reversed(t.word)) if rev else tuple(t.word), form_of(t.n)))
    return out + ([(tuple(cells), (1,))] if cells else [])


def left_side(text):
    return side(list(reversed(Config.parse(f"{text} B> 0 R").left)), True)


class Hints:
    """The run of `RT.runOps`: cells near the head as lists (l, r), the rest as runs (L, R)."""

    def __init__(self, sweeps, L, r, R, state, blank):
        self.sweeps, self.L, self.l, self.r, self.R = sweeps, L, [], r, R
        self.state, self.blank, self.ops = state, blank, []

    def fetch(self, s):
        runs, cells = (self.L, self.l) if s == "L" else (self.R, self.r)
        self.ops.append((f"fetch{s}",))
        if not runs:
            assert s == "L" and self.blank
            cells += [0] * 8
            return
        word, n = runs[0]
        assert n[0] > 0
        cells += word
        n = (n[0] - 1,) + n[1:]
        runs[:1] = [(word, n)] if any(n) else []

    def step(self):
        if not self.r:
            self.fetch("R")
        write, move, state = TABLE[self.state, self.r[0]]
        if move == "L" and not self.l:
            self.fetch("L")
        self.r.pop(0)
        if move == "R":
            self.l.insert(0, write)
        else:
            self.r[:0] = [self.l.pop(0), write]
        self.state = state
        if self.ops and self.ops[-1][0] == "plain":
            self.ops[-1] = ("plain", self.ops[-1][1] + 1)
        else:
            self.ops.append(("plain", 1))

    def sweep(self, tape, x):
        right = x.d == "r"
        turn = (lambda w: tuple(reversed(w))) if right else tuple
        u, v, word = turn(x.u), turn(x.v), tuple(x.w) if right else tuple(reversed(x.w))
        near, far, cells, runs, behind_, name = ((self.l, self.r, self.r, self.R, self.L, "R") if right else
                                                 (self.r, self.l, self.l, self.L, self.R, "L"))
        while len(near) < len(u):
            self.fetch("L" if right else "R")
        assert tuple(near[:len(u)]) == u
        T = side(tape.right, False) if right else side(list(reversed(tape.left)), True)
        if cells or not runs or runs[0] != T[0]:
            self.ops.append((f"pack{name}", 0, len(runs), list(T)))
            far.clear()
            runs[:] = T
        assert runs[0][0] == word
        n = runs.pop(0)[1]
        key = (right, self.state, word, u, v, x.s)
        if key not in self.sweeps:
            self.sweeps.append(key)
        self.ops.append(("sweep", self.sweeps.index(key)))
        if near[len(u):]:
            behind_.insert(0, (tuple(near[len(u):]), (1,)))
        behind_.insert(0, (v, n))
        near[:] = u


def hints(sweeps, before, after, whole=False, apart=0):
    """The hints for the run from `before` to `after`.  With `whole` the cells right of the head stay runs at the start, the
    last `apart` cells as a run of their own."""
    start, end, trace = Config.parse(before), Config.parse(after), []
    run(MACHINE, start.copy(), lambda c: c.state == end.state and not c.steps.is_zero() and same_config(c, end),
        max_moves=1500, trace=trace, rotate=True)
    r = side(start.right, False)
    if apart:
        r[-1:] = [(r[-1][0][:-apart], (1,)), (r[-1][0][-apart:], (1,))]
    h = Hints(sweeps, side(list(reversed(start.left)), True), [] if whole else list(r[0][0]), r if whole else [],
              "ABCDEF"[start.state], isinstance(start.left[0], Blank))
    for ev in trace:
        if ev[0] == "step":
            h.step()
        elif ev[0] == "cross":
            h.sweep(ev[1], ev[3])
    return h.ops


# The loops, by the end of the left side: (its shape, the rule, words from the second run to the first each time, 1 for
# each run that must have a word, and the number of a run of constant length whose words are cells in the rule).
LOOPS = [
    (["1011", "1", "0", "0", "0111", "0", "1", "1", "0"], "(1011)^a+1 100 (0111)^b+1 0110", 2, (1, 1), None),
    (["0111", "0", "0", "0111", "0", "1", "1", "0"], "(0111)^a+1 00 (0111)^b+1 0110", 2, (1, 1), None),
    (["1110", "0", "0111", "0", "1", "1", "0"], "(1110)^a 0 (0111)^b+1 0110", 2, (0, 1), None),
    (["1110", "0", "0111", "0", "1", "1", "0", "1011", "0", "1011", "0"],
     "(1110)^a 0 (0111)^b+1 0110 1011 1011 0 (1011)^m+1 0", 8, (0, 1, 1), 2),
    (["1110", "0", "0111", "0", "1", "1", "0", "1", "0", "1", "1", "0", "1011", "0"],
     "(1110)^a 0 (0111)^b+1 011010110 (1011)^m+1 0", 8, (0, 1, 1), None),
]


def loop_step(loops, a, b):
    """The loop from `a` to `b`: its number, the counts at the start and at the end, and what stands left of it."""
    for i, (pattern, _, _, least, fixed) in enumerate(loops):
        n = len(pattern)
        if list(shape(a))[-n:] == pattern:
            x, y = counts(a[-n:]), counts(b[-n:])
            if fixed is not None:
                assert x.pop(fixed) == y.pop(fixed) == (2, 0, 0)
            minus = [[(l[0] - k, l[1], l[2]) for l, k in zip(z, least)] for z in (x, y)]
            return i, minus[0], minus[1], a[:-n]
    raise ValueError(a)


# ---- Lean text -------------------------------------------------------------------------------------------------------

def word(w):
    return "[" + ",".join("I" if x else "O" for x in w) + "]"


def runs_text(s):
    return "[" + ", ".join(f"({word(w)}, {list(n)})" for w, n in s) + "]"


def ops_text(ops):
    return "[" + ", ".join("." + " ".join([o[0]] + [runs_text(x) if isinstance(x, list) else str(x) for x in o[1:]])
                           for o in ops) + "]"


def wrap(s, width=126):
    out, line = [], "  "
    for t in re.split(r"(?<=, )", s):
        if len(line) + len(t.rstrip()) > width:
            out.append(line.rstrip())
            line = "    "
        line += t
    return "\n".join(out + [line])


def show(s):
    return re.sub(r"(?<=[01]) (?=[01])", "", s)


HEAD = f"""import FrontPath

/-! Pieces and paths of a change of the front of {M}, run from state D: data for the checks of `FrontPath.lean`.
Generated by `py/front_change.py`; do not edit by hand. -/

namespace H104920

open TM

local notation "O" => false
local notation "I" => true
"""


def steps_of(rules, loops, path):
    """The parts of a path: [(kind, number of the piece or loop, forms, what stands left of it)]."""
    steps = []
    for (a, _, _), (b, kind, times) in zip(path, path[1:]):
        if isinstance(kind, tuple):
            i, x, y, rest = loop_step(loops, a, b)
            steps.append((".loop", i, [x[0], y[1], x[2] if len(x) > 2 else (0, 0, 0), times], rest))
        else:
            i, args, n = rules.get(flat(a), flat(b), kind)
            steps.append((".piece", i, args, flat(a)[:n]))
    return steps


def base(forms):
    """The smallest c and d for which no count is negative."""
    return min((c + d, c, d) for c in range(9) for d in range(9) if all(l[0] + l[1] * c + l[2] * d >= 0 for l in forms))[1:]


def shift(l, base):
    return [l[0] + l[1] * base[0] + l[2] * base[1], l[1], l[2]]


def segs_text(steps, base):
    def rest_side(T):
        out, cells = [], []
        for t in reversed(T):
            if isinstance(t, str):
                cells.append(int(t))
                continue
            if cells:
                out.append((tuple(cells), (1,)))
                cells = []
            out.append((tuple(int(x) for x in reversed(t[0])), shift(t[1], base)))
        return out + ([(tuple(cells), (1,))] if cells else [])
    return ",\n".join(
        wrap(f"{kind} {i} " + (f"[{', '.join(str(shift(l, base)) for l in args)}]" if kind == ".piece" else
                               " ".join(str(shift(l, base)) for l in args)) + f" {runs_text(rest_side(rest))}")
        for kind, i, args, rest in steps)


def tables_text(rules, loops, sweeps):
    """The pieces and the loops; the sweeps they use are added to `sweeps`."""
    out = []
    for i, (a, b, kind) in enumerate(rules.found):
        ops = hints(sweeps, f"{a} {back(kind)}", f"{b} {STOP[kind]}")
        out.append(f"/-- `{show(a)}` to `{show(b)}` -/\ndef piece{i} : Piece :=\n" + wrap(
            f"⟨.{kind}, {'true' if a.startswith('0^inf') else 'false'}, {runs_text(left_side(a))}, {runs_text(left_side(b))}, {ops_text(ops)}⟩"))
    out.append("def pieces : List Piece :=\n" + wrap("[" + ", ".join(f"piece{i}" for i in range(len(rules.found))) + "]"))
    for i, (_, text, n, *_) in enumerate(loops):
        a = "L " + text.replace("^b+1", f"^b+{n + 1}")
        b = "L " + re.sub(r"\^a(\+1)?", lambda x: f"^a+{n + bool(x[1])}", text)
        ops = hints(sweeps, f"{a} {back('visit')}", f"{b} {STOP['visit']}")
        out.append(f"/-- `L {show(text)}`, {n} words from the second run to the first -/\ndef loop{i} : Loop :=\n"
                   + wrap(f"⟨{runs_text(left_side('L ' + text))}, {n}, {n}, {ops_text(ops)}⟩"))
    out.append("def loops : List Loop := [" + ", ".join(f"loop{i}" for i in range(len(loops))) + "]")
    return out


def sweeps_text(sweeps):
    return "def sweeps : List (RT.Sweep St) := [\n" + ",\n".join(
        f"  ⟨{'true' if right else 'false'}, .{q}, {word(w)}, {word(u)}, 1, {word(v)}, 1, {n}⟩" for right, q, w, u, v, n in sweeps) + "]"


def main():
    rules, paths = Rules(), {}
    for case in CASES:
        r, e, f = case

        def example(c, d):
            V, k = visits(8 * c + r, 2 * d + e, f)
            return V, (k,)
        path, (k,) = fit(example)
        print(f"K % 8 = {r}, m % 2 = {e}, flag {f}: K' = K + m + {k[0] - r - e}, {len(path)} entries", file=sys.stderr)
        paths[case] = steps_of(rules, LOOPS, path)
    least = base([l for steps in paths.values() for _, _, args, _ in steps for l in args])
    sweeps = []
    out = tables_text(rules, LOOPS, sweeps)
    for f, a, b in ((0, 1, "(1110)^a+1 11010 1011 1011 0 (1011)^b+1 0"),
                    (1, 3, "(1110)^2 0 (0111)^a+1 0110 1011 1011 010 (1011)^b+1 0")):
        ops = hints(sweeps, f"0^inf (1110)^a+{a} 1101 B> 001110 0010 0 (0010)^b+1 0 {'1' if f else '0'} 0 1 0 0 0 R",
                    f"0^inf {b} {STOP['visit']}", whole=True)
        out.append(f"def start{f} : RT.SSide × List RT.Op :=\n" + wrap(f"({runs_text(left_side('0^inf ' + b))}, {ops_text(ops)})"))
    ops = hints(sweeps, f"0^inf (1110)^a+1 001110110 {back('visit')}", "0^inf (1110)^a+2 110 1 B> 001110 00 R")
    out.append("def finishHints : List RT.Op := " + ops_text(ops))
    for (r, e, f), steps in paths.items():
        out.append(f"def segs{r}{e}{f} : List Seg := [\n" + segs_text(steps, least) + "]")
    sys.stdout.write("\n\n".join([HEAD.rstrip("\n"), sweeps_text(sweeps)] + out) + "\n\nend H104920\n")


if __name__ == "__main__":
    main()
