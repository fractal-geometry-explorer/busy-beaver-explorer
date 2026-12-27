"""Rewrite ../lean/StepPairs.lean: this table and the table of 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF run in step.

usage: python3 holdouts/MACHINE/py/steppairs.py          (from the repository root; then lean/check.sh)
       python3 holdouts/MACHINE/py/steppairs.py --dump   print the certificate as moves for engine/steppairs.cpp

A *near-equal position* is a pair of configurations, one of each table, whose tapes agree except for a word of at most
one cell next to the head (`NODES`: the first table's state, its extra cells left and right, then the same for this
table; words nearest first).  From each position, with the nearest KL cells on the left and KR on the right that the
search has met there, the program looks for the next position (the smallest extra words, then the fewest steps),
reading one more cell of the common tape at a time, and collects the finitely many cases into a certificate that
`StepPairs.lean` checks.  The three cases in EVENTS are where the certificate stops.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
W = "1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF"
H = "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"
S_ = "ABCDEF"
KL = KR = 2
K, KW = 24, 1
# (state of W, left, right, state of H, left, right), windows with a common tail, nearest cell first
# All three are at the position where both tables are in C and only H has the extra cell, a 0 under its head.
CC = (2, (), (), 2, (), (0,))
EVENTS = [(2, (), (0, 1), 2, (), (0, 0, 1)), (2, (), (1, 0), 2, (), (0, 1, 0)), (2, (), (1, 1, 1), 2, (), (0, 1, 1, 1))]
# (holdout of table W, its start as a state of W, W's states as its states), the same for H, a namespace
PAIRS = [
    ("I", W, "A", "ABCDEF", H, "A", "ABCDEF"),
    ("J", "1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF", "B", "EABCDF",
     "1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE", "B", "EABCDF"),
    ("K", "1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF", "C", "DEABCF",
     "1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC", "D", "CDEABF"),
]


def parse(m):
    return {(q, b): None if r[3 * b + 2] == "-" else (int(r[3 * b]), r[3 * b + 1], S_.index(r[3 * b + 2]))
            for q, r in enumerate(m.split("_")) for b in (0, 1)}


TW, TH = parse(W), parse(H)


def run(t, s, l, r, n):
    """Configurations of up to n steps on a window, and why it ended (L, R: a cell is missing; H: halt)."""
    out = [(l, r, s)]
    for _ in range(n):
        if not r:
            return out, "R"
        x = t[(s, r[0])]
        if x is None:
            return out, "H"
        if x[1] == "R":
            l, r = (x[0],) + l, r[1:]
        elif not l:
            return out, "L"
        else:
            l, r = l[1:], (l[0], x[0]) + r[1:]
        s = x[2]
        out.append((l, r, s))
    return out, "K"


def strip(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[-1 - i] == b[-1 - i]:
        i += 1
    return a[:len(a) - i], b[:len(b) - i]


def solve(n, l, r):
    """The next near-equal position from n with l and r known beyond it: ('go', steps, steps, position) or
    ('need', side)."""
    p, ul, ur, q, vl, vr = n
    a, ea = run(TW, p, ul + l, ur + r, K)
    b, eb = run(TH, q, vl + l, vr + r, K)
    best = None
    for i, (l1, r1, s1) in enumerate(a[1:], 1):
        for j, (l2, r2, s2) in enumerate(b[1:], 1):
            x, y = strip(l1, l2), strip(r1, r2)
            z = sum(map(len, x + y))
            if z <= KW and (best is None or (z, i + j) < best[0]):
                best = ((z, i + j), i, j, (s1, x[0], y[0], s2, x[1], y[1]))
    if best:
        return ("go",) + best[1:]
    first, second = (ea, eb) if len(a) <= len(b) else (eb, ea)
    side = first if first in "LR" else second
    assert side in "LR" and len(l) + len(r) < 24, (n, l, r, ea, eb)
    return "need", side


def event(n, l, r):
    p, ul, ur, q, vl, vr = n
    for i, e in enumerate(EVENTS):
        k = len(e[2]) - len(ur)
        if (p, ul, q, vl) == (e[0], e[1], e[3], e[4]) and k >= 0 and ur + r[:k] == e[2] and vr + r[:k] == e[5]:
            return i
    return None


def search(starts):
    index, order = {}, []

    def key(n, l, r):
        k = (n, l[:KL], r[:KR])
        if k not in index:
            index[k] = len(order)
            order.append(k)
        return index[k]

    def tree(n, l, r, i, j):
        """l, r: cells known; the first i and j of them are shown to `solve`."""
        if event(n, l, r[:j]) is not None:
            return ("event", event(n, l, r[:j]))
        if n == CC and r[:j] != (0, 0) and j < 3:  # an event is seen on three cells
            return tree(n, l, r, i, j + 1) if j < len(r) else \
                ("right", [tree(n, l, r + (c_,), i, j + 1) for c_ in (0, 1)])
        x = solve(n, l[:i], r[:j])
        if x[0] == "go":
            _, a, b, m = x
            c = run(TW, n[0], n[1] + l, n[2] + r, a)[0][-1]
            if len(c[0]) < len(m[1]) + KL:
                return ("left", [tree(n, l + (c_,), r, i, j) for c_ in (0, 1)])
            if len(c[1]) < len(m[2]) + KR:
                return ("right", [tree(n, l, r + (c_,), i, j) for c_ in (0, 1)])
            return ("go", a, b, key(m, c[0][len(m[1]):], c[1][len(m[2]):]))
        if x[1] == "L":
            return tree(n, l, r, i + 1, j) if i < len(l) else \
                ("left", [tree(n, l + (c_,), r, i + 1, j) for c_ in (0, 1)])
        return tree(n, l, r, i, j + 1) if j < len(r) else \
            ("right", [tree(n, l, r + (c_,), i, j + 1) for c_ in (0, 1)])

    ids = [key(*s) for s in starts]
    certs = []
    while len(certs) < len(order):
        certs.append(tree(*order[len(certs)], 0, 0))
    return ids, order, certs


def first_position(sw, sh, nodes):
    """The first near-equal position (one of `nodes`) of the two runs from blank tape: (n, m, node, left, right)."""
    pad = (0,) * 40
    a = run(TW, S_.index(sw), pad, pad, 60)[0]
    b = run(TH, S_.index(sh), pad, pad, 80)[0]
    cut = lambda w: w[:20]
    for i, (l1, r1, s1) in enumerate(a):
        for j, (l2, r2, s2) in enumerate(b):
            for n in nodes:
                if i > 20 and (s1, s2) == (n[0], n[3]) and l1[:len(n[1])] == n[1] and l2[:len(n[4])] == n[4] and \
                        r1[:len(n[2])] == n[2] and r2[:len(n[5])] == n[5]:
                    l, r = cut(l1[len(n[1]):]), cut(r1[len(n[2]):])
                    if l == cut(l2[len(n[4]):]) and r == cut(r2[len(n[5]):]):
                        return i, j, n, l, r


def padding(sw, sh, n, m, node):
    """Blank cells to show left and right of each head at the start, so that both windows end at the same cells."""
    a = run(TW, S_.index(sw), (0,) * 12, (0,) * 12, n)[0][-1]
    b = run(TH, S_.index(sh), (0,) * 12, (0,) * 12, m)[0][-1]
    left = len(b[0]) - len(node[4]) - len(a[0]) + len(node[1])
    right = len(b[1]) - len(node[5]) - len(a[1]) + len(node[2])
    return 12 + max(left, 0), 12 + max(right, 0), 12 + max(-left, 0), 12 + max(-right, 0)


NODES = [(4, (), (), 0, (0,), ()), (4, (), (), 3, (0,), ()), (1, (), (), 1, (), (0,)), (0, (), (), 0, (), (0,)),
         (5, (), (), 5, (), (1,)), (2, (), (), 0, (1,), ())]


def word(w):
    return "[" + ", ".join("true" if c else "false" for c in w) + "]"


def pos(p, ul, ur, q, vl, vr):
    return f"⟨⟨{word(ul)}, {word(ur)}, .{S_[p]}⟩, ⟨{word(vl)}, {word(vr)}, .{S_[q]}⟩⟩"


def cert(c):
    if c[0] == "go":
        return ".go %d %d %d" % c[1:]
    if c[0] == "event":
        return ".event %d" % c[1]
    return ".%s (%s) (%s)" % (c[0], cert(c[1][0]), cert(c[1][1]))


def table(name, m):
    out = [f"def {name} : St → Bool → Option (Bool × Dir × St)"]
    for (q, b), t in sorted(parse(m).items()):
        rhs = "none" if t is None else "some (%s, .%s, .%s)" % ("true" if t[0] else "false", t[1], S_[t[2]])
        out.append(f"  | .{S_[q]}, {'true' if b else 'false'} => {rhs}")
    return "\n".join(out)


def dump(order, certs, ids, first):
    """Moves on the common tape: `m FROM LEFT RIGHT -> STEPS_W STEPS_H TO LEFT RIGHT` (cells nearest first, `.` for
    none), or `e FROM LEFT RIGHT EVENT`; `s` lines are the three starts."""
    show = lambda w: "".join(map(str, w)) or "."

    def walk(k, c, l, r):
        if c[0] in ("left", "right"):
            for b in (0, 1):
                walk(k, c[1][b], l + (b,) * (c[0] == "left"), r + (b,) * (c[0] == "right"))
        elif c[0] == "event":
            print("e", k, show(l), show(r), c[1])
        else:
            n, lw, rw = order[k]
            m, l2, r2 = order[c[3]]
            a = run(TW, n[0], n[1] + lw + l, n[2] + rw + r, c[1])[0][-1]
            print("m", k, show(l), show(r), c[1], c[2], c[3], show(a[0][len(m[1]) + KL:]), show(a[1][len(m[2]) + KR:]))

    for i, f in zip(ids, first):
        print("s", i, show(f[3][KL:]), show(f[4][KR:]), f[0])
    for k, c in enumerate(certs):
        walk(k, c, (), ())


def main():
    first = [first_position(p[2], p[5], NODES) for p in PAIRS]
    ids, order, certs = search([f[2:] for f in first])
    if "--dump" in sys.argv:
        return dump(order, certs, ids, first)
    full = [(n[0], n[1] + l, n[2] + r, n[3], n[4] + l, n[5] + r) for n, l, r in order]
    print(len({n for n, _, _ in order}), "positions,", len(order), "windows")
    text = open(os.path.join(HERE, "steppairs.lean.in")).read()
    text = text.replace("@TABLEW@", table("transW", W))
    text = text.replace("@EVENTS@", ",\n".join("  " + pos(*e) for e in EVENTS))
    text = text.replace("@POS@", ",\n".join("  " + pos(*f) for f in full))
    text = text.replace("@CERTS@", ",\n".join("  " + cert(c) for c in certs))
    text = text.replace("@NPOS@", str(len({n for n, _, _ in order}))).replace("@NWIN@", str(len(order)))
    out = [text]
    for (ns, mw, sw, rw, mh, sh, rh), (n, m, _, _, _), k in zip(PAIRS, first, ids):
        pads = padding(sw, sh, n, m, order[k][0])
        ren = lambda r: " | ".join(f".{a} => .{b}" for a, b in zip(S_, r))
        out.append(f"""
/-! ## {mw} and {mh} -/

namespace Pair{ns}

/-- The table of {mw}. -/
{table("transX", mw)}

/-- The table of {mh}. -/
{table("transY", mh)}

/-- The states of the table W as states of the first machine. -/
def ρX : St → St
  | {ren(rw)}

/-- The states of the table H as states of the second machine. -/
def ρY : St → St
  | {ren(rh)}

theorem renX (q : St) (b : Bool) : transX (ρX q) b = (transW q b).map (fun t => (t.1, t.2.1, ρX t.2.2)) := by
  cases q <;> cases b <;> rfl

theorem renY (q : St) (b : Bool) : transY (ρY q) b = (transH q b).map (fun t => (t.1, t.2.1, ρY t.2.2)) := by
  cases q <;> cases b <;> rfl

/-- After {n} and {m} steps from blank tape the two tables are in position {k} of the list. -/
theorem start : Start .{sw} .{sh} {n} {m} :=
  start_of (a := {pads[0]}) (b := {pads[1]}) (a' := {pads[2]}) (b' := {pads[3]}) {k} (by decide)

/-- **Either neither machine halts from blank tape, or their runs, in step until then, come to one of the three
events.** -/
theorem in_step : (¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A)) ∨
    ∃ n m, Event (steps transW n (blankCfg .{sw})) (steps transH m (blankCfg .{sh})) := by
  have hX := halts_of_map transW transX (renameCfg ρX) (step_renameCfg transW transX ρX renX) (blankCfg .{sw})
  have hY := halts_of_map transH transY (renameCfg ρY) (step_renameCfg transH transY ρY renY) (blankCfg .{sh})
  rcases together start with h | h
  · exact Or.inl ⟨fun hx => h.1 (hX.2 hx), fun hy => h.2 (hY.2 hy)⟩
  · exact Or.inr h

/-- If either machine halts from blank tape, one of the three events comes first. -/
theorem event_of_halt (h : Halts transX (blankCfg .A) ∨ Halts transY (blankCfg .A)) :
    ∃ n m, Event (steps transW n (blankCfg .{sw})) (steps transH m (blankCfg .{sh})) := by
  rcases in_step with ⟨h1, h2⟩ | h'
  · exact (h.elim h1 h2).elim
  · exact h'

/-- **If every 0 that C reads in the run of table H starts `0 0 0` or `0 1 1 0`, neither machine halts.** -/
theorem neither_halts (h : Calm .{sh}) : ¬ Halts transX (blankCfg .A) ∧ ¬ Halts transY (blankCfg .A) := by
  rcases in_step with h' | ⟨n, m, h'⟩
  · exact h'
  · exact (no_event h _ m h').elim

end Pair{ns}

#print axioms Pair{ns}.in_step
#print axioms Pair{ns}.neither_halts
""")
    out.append("\nend StepPairs\n")
    open(os.path.join(HERE, "..", "lean", "StepPairs.lean"), "w").write("".join(out))


if __name__ == "__main__":
    main()
