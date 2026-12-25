#!/usr/bin/env python3
"""Two small automata for 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA whose closed set has no halt outside its exits, written as
Lean files (lean/Wall.lean and lean/WallProof.lean; soundness: tools/lean/TM/DfaPairExit.lean).

Left automaton: the last five cells, how many regular cells (repeating 11100, up to CAP) end there, and how long ago a stretch
of at least CAP + 5 regular cells ended (up to J cells).  Right automaton, read from the right end: the word itself while
it is short; then only the phase on the wall word (10110)^n 10 (read toward the head: 10 10110 10110 ...); after the wall the last
KR cells.  An edge that the closed set does not use leads to a dead state.

Exits: the right half tape is a short word and the situation is not one of the `turns`, the situations in which the run
from blank tape turns at the right end with a long regular stretch on the left.

usage: python3 exits.py          build the set, print its size, write the two Lean files
"""
import collections
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
M = os.path.basename(os.path.dirname(HERE))
NS = re.search(r"^namespace (\S+)", open(os.path.join(HERE, "..", "lean", "Machine.lean")).read(), re.M).group(1)
K, KR, T, CAP, J = 5, 5, 5, 5, 3
START = 18334      # the closure starts from the configuration after this many steps (right visit 64)
WATCH = 200000, 300000   # the turns are read off the run between these steps
REGULAR = {"11100", "11001", "10011", "00111", "01110"}
WALL = "10" + "10110" * 20
TR = {}
for _s, _w in enumerate(M.split("_")):
    for _b in (0, 1):
        _t = _w[3 * _b:3 * _b + 3]
        TR[_s, _b] = None if _t[0] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)

L0, R0 = ("0" * K, -1, None), ("word", "")


def left_next(q, b):
    w, c, j = q
    if w[-5] == b and w[-5:] in REGULAR:
        c2 = min(CAP, c + 1)
    else:
        c2 = 0 if (w + b)[-5:] in REGULAR else -1
    if c2 == CAP:
        j2 = 0
    elif c == CAP:
        j2 = 1
    else:
        j2 = j + 1 if j and j < J else None
    return (w + b)[-K:], c2, j2


def right_next(q, b):
    if q[0] == "word":
        w = q[1] + b
        if w == "0":
            return R0
        if len(w) >= T + 5 and WALL.startswith(w):
            return "wall", (len(w) - T) % 5
        return ("word", w) if len(w) <= T + 12 else ("long",)
    if q[0] == "wall":
        return ("wall", (q[1] + 1) % 5) if WALL[T + q[1]] == b else ("behind", q[1], b)
    if q[0] == "behind":
        w = q[2] + b
        return ("behind", None, w[-KR:]) if len(w) >= KR else ("behind", q[1], w)
    return q


def configs(first, last):
    t, p, s, lo, hi = {}, 0, 0, 0, 0
    for i in range(last + 1):
        if i >= first:
            yield t, p, s, lo, hi
        w, d, n = TR[s, t.get(p, 0)]
        t[p] = w
        p += d
        s = n
        lo, hi = min(lo, p), max(hi, p)


def find_turns():
    """(state, symbol, left automaton without its count, right word) -> cells left of the head, nearest first."""
    out = {}
    for t, p, s, lo, hi in configs(*WATCH):
        if hi - p < T + 14:
            q = R0
            for z in range(hi, p, -1):
                q = right_next(q, str(t.get(z, 0)))
            if q[0] == "word":
                l = L0
                for z in range(p - 40, p):
                    l = left_next(l, str(t[z]))
                assert l[2] is not None
                cells = [t[z] for z in range(p - 1, p - 1 - 5 - CAP - l[2], -1)]
                assert out.setdefault((s, t.get(p, 0), l[0], l[2], q[1]), cells) == cells
    return out


def closure(turns):
    pred_l, pred_r = collections.defaultdict(list), collections.defaultdict(list)
    wait_l, wait_r = collections.defaultdict(list), collections.defaultdict(list)
    edges_l, edges_r = {}, {}
    seen, todo, exits = set(), [], []

    def add(c):
        if c in seen:
            return
        seen.add(c)
        s, b, l, r = c
        if r[0] == "word" and (s, b, l[0], l[2], r[1]) not in turns:
            exits.append(c)
            return
        assert TR[s, b] is not None and r != ("long",), c
        todo.append(c)

    def edge(q, b, nxt, edges, pred, wait, make):
        r = nxt(q, b)
        if (q, b) not in edges:
            edges[q, b] = r
            pred[r].append((q, b))
            for n, other in list(wait[r]):
                add(make(n, int(b), q, other))
        return r

    def on_l(q, b):
        return edge(q, b, left_next, edges_l, pred_l, wait_l, lambda n, x, q, o: (n, x, q, o))

    def on_r(q, b):
        return edge(q, b, right_next, edges_r, pred_r, wait_r, lambda n, x, q, o: (n, x, o, q))

    on_l(L0, "0")
    on_r(R0, "0")
    t, p, s, lo, hi = next(configs(START, START))
    ql, qr = L0, R0
    for z in range(lo, p):
        ql = on_l(ql, str(t.get(z, 0)))
    for z in range(hi, p, -1):
        qr = on_r(qr, str(t.get(z, 0)))
    add((s, t.get(p, 0), ql, qr))
    while todo:
        s, b, ql, qr = todo.pop()
        w, d, n = TR[s, b]
        if d == 1:
            q2 = on_l(ql, str(w))
            wait_r[qr].append((n, q2))
            for q, x in list(pred_r[qr]):
                add((n, int(x), q2, q))
        else:
            q2 = on_r(qr, str(w))
            wait_l[ql].append((n, q2))
            for q, x in list(pred_l[ql]):
                add((n, int(x), q, q2))
    return seen, exits, edges_l, edges_r


def table(start, edges):
    names = {start: 0}
    for (q, _), r in edges.items():
        names.setdefault(q, len(names))
        names.setdefault(r, len(names))
    dead = len(names)
    rows = [(names.get(edges.get((q, "0")), dead), names.get(edges.get((q, "1")), dead)) for q in names]
    return names, rows + [(dead, dead)]


def bools(cells):
    return "[" + ", ".join("true" if int(c) else "false" for c in cells) + "]"


def main():
    turns = find_turns()
    seen, exits, edges_l, edges_r = closure(turns)
    left, rows_l = table(L0, edges_l)
    right, rows_r = table(R0, edges_r)
    longest = max(len(c[3][1]) for c in seen if c[3][0] == "word")
    print(len(turns), "turns;", len(seen), "situations,", len(exits), "of them exits; automata of", len(rows_l), "and",
          len(rows_r), "states; longest short word", longest)
    big = longest + 1
    rank = [big] * len(rows_r)
    for q, i in right.items():
        if q[0] == "word":
            rank[i] = len(q[1])
    good = sorted({(c[0], c[1], left[c[2]], right[c[3]]) for c in seen
                   if c[3][0] == "word" and (c[0], c[1], c[2][0], c[2][2], c[3][1]) in turns})
    items = sorted(turns.items())
    entries = ",\n    ".join(f"⟨.{'ABCDEF'[s]}, {str(bool(b)).lower()}, {bools(cells)}, {bools(w[::-1])}⟩"
                             for (s, b, _, _, w), cells in items)
    text = " ".join(f"{a} {b}" for a, b in rows_l), " ".join(f"{a} {b}" for a, b in rows_r)
    goods = ", ".join(f"({s}, {str(bool(b)).lower()}, {l}, {r})" for s, b, l, r in good)
    lean = os.path.join(HERE, "..", "lean")
    with open(os.path.join(lean, "Wall.lean"), "w") as f:
        f.write(f"""import Machine
import TM.DfaPairExit

/-! Two automata ({len(rows_l)} states for the left half tape, {len(rows_r)} for the right one), the exits, and the test of the set they give.
Written by `py/exits.py`; the theorem is in `WallProof.lean`. -/

namespace {NS}

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def leftAuto : Dfa := Dfa.ofString "{text[0]}"

def rightAuto : Dfa := Dfa.ofString "{text[1]}"

/-- Number of cells of a short right half tape, by state of the right automaton; {big} stands for "not known to be short". -/
def rankTable : Array Nat := #{rank}

def rank (q : Nat) : Nat := rankTable.getD q {big}

/-- The states of the automata at the turns. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [{goods}]

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := decide (rank qr < {big}) && !good.contains (num s, h, ql, qr)

/-- A turn at the right end: state, cell under the head, the nearest cells left of it (nearest first), all cells right of it. -/
structure Turn where
  st : St
  h : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq

/-- The {len(items)} turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [{entries}]

/-- The right words of short states have at most {longest} cells, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  rightAuto.rankOk {big} rank && turns.all fun e => allBelow (fun q =>
    let ql := leftAuto.go q e.l
    let qr := rightAuto.cls e.r
    !(mem e.st e.h ql qr && exit e.st e.h ql qr)) leftAuto.n

def wallTable : ByteArray := tableX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A {START}

def wallCert : Bool := runX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num exit .A {START} also wallTable

end {NS}
""")
    with open(os.path.join(lean, "WallProof.lean"), "w") as f:
        f.write(f"""import Wall

/-! The machine can halt only after its regular right part has become short: a closed set given by two automata, with exits, computed
and checked by compiled evaluation (`native_decide`). Written by `py/exits.py`. -/

namespace {NS}

open TM TM.DfaPair

/-- Cells of the tape that repeats `11100`, read leftward from some place. -/
def regular (w : List Bool) : Bool :=
  [[true, true, true, false, false], [true, true, false, false, true], [true, false, false, true, true],
    [false, false, true, true, true], [false, true, true, true, false]].any fun p => ((p ++ p).take w.length).reverse == w

/-- Every turn has {5 + CAP} regular cells to the left of the head, at most {J} cells away from it. -/
theorem turns_regular : ∀ e ∈ turns, ((List.range {J + 1}).any fun j => e.l.length == j + {5 + CAP} && regular (e.l.drop j)) = true := by
  decide

/-- The head is at most {longest} cells away from the blank tape on the right, and it does not turn at the end of a long regular stretch:
the situation is none of the {len(items)} `turns`. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, tail c.r = app w blank ∧ w.length ≤ {longest}) ∧
    ¬ ∃ e ∈ turns, c.st = e.st ∧ c.r 0 = e.h ∧ (∃ t, c.l = app e.l t) ∧ tail c.r = app e.r blank

theorem wall_checked : wallCert = true := by native_decide

/-- If the machine halts from blank tape, its regular right part becomes short before: at some time after step {START} the head is near
the right end and does not turn at the end of a long regular stretch. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, {START} ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := wall_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨n, c, hn, hc, ?_, ?_⟩
  · have hq : rank qr < {big} := by
      simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le hR hA.1 hr hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.2 e hmem
    rw [h3] at hl
    obtain ⟨p, hp⟩ := hl.drop hL
    have h6 := allBelow_spec h5 p (hp.lt hL)
    have h7 : ql = leftAuto.go p e.l := hl.unique hL (hp.go e.l)
    have h8 : qr = rightAuto.cls e.r := hr.unique hR ⟨e.r, h4, rfl⟩
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

#print axioms halts_needs_short_end

end {NS}
""")


if __name__ == "__main__":
    main()
