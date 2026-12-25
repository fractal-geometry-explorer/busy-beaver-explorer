#!/usr/bin/env python3
"""A halt needs the regular stretch at one end of the tape to run out: two small automata with exits, written as Lean files.

For a machine whose tape keeps a long stretch of period P next to one end.  With that end on the right (END = R):
  far automaton (left half tape, read from the far end): the last K cells, how many cells (up to CAP) continue a stretch of a
    word seen at the turns, and how long ago (up to J cells) a stretch of P + CAP or more regular cells ended;
  near automaton (right half tape, read from the end): the word itself while it is short; then only the phase in the regular
    stretch, which may start up to T cells from the end; behind the stretch the last K cells.
Exits: the near half tape is a short word and the situation is not one of the `turns`, the situations of the run between
steps START and STOP; or the near half tape is long and has no regular stretch.  Everything else must be closed and free of halts.
Lean checks this (tools/lean/TM/DfaPairExit.lean) and gives `halts_needs_short_end`: if the machine halts from blank tape, then
after step START it has been at an exit.  For END = L the two sides are exchanged.

usage: dfapair_exit.py MACHINE END P K T CAP J START STOP LEAN_DIR
  writes LEAN_DIR/Wall.lean and LEAN_DIR/WallProof.lean; LEAN_DIR/Machine.lean must exist (its namespace is used)
"""
import collections
import os
import re
import sys


class Machine:
    def __init__(self, text, end):
        self.near_right = end == "R"
        self.tr = {}
        for s, w in enumerate(text.split("_")):
            for b in (0, 1):
                t = w[3 * b:3 * b + 3]
                self.tr[s, b] = None if t[0] == "-" else (int(t[0]), 1 if t[1] == end else -1, ord(t[2]) - 65)

    def run(self, last):
        """Yields (tape, head, state, last non-blank cell on the near side) before every step; the near side is on the right."""
        t = [0] * 4000
        off = 2000
        p, s, end = off, 0, off - 1
        for _ in range(last + 1):
            if p < 200 or p > len(t) - 200:
                t = [0] * len(t) + t + [0] * len(t)
                p += len(t) // 3
                end += len(t) // 3
            yield t, p, s, end
            w, d, n = self.tr[s, t[p]]
            t[p] = w
            if w and p > end:
                end = p
            elif not w and p == end:
                while end > 0 and not t[end]:
                    end -= 1
            p += d
            s = n


class Abstraction:
    def __init__(self, period, k, t, cap, j):
        self.p, self.k, self.t, self.cap, self.j = period, max(k, period), t, cap, j
        self.long = t + max(2 * period, 8)  # near words shorter than this are kept
        self.words = set()                  # regular words of the far side, all rotations
        self.far0, self.near0 = ("0" * self.k, -1, None), ("word", "")

    def far(self, q, b):
        w, c, j = q
        if w[-self.p] == b and w[-self.p:] in self.words:
            c2 = min(self.cap, c + 1)
        else:
            c2 = 0 if (w + b)[-self.p:] in self.words else -1
        if c2 == self.cap:
            j2 = 0
        elif c == self.cap:
            j2 = 1
        else:
            j2 = j + 1 if j and j < self.j else None
        return (w + b)[-self.k:], c2, j2

    def near(self, q, b):
        if q[0] == "word":
            w = q[1] + b
            if w == "0":
                return self.near0
            if len(w) < self.long:
                return "word", w
            if all(w[i] == w[i + self.p] for i in range(self.t, len(w) - self.p)):
                return "stretch", w[-self.p:]
            return ("none",)
        if q[0] == "stretch":
            return ("stretch", q[1][1:] + b) if q[1][0] == b else ("behind", q[1], b)
        if q[0] == "behind":
            w = q[2] + b
            return ("behind", None, w[-self.k:]) if len(w) >= self.k else ("behind", q[1], w)
        return q


def find_words(m, a, start, stop):
    need = 4 * a.p + 20
    for n, (t, p, s, end) in enumerate(m.run(stop)):
        if n >= start and end - p < a.long:
            for j in range(a.j + 1):
                x = p - 1 - j
                if all(t[x - i] == t[x - i - a.p] for i in range(need)):
                    w = "".join(map(str, t[x - a.p + 1:x + 1]))
                    if "1" in w:
                        a.words.update(w[i:] + w[:i] for i in range(a.p))
                    break


def find_turns(m, a, start, stop):
    """(state, symbol, far automaton without its count, near word) -> far cells, nearest first; and the start configuration."""
    out, seen, first = {}, set(), None
    span = a.k + a.p + a.cap + a.j + 4
    for n, (t, p, s, end) in enumerate(m.run(stop)):
        if n == start:
            lo = next(i for i in range(len(t)) if t[i] or i == p)
            first = s, t[p], "".join(map(str, t[lo:p])), "".join(map(str, t[max(end, p):p:-1]))
        if n >= start and end - p < a.long:
            word = tuple(t[p + 1:end + 1])
            key = s, t[p], word, tuple(t[p - span:p])
            if key in seen:
                continue
            seen.add(key)
            q = a.far0
            for b in key[3]:
                q = a.far(q, str(b))
            assert q[2] is not None, ("no regular stretch at a turn", n, key)
            size = max(a.k, q[2] + a.p + a.cap)
            cells = list(key[3][::-1][:size])
            turn = s, t[p], q[0], q[2], "".join(map(str, word[::-1]))
            assert out.setdefault(turn, cells) == cells, turn
    return out, first


def closure(m, a, turns, first):
    nxt = a.far, a.near
    edges, pred, wait = ({}, {}), [collections.defaultdict(list) for _ in "ab"], [collections.defaultdict(list) for _ in "ab"]
    seen, exits, todo, done = set(), set(), [], set()

    def add(s, b, far, near):
        c = s, b, far, near
        if c in seen:
            return
        seen.add(c)
        if near == ("none",) or near[0] == "word" and (s, b, far[0], far[2], near[1]) not in turns:
            exits.add(c)
        elif m.tr[s, b] is None:
            raise SystemExit("the closure reaches a halt outside the exits: %s" % (c,))
        else:
            todo.append(c)

    def push(side, q, b):
        if (q, b) not in edges[side]:
            r = edges[side][q, b] = nxt[side](q, b)
            pred[side][r].append((q, b))
            for s, other in list(wait[side][r]):
                add(s, int(b), *((q, other) if side == 0 else (other, q)))
        return edges[side][q, b]

    push(0, a.far0, "0")
    push(1, a.near0, "0")
    s, b, left, right = first
    far, near = a.far0, a.near0
    for x in left:
        far = push(0, far, x)
    for x in right:
        near = push(1, near, x)
    add(s, b, far, near)
    while todo:
        s, b, far, near = todo.pop()
        w, d, n = m.tr[s, b]
        side = 1 if d == 1 else 0                      # the side the next cell comes from
        moved = push(1 - side, (far, near)[1 - side], str(w))
        popped = (far, near)[side]
        if (side, popped, n, moved) in done:
            continue
        done.add((side, popped, n, moved))
        wait[side][popped].append((n, moved))
        for q, x in list(pred[side][popped]):
            add(n, int(x), *((q, moved) if side == 0 else (moved, q)))
    return seen, exits, edges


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
    text, end, *numbers, lean = sys.argv[1:]
    period, k, t, cap, j, start, stop = (int(float(x)) for x in numbers)
    ns = re.search(r"^namespace (\S+)", open(os.path.join(lean, "Machine.lean")).read(), re.M).group(1)
    m, a = Machine(text, end), Abstraction(period, k, t, cap, j)
    find_words(m, a, start, stop)
    turns, first = find_turns(m, a, start, stop)
    seen, exits, edges = closure(m, a, turns, first)
    far, rows_far = table(a.far0, edges[0])
    near, rows_near = table(a.near0, edges[1])
    longest = a.long - 1
    big = a.long
    unregular = any(c[3] == ("none",) for c in exits)
    print(len(turns), "turns;", len(seen), "situations,", len(exits), "of them exits" +
          (" (some without a stretch)" if unregular else "") + "; automata of", len(rows_far), "and", len(rows_near), "states")
    assert not unregular, "an exit without a regular stretch: the Lean statement written here does not cover it"
    rank = [big] * len(rows_near)
    for q, i in near.items():
        if q[0] == "word":
            rank[i] = len(q[1])
    good = sorted({(c[0], c[1], far[c[2]], near[c[3]]) for c in seen if c[3][0] == "word" and c not in exits})
    order = (lambda f, n: (f, n)) if end == "R" else (lambda f, n: (n, f))
    left, right = order("farAuto", "nearAuto")
    goods = ", ".join(f"({s}, {str(bool(b)).lower()}, {x}, {y})" for s, b, x, y in good)
    items = sorted(turns.items())
    entries = ",\n    ".join(f"⟨.{'ABCDEF'[s]}, {str(bool(b)).lower()}, {bools(cells)}, {bools(w[::-1])}⟩"
                             for (s, b, _, _, w), cells in items)
    words = [" ".join(f"{x} {y}" for x, y in rows) for rows in (rows_far, rows_near)]
    far_half, near_half = order("c.l", "tail c.r") if end == "R" else ("tail c.r", "c.l")
    side, other = ("right", "left") if end == "R" else ("left", "right")
    command = "python3 tools/py/dfapair_exit.py " + " ".join(sys.argv[1:-1]) + " LEAN_DIR"
    with open(os.path.join(lean, "Wall.lean"), "w") as f:
        f.write(f"""import Machine
import TM.DfaPairExit

/-! Two automata ({len(rows_far)} states for the {other} half tape, {len(rows_near)} for the {side} one, which ends in a stretch of period {period}), the
exits, and the test of the set they give. Written by `{command}`; the theorem is in `WallProof.lean`. -/

namespace {ns}

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def farAuto : Dfa := Dfa.ofString "{words[0]}"

def nearAuto : Dfa := Dfa.ofString "{words[1]}"

/-- Number of cells of a short {side} half tape, by state of its automaton; {big} stands for "not known to be short". -/
def rankTable : Array Nat := #{rank}

def rank (q : Nat) : Nat := rankTable.getD q {big}

/-- The states of the automata at the turns: state, cell under the head, {other} half tape, {side} half tape. -/
def good : List (Nat × Bool × Nat × Nat) :=
  [{goods}]

/-- Exits: the {side} half tape is short, and the situation is not a turn. -/
def exitAt (s : St) (h : Bool) (qf qn : Nat) : Bool := decide (rank qn < {big}) && !good.contains (num s, h, qf, qn)

def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := exitAt s h {'ql qr' if end == 'R' else 'qr ql'}

/-- A turn at the {side} end: state, cell under the head, the nearest cells {other} of it, all cells {side} of it (nearest first). -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool
  deriving DecidableEq

/-- The {len(items)} turns at the end of a long regular stretch. -/
def turns : List Turn :=
   [{entries}]

/-- The words of short states are no longer than their rank, and no exit of the set is a turn. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk {big} rank && turns.all fun e => allBelow (fun q =>
    let qf := farAuto.go q e.far
    let qn := nearAuto.cls e.near
    !(mem e.st e.h {'qf qn' if end == 'R' else 'qn qf'} && exitAt e.st e.h qf qn)) farAuto.n

def wallTable : ByteArray := tableX trans {left} {right} [.A, .B, .C, .D, .E, .F] num stOf exit .A {start}

def wallCert : Bool := runX trans {left} {right} [.A, .B, .C, .D, .E, .F] num exit .A {start} also wallTable

end {ns}
""")
    with open(os.path.join(lean, "WallProof.lean"), "w") as f:
        f.write(f"""import Wall

/-! The machine can halt only after the regular stretch at the {side} end of its tape has run out: a closed set given by two automata,
with exits, computed and checked by compiled evaluation (`native_decide`). Written by `tools/py/dfapair_exit.py`. -/

namespace {ns}

open TM TM.DfaPair

/-- A word of period {period} with a 1 in it. -/
def regular (w : List Bool) : Bool := w.any id && w.drop {period} == w.take (w.length - {period})

/-- Every turn has {period + cap} regular cells on the {other} side of the head, at most {j} cells away from it. -/
theorem turns_regular : ∀ e ∈ turns, ((List.range {j + 1}).any fun j =>
    decide (j + {period + cap} ≤ e.far.length) && regular ((e.far.drop j).take {period + cap})) = true := by
  decide

/-- The head is at most {longest} cells away from the blank tape on the {side}, and it does not turn at the end of a long regular
stretch: the situation is none of the {len(items)} `turns`. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, {near_half} = app w blank ∧ w.length ≤ {longest}) ∧
    ¬ ∃ e ∈ turns, c.st = e.st ∧ c.r 0 = e.h ∧ (∃ t, {far_half} = app e.far t) ∧ {near_half} = app e.near blank

theorem wall_checked : wallCert = true := by native_decide

/-- If the machine halts from blank tape, its regular stretch on the {side} runs out before: at some time after step {start} the head
is near the {side} end and does not turn at the end of a long regular stretch. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, {start} ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := wall_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨n, c, hn, hc, ?_, ?_⟩
  · have hq : rank {'qr' if end == 'R' else 'ql'} < {big} := by
      simp only [exit, exitAt, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le {'hR' if end == 'R' else 'hL'} hA.1 {'hr' if end == 'R' else 'hl'} hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.2 e hmem
    rw [h3] at {'hl' if end == 'R' else 'hr'}
    obtain ⟨p, hp⟩ := {'hl.drop hL' if end == 'R' else 'hr.drop hR'}
    have h6 := allBelow_spec h5 p (hp.lt {'hL' if end == 'R' else 'hR'})
    have h7 : {'ql' if end == 'R' else 'qr'} = farAuto.go p e.far := {'hl.unique hL' if end == 'R' else 'hr.unique hR'} (hp.go e.far)
    have h8 : {'qr' if end == 'R' else 'ql'} = nearAuto.cls e.near := {'hr.unique hR' if end == 'R' else 'hl.unique hL'} ⟨e.near, h4, rfl⟩
    simp only [exit] at he
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

#print axioms halts_needs_short_end

end {ns}
""")


if __name__ == "__main__":
    main()
