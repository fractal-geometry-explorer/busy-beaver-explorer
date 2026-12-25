#!/usr/bin/env python3
"""No run of 22 ones while the tail lasts: the list run_limit_22.txt as two automata for Lean, at the level of single head moves.

The automata extend those of tools/py/dfapair_exit.py (the regular stretch at the right end, and the turns there).
  left half tape:  also the longest end of the row of finished runs that begins a listed pattern, and the length of the current run;
  right half tape: the same with the patterns read backwards, from the point on where the stretch ends.
The cell next to the head is kept apart (it may be a 0 that the pass takes back one step later), so a pattern counts only once it
is settled. A half tape with a listed pattern or a run of 22 is in the state `dead`. The closed set has no situation with `dead`.
While a pass eats a run on its right it writes one on its left, and the two may touch at the head: that gives up to 40 ones in a row.
In state C, in which the machine goes back to the left, every run is a finished one, and there are at most 21.

    python3 run_limit_lean.py        writes ../lean/RunLimit.lean and ../lean/RunLimitProof.lean, about one minute
"""
import collections
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
import dfapair_exit as pair  # noqa: E402

MACHINE = "1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB"
PERIOD, K, T, CAP, J, START, STOP = 2, 5, 5, 5, 4, 300000, 1000000  # as for lean/Wall.lean
LIMIT, FAR = 22, 41  # no LIMIT ones in a row in state C, no FAR ones at any time
DEAD = ("dead",)


class Patterns:
    def __init__(self, listed):
        self.listed = set(listed)
        self.begins = {()} | {w[:i] for w in self.listed for i in range(1, len(w))}
        self.known = {}

    def step(self, seen, run):
        """The row of runs `seen` is followed by `run`: its longest end that begins a pattern; None if a pattern is complete."""
        key = seen, run
        if key not in self.known:
            w = seen + (run,)
            if any(w[i:] in self.listed for i in range(len(w))):
                w = None
            else:
                while len(w) > 1 and w not in self.begins:  # the last run is always kept
                    w = w[1:]
            self.known[key] = w
        return self.known[key]


class Runs(pair.Abstraction):
    """A state (`stretch part`, runs, current run, cell next to the head) on the left; (`run`, runs, current run, cell) on the right."""

    def __init__(self, listed):
        super().__init__(PERIOD, K, T, CAP, J)
        self.forward = Patterns(listed)
        self.backward = Patterns(w[::-1] for w in listed)
        blank = ones = ()
        for _ in range(8):
            blank = self.forward.step(blank, 0)
            ones = self.backward.step(ones, 1)
        self.ones = ones
        self.far0 = (self.far0, blank, 0, "0")

    def settle(self, patterns, seen, run, cells):
        """The cells but the last are settled; None for `dead`."""
        for b in cells[:-1]:
            if b == "1":
                run += 1
                if run == LIMIT:
                    return None
            else:
                seen, run = patterns.step(seen, run), 0
                if seen is None:
                    return None
        return seen, run, cells[-1]

    def far(self, q, b):
        if q == DEAD:
            return DEAD
        r = self.settle(self.forward, q[1], q[2], q[3] + b)
        return (super().far(q[0], b),) + r if r else DEAD

    def near(self, q, b):
        if q == DEAD:
            return DEAD
        if q[0] == "run":
            r = self.settle(self.backward, q[1], q[2], q[3] + b)
            return ("run",) + r if r else DEAD
        r = super().near(q, b)
        if r[0] == "behind":  # the first cell that does not continue the stretch, 11 or 00
            r = ("run",) + self.settle(self.backward, self.ones, 0, "11" if b == "1" else "0")
        return r


def closure(m, a, turns, first):
    step = a.far, a.near
    edges = {}, {}
    pred = [collections.defaultdict(list) for _ in "ab"]
    wait = [collections.defaultdict(list) for _ in "ab"]
    seen, exits, todo, done = set(), set(), [], set()

    def add(s, b, far, near):
        c = s, b, far, near
        if c in seen:
            return
        seen.add(c)
        if far == DEAD or near == DEAD or near == ("none",):
            raise SystemExit("not closed: %s" % (c,))
        if near[0] == "word" and (s, b, far[0][0], far[0][2], near[1]) not in turns:
            exits.add(c)
        elif m.tr[s, b] is None:
            raise SystemExit("the closure reaches a halt outside the exits: %s" % (c,))
        else:
            todo.append(c)

    def push(side, q, b):
        if (q, b) not in edges[side]:
            r = edges[side][q, b] = step[side](q, b)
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
        side = 1 if d == 1 else 0
        moved = push(1 - side, (far, near)[1 - side], str(w))
        popped = (far, near)[side]
        if (side, popped, n, moved) in done:
            continue
        done.add((side, popped, n, moved))
        wait[side][popped].append((n, moved))
        for q, x in list(pred[side][popped]):
            add(n, int(x), *((q, moved) if side == 0 else (moved, q)))
    return seen, exits, edges


def ones(rows, limit):
    """Least table that Dfa.onesOk accepts for this limit."""
    count = [0] * len(rows)
    todo = list(range(len(rows)))
    while todo:
        q = todo.pop()
        for b in (0, 1):
            need = limit if count[q] >= limit else count[q] + 1 if b else 0
            r = rows[q][b]
            if count[r] < need:
                count[r] = need
                todo.append(r)
    return count


def text(rows):
    return " ".join(f"{x} {y}" for x, y in rows)


def main():
    with open(os.path.join(HERE, "..", "run_limit_22.txt")) as f:
        listed = [tuple(map(int, line.split())) for line in f]
    m, a = pair.Machine(MACHINE, "R"), Runs(listed)
    plain = pair.Abstraction(PERIOD, K, T, CAP, J)
    pair.find_words(m, plain, START, STOP)
    a.words = plain.words
    turns, first = pair.find_turns(m, plain, START, STOP)
    seen, exits, edges = closure(m, a, turns, first)
    far, rows_far = pair.table(a.far0, edges[0])
    near, rows_near = pair.table(a.near0, edges[1])
    of, on = ones(rows_far, FAR), ones(rows_near, FAR)

    def most(states):
        rows = [(c[1], of[far[c[2]]], on[near[c[3]]]) for c in seen if c[0] in states]
        return max(x + 1 + y if b else max(x, y) for b, x, y in rows)

    print(len(seen), "situations,", len(exits), "exits,", len(rows_far), "and", len(rows_near), "states")
    print("at most", most(range(6)), "ones in a row,", most([2]), "in state C")
    assert most(range(6)) < FAR and most([2]) < LIMIT
    settled = ones(rows_far, LIMIT), ones(rows_near, LIMIT)
    rank = [a.long] * len(rows_near)
    for q, i in near.items():
        if q[0] == "word":
            rank[i] = len(q[1])
    good = sorted({(c[0], c[1], far[c[2]], near[c[3]]) for c in seen if c[3][0] == "word" and c not in exits})
    keys = " ".join(str(((s * 2 + b) * len(rows_far) + x) * 32 + y) for s, b, x, y in good)
    assert all(y < 32 for *_, y in good)
    lean = os.path.join(HERE, "..", "lean")
    with open(os.path.join(lean, "RunLimit.lean"), "w") as f:
        f.write(f"""import Wall
import TM.DfaPairRuns

/-! No run of {LIMIT} ones while the tail lasts: two automata ({len(rows_far)} states for the left half tape, {len(rows_near)} for the right one) that follow the
patterns of `run_limit_{LIMIT}.txt`, the exits, and the tests. Written by `py/run_limit_lean.py`; the theorem is in `RunLimitProof.lean`. -/

namespace H726.RunLimit

open TM TM.DfaPair

def numbers (s : String) : Array Nat := ((s.splitOn " ").map String.toNat!).toArray

def leftAuto : Dfa := Dfa.ofString "{text(rows_far)}"

def rightAuto : Dfa := Dfa.ofString "{text(rows_near)}"

/-- Lower bounds for the number of ones next to the head, by state, counted up to {LIMIT} and up to {FAR}. -/
def leftOnes : Array Nat := numbers "{' '.join(map(str, settled[0]))}"

def rightOnes : Array Nat := numbers "{' '.join(map(str, settled[1]))}"

def leftOnesFar : Array Nat := numbers "{' '.join(map(str, of))}"

def rightOnesFar : Array Nat := numbers "{' '.join(map(str, on))}"

/-- Number of cells of a short right half tape, by state of its automaton; {a.long} stands for "not known to be short". -/
def rankTable : Array Nat := numbers "{' '.join(map(str, rank))}"

def rank (q : Nat) : Nat := rankTable.getD q {a.long}

/-- The states at the turns, as one number each. -/
def goodKeys : Array Nat := numbers "{keys}"

def key (s : St) (h : Bool) (ql qr : Nat) : Nat := ((num s * 2 + h.toNat) * leftAuto.n + ql) * 32 + qr

def goodTable : ByteArray :=
  goodKeys.foldl (fun t k => t.set! k 1) (ByteArray.mk (Array.replicate (12 * leftAuto.n * 32) 0))

/-- Exits: the right half tape is short, and the situation is not a turn. -/
def exit (s : St) (h : Bool) (ql qr : Nat) : Bool := decide (rank qr < {a.long}) && goodTable.get! (key s h ql qr) == 0

/-- The words of short states are no longer than their rank, no exit of the set is a turn, there is no run of
{LIMIT} ones in state C, and none of {FAR} ones in any state. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  (rightAuto.rankOk {a.long} rank && turns.all fun e => allBelow (fun q =>
    let ql := leftAuto.go q e.far
    let qr := rightAuto.cls e.near
    !(mem e.st e.h ql qr && exit e.st e.h ql qr)) leftAuto.n) &&
  (shortRuns leftAuto rightAuto [.C] {LIMIT} (fun q => leftOnes.getD q {LIMIT}) (fun q => rightOnes.getD q {LIMIT}) mem &&
  shortRuns leftAuto rightAuto [.A, .B, .C, .D, .E, .F] {FAR} (fun q => leftOnesFar.getD q {FAR}) (fun q => rightOnesFar.getD q {FAR}) mem)

def table : ByteArray := tableX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num stOf exit .A {START}

def cert : Bool := runX trans leftAuto rightAuto [.A, .B, .C, .D, .E, .F] num exit .A {START} also table

end H726.RunLimit
""")
    with open(os.path.join(lean, "RunLimitProof.lean"), "w") as f:
        f.write(f"""import RunLimit
import WallProof

/-! From step {START} on, as long as the regular stretch at the right end has not run out, there are never {LIMIT} ones in a row on
the tape when the machine is in state C, and never {FAR} at any time.
The closed set is computed and checked by compiled evaluation (`native_decide`). Written by `py/run_limit_lean.py`. -/

namespace H726.RunLimit

open TM TM.DfaPair

theorem cert_checked : cert = true := by native_decide

/-- An exit is a short end in the sense of `WallProof.lean`. -/
theorem exit_short {{c : Config}} (h : Exit leftAuto rightAuto (memT table leftAuto rightAuto num) exit c) : ShortEnd c := by
  have H := cert_checked
  obtain ⟨ql, qr, hl, hr, hm, he⟩ := h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨?_, ?_⟩
  · have hq : rank qr < {a.long} := by
      simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le hR hA.1.1 hr hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.1.2 e hmem
    rw [h3] at hl
    obtain ⟨p, hp⟩ := hl.drop hL
    have h6 := allBelow_spec h5 p (hp.lt hL)
    have h7 : ql = leftAuto.go p e.far := hl.unique hL (hp.go e.far)
    have h8 : qr = rightAuto.cls e.near := hr.unique hR ⟨e.near, h4, rfl⟩
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

theorem in_set {{n : Nat}} {{c : Config}} (hn : {START} ≤ n) (h : steps n init = some c) :
    (∃ m d, {START} ≤ m ∧ m < n ∧ steps m init = some d ∧ ShortEnd d) ∨ Inv leftAuto rightAuto (memT table leftAuto rightAuto num) c := by
  have hqs : ∀ s : St, s ∈ [St.A, .B, .C, .D, .E, .F] := by intro s; cases s <;> simp
  rcases runX_inv hqs cert_checked hn h with ⟨m, d, h1, h2, h3, h4⟩ | hi
  · exact .inl ⟨m, d, h1, h2, h3, exit_short h4⟩
  · exact .inr hi

/-- After step {START}: either the regular stretch has run out before, or in state C there are no {LIMIT} ones in a row on the tape. -/
theorem runs_below_{LIMIT} {{n : Nat}} {{c : Config}} (hn : {START} ≤ n) (h : steps n init = some c) (hC : c.st = .C) :
    (∃ m d, {START} ≤ m ∧ m < n ∧ steps m init = some d ∧ ShortEnd d) ∨ ¬ LongRun {LIMIT} c := by
  refine (in_set hn h).imp_right fun hi => ?_
  have ⟨hL, hR⟩ := runX_ok cert_checked
  have hA := runX_also cert_checked
  simp only [also, Bool.and_eq_true] at hA
  exact no_long_run hL hR hA.2.1 (by simp [hC]) hi

/-- The same at any time, with {FAR} in place of {LIMIT}: a run being read and a run being written can touch at the head. -/
theorem runs_below_{FAR} {{n : Nat}} {{c : Config}} (hn : {START} ≤ n) (h : steps n init = some c) :
    (∃ m d, {START} ≤ m ∧ m < n ∧ steps m init = some d ∧ ShortEnd d) ∨ ¬ LongRun {FAR} c := by
  refine (in_set hn h).imp_right fun hi => ?_
  have ⟨hL, hR⟩ := runX_ok cert_checked
  have hA := runX_also cert_checked
  simp only [also, Bool.and_eq_true] at hA
  exact no_long_run hL hR hA.2.2 (by cases c.st <;> simp) hi

#print axioms runs_below_{LIMIT}
#print axioms runs_below_{FAR}

end H726.RunLimit
""")


if __name__ == "__main__":
    main()
