#!/usr/bin/env python3
"""A halt needs the regular blocks at one end of the tape to run out, for machines that replace the block at that end from time to time.

Like tools/py/dfapair_exit.py, but the block next to the end may be short while a new one grows, as long as a long regular stretch
lies behind it. With that end on the left (END = L):
  near automaton (left half tape, read from the end): the whole word until its last RMIN cells are regular; then only the last KN cells;
  far automaton (right half tape, read from the far end): the last KF cells, the number of regular cells in a row (up to CAP), and the
    cells since the last stretch of P + CAP regular cells ended, as long as they are one of the fillers seen near the end (up to J cells).
Regular means period P, with the words that the run shows near the end between steps START and STOP.
Exits: the near half tape is a whole word and the situation is not one of the `turns`: head state, cell under the head, near word, filler
and the stretch behind it, as they occur in the run between START and STOP. Everything else must be closed and free of halts.
Lean checks this (tools/lean/TM/DfaPairExit.lean) and gives `halts_needs_short_end`. For END = R the two sides are exchanged.

usage: shield_exit.py MACHINE END P KF KN RMIN CAP J START STOP LEAN_DIR
  writes LEAN_DIR/Shield.lean and LEAN_DIR/ShieldProof.lean; LEAN_DIR/Machine.lean must exist (its namespace is used)
"""
import collections
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dfapair_exit import Machine, table  # noqa: E402

LONG = 150  # near words are kept up to this length


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


class Abstraction:
    def __init__(self, p, kf, kn, rmin, cap, j):
        self.p, self.kf, self.kn, self.rmin, self.cap, self.j = p, max(kf, p), kn, rmin, cap, j
        self.far_words, self.near_words, self.fillers = set(), set(), None
        self.far0, self.near0 = ("0" * self.kf, -1, None), ("word", "")

    def far(self, q, b):
        w, c, j = q
        if w[-self.p] == b and w[-self.p:] in self.far_words:
            c2 = min(self.cap, c + 1)
        else:
            c2 = 0 if (w + b)[-self.p:] in self.far_words else -1
        if c2 == self.cap:
            j2 = ""
        elif c == self.cap:
            j2 = b
        else:
            j2 = j + b if j is not None and len(j) < self.j else None
        if j2 and self.fillers is not None and j2 not in self.fillers:
            j2 = None
        return (w + b)[-self.kf:], c2, j2

    def near(self, q, b):
        if q[0] == "behind":
            return "behind", (q[1] + b)[-self.kn:]
        if q[0] == "none":
            return q
        w = q[1] + b
        if w == "0":
            return self.near0
        if len(w) >= self.rmin and w[-self.p:] in self.near_words and w[-self.rmin:-self.p] == w[self.p - self.rmin:]:
            return "behind", w[-self.kn:]
        return ("word", w) if len(w) < LONG else ("none",)


def find_words(m, a, start, stop):
    p = a.p
    for n, (t, x, s, end) in enumerate(m.run(stop)):
        if n < start:
            continue
        if end - x < 60:
            for j in range(0, 40, 3):
                y = x - 1 - j
                if all(t[y - i] == t[y - i - p] for i in range(40)):
                    a.far_words |= rotations("".join(map(str, t[y - p + 1:y + 1])))
                    break
        if n % 50 == 0 and 200 < end - x < 230:
            y = x + 60
            if all(t[y + i] == t[y + i + p] for i in range(40)):
                a.near_words |= rotations("".join(map(str, t[y + p:y:-1])))


def find_turns(m, a, start, stop):
    """{(state, symbol, filler, near word): cells of the filler and of the stretch behind it, farthest first}"""
    span, turns, fillers, seen = a.j + a.cap + 4 * a.p, {}, {""}, set()
    for n, (t, x, s, end) in enumerate(m.run(stop)):
        if n < start or end - x >= LONG:
            continue
        key = s, t[x], tuple(t[x + 1:end + 1]), tuple(t[x - span:x])
        if key in seen:
            continue
        seen.add(key)
        near = a.near0
        for b in key[2][::-1]:
            near = a.near(near, str(b))
        if near[0] != "word":
            continue
        far = a.far0
        for b in key[3]:
            far = a.far(far, str(b))
        assert far[2] is not None, ("no regular stretch behind a turn at step", n)
        size = len(far[2]) + a.p + a.cap
        cells = "".join(map(str, key[3][span - size:]))
        assert turns.setdefault((s, t[x], far[2], near[1]), cells) == cells, ("two stretches for one filler", n)
        fillers.add(far[2])
    a.fillers = {f[:i] for f in fillers for i in range(len(f) + 1)}
    return turns


def closure(m, a, turns, start):
    nxt, edges = (a.far, a.near), ({}, {})
    pred, wait = ([collections.defaultdict(list) for _ in "ab"] for _ in "ab")
    seen, exits, todo, done = set(), set(), collections.deque(), set()

    def add(s, b, far, near):
        c = s, b, far, near
        if c in seen:
            return
        seen.add(c)
        assert near != ("none",), "a near word longer than LONG"
        if near[0] == "word" and (s, b, far[2], near[1]) not in turns:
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

    for n, (t, x, s, end) in enumerate(m.run(start)):
        if n == start:
            lo = next(i for i in range(len(t)) if t[i] or i == x)
            far, near = push(0, a.far0, "0"), push(1, a.near0, "0")
            for b in t[lo:x]:
                far = push(0, far, str(b))
            for b in t[max(end, x):x:-1]:
                near = push(1, near, str(b))
            add(s, t[x], far, near)
    while todo:
        s, b, far, near = todo.popleft()
        w, d, n = m.tr[s, b]
        side = 1 if d == 1 else 0  # the side the next cell comes from
        moved = push(1 - side, (far, near)[1 - side], str(w))
        popped = (far, near)[side]
        if (side, popped, n, moved) in done:
            continue
        done.add((side, popped, n, moved))
        wait[side][popped].append((n, moved))
        for q, y in list(pred[side][popped]):
            add(n, int(y), *((q, moved) if side == 0 else (moved, q)))
    return seen, exits, edges


def main():
    text, end, *numbers, lean = sys.argv[1:]
    p, kf, kn, rmin, cap, j, start, stop = (int(float(x)) for x in numbers)
    ns = re.search(r"^namespace (\S+)", open(os.path.join(lean, "Machine.lean")).read(), re.M).group(1)
    m, a = Machine(text, end), Abstraction(p, kf, kn, rmin, cap, j)
    find_words(m, a, start, stop)
    turns = find_turns(m, a, start, stop)
    seen, exits, edges = closure(m, a, turns, start)
    # a filler that no exit or turn of the closed set needs does no harm; every turn of the run is in the set
    far, rows_far = table(a.far0, edges[0])
    near, rows_near = table(a.near0, edges[1])
    big = 1 + max(len(q[1]) for q in near if q[0] == "word")
    rank = [big] * len(rows_near)
    for q, i in near.items():
        if q[0] == "word":
            rank[i] = len(q[1])
    good = sorted({(c[0], c[1], near[c[3]], far[c[2]]) for c in seen if c[3][0] == "word" and c not in exits})
    print(len(turns), "turns;", len(seen), "situations,", len(exits), "of them exits; automata of", len(rows_far), "and",
          len(rows_near), "states; short words of up to", big - 1, "cells, at turns up to", max(len(k[3]) for k in turns))
    fars = sorted({(c[p + cap:][::-1], c[:p + cap][::-1]) for c in turns.values()})
    stretches, nears = sorted({v for _, v in fars}), sorted({k[3][::-1] for k in turns})
    fi, ni = {w: i for i, w in enumerate(fars)}, {w: i for i, w in enumerate(nears)}
    listed = " ".join(f"{s} {b} {fi[c[p + cap:][::-1], c[:p + cap][::-1]]} {ni[w[::-1]]}" for (s, b, _, w), c in sorted(turns.items()))
    # blank cells before the first 1 do not count, so blocks that start with 0 may have to be left out
    every = sorted({(w * rmin)[:rmin][::-1] for w in a.near_words})
    for blocks in (every, [v for v in every if v[-1] == "1"]):
        ends = {(i, v): i for i in range(len(rows_near)) for v in blocks}
        for i, v in ends:
            q = i
            for b in v[::-1]:
                q = rows_near[q][int(b)]
            ends[i, v] = q
        if all(rank[q] == big for q in ends.values()):
            break
    side, other = ("left", "right") if end == "L" else ("right", "left")
    near_half, far_half = ("c.l", "tail c.r") if end == "L" else ("tail c.r", "c.l")
    left, right = ("nearAuto", "farAuto") if end == "L" else ("farAuto", "nearAuto")
    exit_args = "(s : St) (h : Bool) (qn qf : Nat)" if end == "L" else "(s : St) (h : Bool) (qf qn : Nat)"
    pair = "qn qf" if end == "L" else "qf qn"
    qn, qf = ("ql", "qr") if end == "L" else ("qr", "ql")
    hn, hf, hN, hF = ("hl", "hr", "hL", "hR") if end == "L" else ("hr", "hl", "hR", "hL")
    argsA = ("(nearAuto.cls (turn i).near) (farAuto.go p (turn i).far)" if end == "L" else
             "(farAuto.go p (turn i).far) (nearAuto.cls (turn i).near)")
    states = "[.A, .B, .C, .D, .E, .F]"
    words = [" ".join(f"{x} {y}" for x, y in rows) for rows in (rows_far, rows_near)]
    command = "python3 tools/py/shield_exit.py " + " ".join(sys.argv[1:-1]) + " LEAN_DIR"
    with open(os.path.join(lean, "Shield.lean"), "w") as f:
        f.write(f"""import Machine
import TM.DfaPairExit

/-! Two automata ({len(rows_near)} states for the {side} half tape, {len(rows_far)} for the {other} one), the exits, and the test of the set they give.
Written by `{command}`; the theorem is in `ShieldProof.lean`. -/

namespace {ns}.Shield

open TM TM.DfaPair

def num : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def stOf : Nat → St
  | 0 => .A | 1 => .B | 2 => .C | 3 => .D | 4 => .E | _ => .F

def numbers (s : String) : Array Nat := ((s.splitOn " ").map String.toNat!).toArray

def cells (s : String) : List Bool := s.toList.map (· == '1')

def farAuto : Dfa := Dfa.ofString "{words[0]}"

def nearAuto : Dfa := Dfa.ofString "{words[1]}"

/-- Number of cells of a short {side} half tape, by state of its automaton; {big} stands for "not known to be short". -/
def rankTable : Array Nat := numbers "{' '.join(map(str, rank))}"

def rank (q : Nat) : Nat := rankTable.getD q {big}

/-- The states of the automata at the turns, as one number each. -/
def goodKeys : Array Nat := numbers "{' '.join(str(((s * 2 + b) * len(rows_near) + x) * len(rows_far) + y) for s, b, x, y in good)}"

def key (s : St) (h : Bool) (qn qf : Nat) : Nat := ((num s * 2 + h.toNat) * nearAuto.n + qn) * farAuto.n + qf

def goodTable : ByteArray :=
  goodKeys.foldl (fun t k => t.set! k 1) (ByteArray.mk (Array.replicate (12 * nearAuto.n * farAuto.n) 0))

/-- Exits: the {side} half tape is short, and the situation is not a turn. -/
def exit {exit_args} : Bool := decide (rank qn < {big}) && goodTable.get! (key s h qn qf) == 0

/-- Stretches of {p + cap} cells of period {p}, nearest cell first. -/
def stretches : Array (List Bool) := (("{' '.join(stretches)}".splitOn " ").map cells).toArray

/-- The fillers between the head and such a stretch at the turns, nearest cell first. -/
def fillers : Array (List Bool) := (("{' '.join(u for u, _ in fars)}".splitOn " ").map cells).toArray

/-- For each filler, the place of the stretch behind it. -/
def behind : Array Nat := numbers "{' '.join(str(stretches.index(v)) for _, v in fars)}"

/-- The {side} half tapes at the turns, nearest first. -/
def nears : Array (List Bool) := (("{' '.join(nears)}".splitOn " ").map cells).toArray

/-- The {len(turns)} turns: state, cell under the head, place in `fillers`, place in `nears`. -/
def turnNumbers : Array Nat := numbers "{listed}"

/-- A turn near the {side} end: state, cell under the head, the nearest cells on its {other}, all cells on its {side}. -/
structure Turn where
  st : St
  h : Bool
  far : List Bool
  near : List Bool

def turn (i : Nat) : Turn :=
  ⟨stOf (turnNumbers.getD (4 * i) 0), turnNumbers.getD (4 * i + 1) 0 == 1, fillers.getD (turnNumbers.getD (4 * i + 2) 0) [] ++
    stretches.getD (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0) [],
    nears.getD (turnNumbers.getD (4 * i + 3) 0) []⟩

def turnCount : Nat := {len(turns)}

/-- The regular blocks of the {side} half tape: {rmin} cells of period {p}, nearest first. -/
def blocks : List (List Bool) := ("{' '.join(blocks)}".splitOn " ").map cells

/-- The states that `stretches[k]` leads to, whatever lies behind it (few: the cells are enough to know the state, but the automaton has a
dead state for tapes that the set does not need). -/
def goalsAt (k : Nat) : List Nat :=
  (List.range farAuto.n).foldl (fun l q => let x := farAuto.go q (stretches.getD k []); if l.contains x then l else x :: l) []

def goals : Array (List Nat) := ((List.range stretches.size).map goalsAt).toArray

/-- The words of short states are no longer than their rank; `goals` is right; no exit
of the set is a turn; and a {side} half tape with one of the `blocks` in it is not in a short state. -/
def also (mem : St → Bool → Nat → Nat → Bool) : Bool :=
  nearAuto.rankOk {big} rank &&
  allBelow (fun k => let w := stretches.getD k []; let g := goals.getD k []; allBelow (fun q => g.contains (farAuto.go q w)) farAuto.n) stretches.size &&
  allBelow (fun i => decide (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0 < stretches.size) &&
    let e := turn i
    let qn := nearAuto.cls e.near
    (goals.getD (behind.getD (turnNumbers.getD (4 * i + 2) 0) 0) []).all fun g =>
      let qf := farAuto.go g (fillers.getD (turnNumbers.getD (4 * i + 2) 0) [])
      !(mem e.st e.h {pair} && exit e.st e.h {pair})) turnCount &&
  (blocks.all fun v => allBelow (fun q => decide ({big} ≤ rank (nearAuto.go q v))) nearAuto.n) &&
  allBelow (fun q => decide (rank q < {big}) || [false, true].all fun b => decide ({big} ≤ rank (nearAuto.next q b))) nearAuto.n

def table : ByteArray := tableX trans {left} {right} {states} num stOf exit .A {start}

def cert : Bool := runX trans {left} {right} {states} num exit .A {start} also table

end {ns}.Shield
""")
    with open(os.path.join(lean, "ShieldProof.lean"), "w") as f:
        f.write(f"""import Shield

/-! The machine can halt only after the regular blocks at the {side} end of its tape have run out: a closed set given by two automata, with
exits, computed and checked by compiled evaluation (`native_decide`). Written by `tools/py/shield_exit.py`. -/

namespace {ns}.Shield

open TM TM.DfaPair

/-- Once the automaton of the {side} half tape has left the short states, it does not come back to them. -/
theorem not_short {{q : Nat}} (hA : nearAuto.ok = true) (hq : q < nearAuto.n) (h : {big} ≤ rank q)
    (H : allBelow (fun q => decide (rank q < {big}) || [false, true].all fun b => decide ({big} ≤ rank (nearAuto.next q b)))
      nearAuto.n = true) : ∀ w : List Bool, {big} ≤ rank (nearAuto.go q w) ∧ nearAuto.go q w < nearAuto.n
  | [] => ⟨h, hq⟩
  | b :: w => by
    obtain ⟨h1, h2⟩ := not_short hA hq h H w
    have h3 := allBelow_spec H _ h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    rcases h3 with h3 | h3
    · omega
    · have h4 := List.all_eq_true.1 h3 b (by cases b <;> simp)
      simp only [decide_eq_true_eq] at h4
      exact ⟨h4, next_lt hA h2 b⟩

theorem go_append (A : Dfa) (q : Nat) (v : List Bool) : ∀ u : List Bool, A.go q (u ++ v) = A.go (A.go q v) u
  | [] => rfl
  | b :: u => by
    show A.next (A.go q (u ++ v)) b = A.next (A.go (A.go q v) u) b
    rw [go_append A q v u]

/-- The head is at most {big - 1} cells away from the blank tape on the {side}, none of the regular `blocks` of {rmin} cells lies between, and the
situation is none of the {len(turns)} turns. At each turn
{p + cap} cells of period {p} lie on the {other} of the head, at most {max(len(k[2]) for k in turns)} cells away. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, {near_half} = app w blank ∧ w.length ≤ {big - 1}) ∧
    (¬ ∃ w v t, v ∈ blocks ∧ {near_half} = app w (app v t)) ∧
    ¬ ∃ i, i < turnCount ∧ c.st = (turn i).st ∧ c.r 0 = (turn i).h ∧ {near_half} = app (turn i).near blank ∧
      ∃ t, {far_half} = app (turn i).far t

/-- `w` ends in {p + cap} cells of period {p} that are not all 0, after at most `n` other cells. -/
def shielded (n : Nat) (w : List Bool) : Bool :=
  let v := w.drop (w.length - {p + cap})
  decide ({p + cap} ≤ w.length) && decide (w.length ≤ n + {p + cap}) && v.any id && v.drop {p} == v.take {cap}

/-- Every turn has a regular stretch behind a filler of at most {max(len(k[2]) for k in turns)} cells. -/
theorem turns_shielded : allBelow (fun i => shielded {max(len(k[2]) for k in turns)} (turn i).far) turnCount = true := by native_decide

theorem cert_checked : cert = true := by native_decide

/-- If the machine halts from blank tape, its regular blocks on the {side} run out before: at some time after step {start} the head is near the
{side} end, and the situation is not one of the turns. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, {start} ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := cert_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  obtain ⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩ := hA
  have hq : rank {qn} < {big} := by
    simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1
  refine ⟨n, c, hn, hc, ?_, ?_, ?_⟩
  · obtain ⟨w, h1, h2⟩ := length_le {hN} hA1 {hn} hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨w, v, t, hv, e⟩
    rw [e] at {hn}
    obtain ⟨p1, hp1⟩ := {hn}.drop {hN}
    obtain ⟨p, hp⟩ := hp1.drop {hN}
    have h1 := allBelow_spec (List.all_eq_true.1 hA4 v hv) p (hp.lt {hN})
    simp only [decide_eq_true_eq] at h1
    have h2 := (not_short {hN} ((hp.go v).lt {hN}) h1 hA5 w).1
    rw [← {hn}.unique {hN} ((hp.go v).go w)] at h2
    omega
  · rintro ⟨i, hi, h1, h2, h3, ⟨t, h4⟩⟩
    have h5 := allBelow_spec hA3 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    rw [h4] at {hf}
    obtain ⟨p, hp⟩ := {hf}.drop {hF}
    have h6 := allBelow_spec (allBelow_spec hA2 _ h5.1) p (hp.lt {hF})
    have h7 : {qf} = farAuto.go p (turn i).far := {hf}.unique {hF} (hp.go (turn i).far)
    have h8 : {qn} = nearAuto.cls (turn i).near := {hn}.unique {hN} ⟨(turn i).near, h3, rfl⟩
    have h9 := List.all_eq_true.1 h5.2 _ (List.contains_iff_mem.1 h6)
    rw [← go_append] at h9
    change (!(memT table {left} {right} num (turn i).st (turn i).h {argsA} && exit (turn i).st (turn i).h {argsA})) = true at h9
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h9
    cases h9

#print axioms halts_needs_short_end

end {ns}.Shield
""")


if __name__ == "__main__":
    main()
