import Machine

/-! # The bulk lemma of 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC

The mirror image of the sibling 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD: here the slot sweep runs rightward from the
left end.  Away from the two ends the tape is cut into slots of 6 cells (3 pairs).  A slot is empty, `1 0 1 0 1 0`,
or holds a defect, `1 0 1 0 0 0` (left to right).  The rightward sweep crosses the slots one at a time carrying one of
two patterns behind the head: *copy* (state B, the cells to its left `0 1 1 0 1`) or *cycle* (state D, `0`).

* `slot_rule`: one slot (mirror image of the sibling's rule), for any tape around it: 36 steps in copy mode, 8 in cycle mode.  The mode flips exactly
  when the slot holds a defect, and the slot written behind the head encodes the digit `m xor s`.
* `sweep`: any string of slots, by induction.  The sweep is a two-state transducer on slot strings.
* `digits_eq_scan`: its output digits are `y_k = m xor s_0 xor ... xor s_k`, i.e. running parities.  As power
  series over GF(2) (slot k is the coefficient of z^k), starting in cycle mode after the right-end defect, this is
  `V ↦ V/(1+z)`: one round trip divides the slot series by 1+z (a Pascal triangle mod 2).

Kernel-checked: the four slot rules by `rfl`, the rest by induction.  These rules hold on a slot string of any
length and content; they say nothing about the left-end zone, where the halting question lives (see README). -/

namespace H172963

open TM

/-- A slot, left to right: `false` empty (`1 0 1 0 1 0`), `true` defect (`1 0 1 0 0 0`). -/
def blk : Bool → List Bool
  | false => [true, false, true, false, true, false]
  | true => [true, false, true, false, false, false]

/-- Slots in front of a right stream, the first one nearest the head. -/
def blks : List Bool → Tape → Tape
  | [], L => L
  | s :: ss, L => app (blk s) (blks ss L)

/-- The carried pattern left of the head, nearest first: cycle mode (`true`) is `D` after `0`; copy mode (`false`)
is `B` after `1 0 1 1 0`. -/
def pre : Bool → List Bool
  | true => [false]
  | false => [true, false, true, true, false]

def mst : Bool → St
  | true => .D
  | false => .B

/-- What the sweep leaves behind one slot. -/
def out : Bool → Bool → List Bool
  | true, false => [true, true, true, false, true, false]
  | true, true => [true, false]
  | false, false => [true, false, true, false, true, false]
  | false, true => [true, true, true, false, true, false, true, false, true, false]

def cost : Bool → Nat
  | true => 8
  | false => 36

/-- One slot of the rightward sweep, for any tape around it. -/
theorem slot_rule (m s : Bool) (X R : Tape) :
    steps (cost m) ⟨app (pre m) X, app (blk s) R, mst m⟩ =
      some ⟨app (pre (xor m s)) (app (out m s) X), R, mst (xor m s)⟩ := by
  cases m <;> cases s <;> rfl

/-- Steps of a sweep over a slot string. -/
def sweepCost : Bool → List Bool → Nat
  | _, [] => 0
  | m, s :: ss => cost m + sweepCost (xor m s) ss

/-- Mode after a slot string. -/
def modeAfter : Bool → List Bool → Bool
  | m, [] => m
  | m, s :: ss => modeAfter (xor m s) ss

/-- What the sweep leaves behind a slot string, in front of the stream `X`. -/
def outs : Bool → List Bool → Tape → Tape
  | _, [], X => X
  | m, s :: ss, X => outs (xor m s) ss (app (out m s) X)

/-- The bulk lemma: the rightward sweep over any slot string, for any tape around it. -/
theorem sweep (ss : List Bool) : ∀ (m : Bool) (X R : Tape),
    steps (sweepCost m ss) ⟨app (pre m) X, blks ss R, mst m⟩ =
      some ⟨app (pre (modeAfter m ss)) (outs m ss X), R, mst (modeAfter m ss)⟩ := by
  induction ss with
  | nil => intro m X R; rfl
  | cons s ss ih =>
    intro m X R
    exact steps_seq trans (slot_rule m s X (blks ss R)) (ih (xor m s) (app (out m s) X) R)

/-- The digit a slot is given: the written slot `out m s` encodes `m xor s`. -/
def digits : Bool → List Bool → List Bool
  | _, [] => []
  | m, s :: ss => xor m s :: digits (xor m s) ss

/-- Running parities: digit k is `m xor s_0 xor ... xor s_k` (division of the slot series by 1+z). -/
theorem digits_eq_scan (ss : List Bool) : ∀ m : Bool, digits m ss = (List.scanl xor m ss).tail := by
  induction ss with
  | nil => intro m; rfl
  | cons s ss ih =>
    intro m
    simp only [digits, List.scanl, List.tail]
    rw [ih]
    cases ss <;> simp [List.scanl]

/-- The mode on leaving a slot string is the last digit written (the entry mode if there is none). -/
theorem modeAfter_eq (ss : List Bool) : ∀ m : Bool, modeAfter m ss = (digits m ss).getLastD m := by
  induction ss with
  | nil => intro m; rfl
  | cons s ss ih =>
    intro m
    simp only [modeAfter, digits, List.getLastD_cons]
    exact ih (xor m s)

end H172963
