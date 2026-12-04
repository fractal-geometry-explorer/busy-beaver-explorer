import Machine

/-! # The bulk lemma of 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD

Away from the two ends the tape is cut into slots of 6 cells (3 pairs).  A slot is empty, `0 1 0 1 0 1`, or holds a
defect, `0 0 0 1 0 1` (left to right).  The leftward sweep crosses the slots one at a time carrying one of two
patterns: *copy* (state F reading `0 0 1 1 0`) or *cycle* (state B reading `0`).

* `slot_rule`: one slot, for any tape around it: 36 steps in copy mode, 8 in cycle mode.  The mode flips exactly
  when the slot holds a defect, and the slot written behind the head encodes the digit `m xor s`.
* `sweep`: any string of slots, by induction.  The sweep is a two-state transducer on slot strings.
* `digits_eq_scan`: its output digits are `y_k = m xor s_0 xor ... xor s_k`, i.e. running parities.  As power
  series over GF(2) (slot k is the coefficient of z^k), starting in cycle mode after the right-end defect, this is
  `V ↦ V/(1+z)`: one round trip divides the slot series by 1+z (a Pascal triangle mod 2).

Kernel-checked: the four slot rules by `rfl`, the rest by induction.  These rules hold on a slot string of any
length and content; they say nothing about the left-end zone, where the halting question lives (see README). -/

namespace H87199

open TM

/-- A slot, nearest cell first as seen from its right: `false` empty (`0 1 0 1 0 1`), `true` defect (`0 0 0 1 0 1`). -/
def blk : Bool → List Bool
  | false => [true, false, true, false, true, false]
  | true => [true, false, true, false, false, false]

/-- Slots in front of a left stream, the first one nearest the head. -/
def blks : List Bool → Tape → Tape
  | [], L => L
  | s :: ss, L => app (blk s) (blks ss L)

/-- The carried pattern: cycle mode (`true`) is `B` on `0`; copy mode (`false`) is `F` on `0 0 1 1 0`. -/
def pre : Bool → List Bool
  | true => [false]
  | false => [false, false, true, true, false]

def mst : Bool → St
  | true => .B
  | false => .F

/-- What the sweep leaves behind one slot. -/
def out : Bool → Bool → List Bool
  | true, false => [true, true, true, false, true, false]
  | true, true => [true, false]
  | false, false => [true, false, true, false, true, false]
  | false, true => [true, true, true, false, true, false, true, false, true, false]

def cost : Bool → Nat
  | true => 8
  | false => 36

/-- One slot of the leftward sweep, for any tape around it. -/
theorem slot_rule (m s : Bool) (L X : Tape) :
    steps (cost m) ⟨app (blk s) L, app (pre m) X, mst m⟩ =
      some ⟨L, app (pre (xor m s)) (app (out m s) X), mst (xor m s)⟩ := by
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

/-- The bulk lemma: the leftward sweep over any slot string, for any tape around it. -/
theorem sweep (ss : List Bool) : ∀ (m : Bool) (L X : Tape),
    steps (sweepCost m ss) ⟨blks ss L, app (pre m) X, mst m⟩ =
      some ⟨L, app (pre (modeAfter m ss)) (outs m ss X), mst (modeAfter m ss)⟩ := by
  induction ss with
  | nil => intro m L X; rfl
  | cons s ss ih =>
    intro m L X
    exact steps_seq trans (slot_rule m s (blks ss L) X) (ih (xor m s) L (app (out m s) X))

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

end H87199
