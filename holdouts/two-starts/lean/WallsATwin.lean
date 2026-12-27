import TM.Fin
import TM.Rounds
import WallsA

/-!
# 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- and 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF: one question, on a condition

`WallsA.one_table` says that 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF halts from blank tape if and only if the table `FX` of
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---, started in state C, does.  Here that run is compared with the run of
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- itself, from state A, as in `StartTwin.lean` of the F05 pairs (`py/gen_starttwins.py` in the
folder 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---), from which the text below is taken.

A *left-end event* `E m X` is the head in state A at the left end of the tape, nothing written on its left, and to its
right `m` alternating cells `0 1 0 1 ...` and then any tape `X`.  With the block list `[b1, ..., bk]` the tape is
`0 (10)^b1 1 (10)^b2 1 ... (10)^bk 1`, whose alternating run has `m = 2 b1 + 2` cells.  The two runs reach the list [16]
(`E 34 blank`, after 284 steps from A) and the list [32] (`E 66 blank`, after 1241 steps from C): the second is the first
with the word `(10)^16` inserted inside the first block.

`RoundGood m X` says that one round from `E m X`, followed together with the word anywhere inside the alternating run,
never fails or reaches the next left-end event with the word inside its alternating run.

* **`halt_together`**: if `RoundGood` holds at every left-end event of the run from A,
  1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- and 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF halt from blank tape together.

The condition is not proved.  It fails exactly when a round uses up the first block of the run from A.
-/

namespace TwoStarts.WallsATwin

open TM TwoStarts.WallsA

/-- The table of 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---. -/
abbrev FX : St → Bool → Option (Bool × Dir × St) := transN

/-! ## Left-end events -/

/-- `m` alternating cells `b, !b, b, ...` in front of `X`. -/
def alt (b : Bool) : Nat → Tape → Tape
  | 0, X => X
  | m + 1, X => cons b (alt (!b) m X)

/-- The same cells as a list. -/
def altL (b : Bool) : Nat → List Bool
  | 0 => []
  | m + 1 => b :: altL (!b) m

/-- The parity of `m`, as the value of cell `m` of an alternating run that starts with 0. -/
def par : Nat → Bool
  | 0 => false
  | m + 1 => !par m

theorem app_altL : ∀ (b : Bool) (m : Nat) (X : Tape), app (altL b m) X = alt b m X
  | _, 0, _ => rfl
  | b, m + 1, X => by show cons b (app (altL (!b) m) X) = cons b (alt (!b) m X); rw [app_altL]

theorem length_altL : ∀ (b : Bool) (m : Nat), (altL b m).length = m
  | _, 0 => rfl
  | b, m + 1 => by show (altL (!b) m).length + 1 = m + 1; rw [length_altL]

theorem alt_add : ∀ (b : Bool) (p q : Nat) (X : Tape), alt b (p + q) X = alt b p (alt (xor b (par p)) q X)
  | b, 0, q, X => by simp [alt, par]
  | b, p + 1, q, X => by
    rw [Nat.add_right_comm]
    show cons b (alt (!b) (p + q) X) = cons b (alt (!b) p (alt (xor b (!par p)) q X))
    rw [alt_add (!b) p q X]
    cases b <;> cases par p <;> rfl

/-- A left-end event: state A on the left end of the tape, nothing written on the left, and to the right `m`
alternating cells `0 1 0 1 ...` and then any tape `X`.  At a left-end event with the block list
`[b1, ..., bk]`, the tape `0 (10)^b1 1 (10)^b2 1 ... (10)^bk 1` starts with `2 b1 + 2` alternating cells. -/
def E (m : Nat) (X : Tape) : Cfg St := ⟨blank, alt false m X, .A⟩

/-- The inserted word, in the phase that fits after `n` cells of the alternating run. -/
def insAt (n : Nat) : Ins := ⟨true, n, altL (par n) 32⟩

/-- **The lemma about block lists.**  For every length `m` of the alternating run at the left end (twice the first
block plus 2), every rest of the tape `X` and every place `n` inside the run, `E (m + 32) X` (the first block 16
longer) is `E m X` with 32 alternating cells, `(10)^16` in the phase that fits, inserted after `n` cells. -/
theorem event_rel (m : Nat) (X : Tape) (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ m) :
    Rel (insAt n) (E m X) (E (m + 32) X) := by
  have hm : m = n + (m - n) := by omega
  have hm' : m + 32 = n + (32 + (m - n)) := by omega
  refine relR rfl rfl h1 (altL false n) (alt (par n) (m - n) X) (length_altL _ _) ?_ ?_
  · show alt false m X = _
    rw [app_altL, hm, alt_add]; simp
  · show alt false (m + 32) X = _
    rw [app_altL, app_altL, hm', alt_add, alt_add]
    have : par 32 = false := rfl
    simp [this]

/-! ## The condition, round by round -/

/-- The insertion is inside an alternating run of `m` cells at the left end. -/
def InRun (t : Ins) (m : Nat) : Prop := ∃ n, 1 ≤ n ∧ n ≤ m ∧ t = insAt n

/-- One round from `E m X`, with the word anywhere inside the alternating run, never fails or reaches the next
left-end event `E m' X'` with the word inside its alternating run again. -/
def RoundGood (m : Nat) (X : Tape) : Prop :=
  ∀ n, 1 ≤ n → n ≤ m →
    Good FX 10000 (insAt n) (E m X) ∨
      ∃ k t' m' X', 1 ≤ k ∧ trk FX 10000 k (insAt n) (E m X) = some (t', E m' X') ∧ InRun t' m'

/-- A configuration of the start-A run from its fourth left-end event (the block list [16]). -/
def Reach (c : Cfg St) : Prop := ∃ k, steps FX k (E 34 blank) = some c

/-- **The rounds put together.** -/
theorem good_of_lists (H : ∀ m X, Reach (E m X) → RoundGood m X) : Good FX 10000 (insAt 1) (E 34 blank) := by
  refine good_of_rounds FX (fun t c => Reach c ∧ ∃ m X, c = E m X ∧ InRun t m) ?_ _ _
    ⟨⟨0, rfl⟩, 34, blank, rfl, 1, Nat.le_refl 1, by decide, rfl⟩
  rintro t c ⟨hr, m, X, rfl, n, h1, h2, rfl⟩
  rcases H m X hr n h1 h2 with hg | ⟨k, t', m', X', hk, ht, hb⟩
  · exact Or.inl hg
  · refine Or.inr ⟨k, t', E m' X', hk, ht, ?_, m', X', rfl, hb⟩
    obtain ⟨k', -, hk'⟩ := trk_steps FX k ht
    obtain ⟨j, hj⟩ := hr
    exact ⟨j + k', steps_seq FX hj hk'⟩

/-! ## The two runs meet the block lists [16] and [32] -/

/-- The start-A run after 284 steps. -/
def cX : FCfg St := ⟨[], [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true], .A⟩

/-- The start-C run after 1241 steps. -/
def cY : FCfg St := ⟨[], [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true], .A⟩

set_option maxRecDepth 100000 in
theorem at_X : TM.fsteps FX 284 (FCfg.blank .A) = some cX := by decide

set_option maxRecDepth 100000 in
theorem at_Y : TM.fsteps FX 1241 (FCfg.blank .C) = some cY := by decide

theorem cX_eq : cX.toCfg = E 34 blank := by
  show (⟨app [] blank, app [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] blank, .A⟩ : Cfg St) = ⟨blank, _, .A⟩
  rw [app_blank_eq [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] (by decide)]
  rfl

theorem cY_eq : cY.toCfg = E 66 blank := by
  show (⟨app [] blank, app [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] blank, .A⟩ : Cfg St) = ⟨blank, _, .A⟩
  rw [app_blank_eq [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] (by decide)]
  rfl

/-- **One question for two machines**, given the condition on the block lists of the run of
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---. -/
theorem halt_together (H : ∀ m X, Reach (E m X) → RoundGood m X) :
    Halts transN (blankCfg .A) ↔ Halts transX (blankCfg .A) := by
  have hX := halts_iff_of_steps' FX (blank_reaches FX at_X)
  have hY := halts_iff_of_steps' FX (blank_reaches FX at_Y)
  rw [cX_eq] at hX
  rw [cY_eq] at hY
  exact (hX.trans ((halts_iff_of_good FX (event_rel 34 blank 1 (by decide) (by decide)) (good_of_lists H)).trans
    hY.symm)).trans one_table.symm

end TwoStarts.WallsATwin
