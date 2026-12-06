import Counter

/-!
# 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB: the present era is a counter of 540 bits

At step 1,081,420 (the turnaround of turn 543, `N = 7`) the word left of the block of ones is a fixed top of 28
blocks, `aabbabbaabbbbaaaaaaaaaaaaaab` from the left (`a` = bit 0, `b` = bit 1), above 512 blocks `a`: the
counter is `0^512` under the top (`era_start`, compiled evaluation of the first 1,081,420 steps). From there on
`Counter.lean` applies: the machine is the counter `wtr` fed one F per tick (`present_era_reach`), and it halts as
soon as a D or an F overflows the top (`present_era_halts`). If instead an A overflows, the era ends without a
halt (the left end grows, `LeftEnd.lean`); that case is not covered here.

So whether this era ends in a halt is a question about a 540-bit counter started at 0, with no Turing machine
left in it. `counter/README.md` and `runout/` say what is known about it.
-/

namespace H6741

open TM

/-- The fixed top of the present era, lowest bit first (the word reads `aabbabbaabbbbaaaaaaaaaaaaaab` from the
left). -/
def topBits : List Bool :=
  [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false,
   true, true, true, true, false, false, true, true, false, true, true, false, false]

/-- The counter at the start of the present era: 512 zero bits under the top. -/
def era0 : List Bool := List.replicate 512 false ++ topBits

/-- The cells of a word, nearest first. -/
def encW : List Bool → List Bool
  | [] => []
  | b :: ws => enc b ++ encW ws

theorem wt_eq (ws : List Bool) (X : Tape) : wt ws X = app (encW ws) X := by
  induction ws with
  | nil => rfl
  | cons b ws ih => simp only [wt, encW, ih, app_app]

theorem ones_eq (k : Nat) (X : Tape) : ones k X = app (List.replicate k true) X := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ones_succ, ih]; rfl

/-- The first 1,081,420 steps from blank tape, evaluated on lists. -/
theorem era_start_f :
    TM.fsteps trans 1081420 (FCfg.blank .A) = some ⟨List.replicate 7 true ++ false :: encW era0, [], .C⟩ := by
  native_decide

/-- Turn 543 begins: the turnaround `W 0 1^7 C>0` with the counter at `era0`. -/
theorem era_start : Reach init (TA (wt era0 blank) (6 * 1 + 1)) := by
  have h := blank_reaches trans era_start_f
  refine ⟨1081420, ?_⟩
  show TM.steps trans 1081420 (blankCfg St.A) = _
  rw [h]
  unfold TA FCfg.toCfg
  rw [ones_eq, wt_eq]
  rfl

/-- While the counter has not overflowed, the machine reaches the turnaround of each tick and does not halt. -/
theorem present_era_reach (k : Nat) (ws : List Bool) (h : iter k era0 = some ws) :
    Reach init (TA (wt ws blank) (6 * (1 + k) + 1)) :=
  era_start.trans (era_reach k 1 era0 ws h)

/-- If the counter overflows with a D or an F, the machine halts. -/
theorem present_era_halts (k : Nat) (ws : List Bool) (h : iter k era0 = some ws)
    (hx : (wtr ws .F).2 = some .F ∨ (wtr ws .F).2 = some .D) : HaltsFromBlank := by
  obtain ⟨a, ha⟩ := era_start
  obtain ⟨m, c', hm, hc⟩ := era_halts k 1 era0 ws h hx
  exact ⟨a + m, c', steps_seq trans ha hm, hc⟩

/-- The counter's length never changes (so the word keeps its 540 blocks all era long). -/
theorem iter_length (k : Nat) : ∀ ws ws' : List Bool, iter k ws = some ws' → ws'.length = ws.length := by
  induction k with
  | zero => intro ws ws' h; simp [iter] at h; subst h; rfl
  | succ k ih =>
    intro ws ws' h
    simp only [iter] at h
    cases hw : wtr ws .F with
    | mk w₁ o =>
      rw [hw] at h
      cases o with
      | some _ => cases h
      | none =>
        have := wtr_length ws .F
        rw [hw] at this
        rw [ih w₁ ws' h, this]

end H6741
