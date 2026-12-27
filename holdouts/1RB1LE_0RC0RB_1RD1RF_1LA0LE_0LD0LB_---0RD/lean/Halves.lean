import Machine
import TM.DialogueFind

/-!
# The two rounds of 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD, followed in Lean

At the start of a round the tape is a fixed left end of 73 cells (`left false` or `left true`), then a word `w`, then blank
tape, and the head is on the ninth cell in state E (`rcfg`).  The left end works by itself (`leftRun`): it enters `w` with a
fixed dialogue (`visits`), adds `011011` in front of `w` and becomes the other left end.  What the dialogue does to `w` is
followed by `half` (`TM.Dialogue`).  `far_sound`: if `far` does its rounds, the machine is still running
after them, and one of them alone took at least 2^M - 1 steps.
-/

namespace H65208

open TM TM.Dlg

/-- The cells of the left end from the ninth on, in the two kinds of rounds. -/
def left : Bool → List Bool
  | false => [true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true,
    true, false, true, true, false, true, true, false, true, true, false, false, true, true, true, false, true,
    true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false,
    true, true, true, false, false, false, false, false, true, true, true, false, true, true]
  | true => [true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true,
    true, false, true, true, false, true, true, false, true, true, false, false, true, true, true, false, true,
    true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false,
    false, false, false, false, false, false, false, false, true, true, false, false, true, true]

/-- The first eight cells, nearest to the head first. -/
def far8 : List Bool := [false, false, true, true, true, false, false, true]

/-- The start of a round. -/
def rcfg (p : Bool) (w : List Bool) : Config := ⟨app far8 blank, app (left p) (app w blank), .E⟩

def visit (q r : St) : Letter St := ⟨q, none, r⟩

/-- The entries of the left end into the word in one round. -/
def visits : Bool → Runs St
  | false => [([visit .D .A], 1), ([visit .B .D], 7)]
  | true => [([visit .D .A, visit .B .D], 4), ([visit .B .D], 8)]

def head6 : List Bool := [false, true, true, false, true, true]

/-- The left end of a round, whatever the word is. -/
def leftOK (p : Bool) (k : Nat) : Bool :=
  leftRun trans k far8 (left p) .E (den (visits p)) = some (far8, left (!p) ++ head6, .E, [])

theorem left_false : leftOK false 3520 = true := by decide +kernel
theorem left_true : leftOK true 3658 = true := by decide +kernel

theorem round_sound (p : Bool) (w w' : List Bool) (c : Nat)
    (h : Side trans (den (visits p)) c (app w blank) (app w' blank)) :
    ∃ n, c ≤ n ∧ steps n (rcfg p w) = some (rcfg (!p) (head6 ++ w')) := by
  have key : ∀ k, leftOK p k = true → ∃ n, c ≤ n ∧ steps n (rcfg p w) = some (rcfg (!p) (head6 ++ w')) := by
    intro k hk
    obtain ⟨n, hn, e⟩ := leftRun_sound trans k _ _ _ _ _ _ _ (of_decide_eq_true hk) c _ _ h
    refine ⟨n, hn, e.trans ?_⟩
    rw [rcfg, ← app_app, app_app head6]
  cases p
  · exact key _ left_false
  · exact key _ left_true

def ix : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

instance : Inhabited St := ⟨.A⟩

/-- The tables for blocks of `M` cells. -/
def env (M : Nat) : Env St := mkEnv trans #[.A, .B, .C, .D, .E, .F] ix M

/-- `r` rounds from the word `w`; the largest size seen. -/
def far (e : Env St) : Nat → Bool → List Bool → S St → Nat → Option Nat
  | 0, _, _, _, M => some M
  | r + 1, p, w, s, M =>
    match half e (visits p) w s with
    | (some (v, M'), s) => far e r (!p) (head6 ++ (trim v).reverse) s (max M M')
    | (none, _) => none

theorem far_sound (e : Env St) (he : e.δ = trans) (r : Nat) (p : Bool) (w : List Bool) (s : S St) (M M' : Nat)
    (h : far e r p w s M = some M') : ∃ n c, (2 ^ M' ≤ n + 1 ∨ M' = M) ∧ steps n (rcfg p w) = some c := by
  induction r generalizing p w s M with
  | zero => simp only [far, Option.some.injEq] at h; exact ⟨0, _, .inr h.symm, rfl⟩
  | succ r ih =>
    rw [far] at h
    split at h
    · next v M₁ s₁ e1 =>
      obtain ⟨c, hc, hs⟩ := half_sound e (visits p) w s v M₁ (by rw [e1])
      rw [← trim_app, he] at hs
      obtain ⟨n, hn, e2⟩ := round_sound p w _ c hs
      obtain ⟨m, d, hm, e3⟩ := ih _ _ _ _ h
      refine ⟨n + m, d, ?_, steps_seq trans e2 e3⟩
      rcases hm with hm | hm
      · exact .inl (by omega)
      · rcases Nat.le_total M M₁ with h1 | h1
        · rw [Nat.max_eq_right h1] at hm; rw [hm]; exact .inl (by omega)
        · rw [Nat.max_eq_left h1] at hm; exact .inr hm
    · cases h

/-- Cells without the blank ones at the end. -/
def strip (l : List Bool) : List Bool := (trim l.reverse).reverse

theorem strip_app (l : List Bool) : app (strip l) blank = app l blank := by
  rw [strip, trim_app, List.reverse_reverse]

/-- The word after `n` steps, if a round of the kind `true` starts there. -/
def wordAt (n : Nat) : Option (List Bool) :=
  match fsteps n (FCfg.blank .A) with
  | some c =>
    let r := strip c.r
    if c.st = .E ∧ strip c.l = far8 ∧ r.take 65 = left true then some (r.drop 65) else none
  | none => none

theorem wordAt_sound (n : Nat) (w : List Bool) (h : wordAt n = some w) : steps n init = some (rcfg true w) := by
  unfold wordAt at h
  split at h
  · next c hc =>
    simp only at h
    split at h
    · next h1 =>
      obtain ⟨h1, h2, h3⟩ := h1
      simp only [Option.some.injEq] at h
      refine (blank_reaches trans hc).trans ?_
      simp only [FCfg.toCfg, rcfg, h1, ← h2, ← h3, ← h, app_app, List.take_append_drop, strip_app]
    · cases h
  · cases h

/-- `r` rounds from step `n` on, with blocks of nine cells. -/
def farBlank (n r : Nat) : Option Nat :=
  match wordAt n with
  | some w => far (env 9) r true w { pred := {}, dflt := #[.D, .D, .E, .A, .A, .D, .D, .D, .E, .A, .A, .D], lev := #[] } 0
  | none => none

theorem farBlank_sound (n₀ r M : Nat) (hM : M ≠ 0) (h : farBlank n₀ r = some M) :
    ∃ n c, 2 ^ M ≤ n + 1 ∧ steps n init = some c := by
  unfold farBlank at h
  split at h
  · next w hw =>
    obtain ⟨n, c, hn, e⟩ := far_sound (env 9) rfl r true w _ 0 M h
    rcases hn with hn | hn
    · exact ⟨n₀ + n, c, by omega, steps_seq trans (wordAt_sound n₀ w hw) e⟩
    · exact absurd hn hM
  · cases h

end H65208
