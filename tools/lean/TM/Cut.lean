import TM.MacroRun

/-!
# Two ends proved separately, joined at a cut

A machine whose tape has two active ends separated by a long passive block (a *cut*) can be proved to halt one end at
a time.  The *far* end is followed exactly: its states are `Φ`, and from an in-configuration `inC φ T` (the head has
just come through the cut towards the far end; `T` is everything on the near side, **unknown**) it either halts or
comes back to the cut in the out-configuration `outC φ' T` with the near tape untouched (`far_run`, `far_halt`: both
for every `T`).  The *near* end is not followed: all that is asked of it is that it hands the head back
(`near`): from `outC φ' T` the machine reaches `inC φ' T'` for some new near tape `T'`, for every far state.  What
the near end needs in order to do that is a predicate `P b φ T` chosen by its own proof ("the near tape `T` is good
for `b` more hand-backs when the far end is in state `φ`").

`halts_of_far`: if the far end, handed the head again and again, halts within `b` hand-backs (`runsOut`), and the
near end is good for `b` hand-backs, the machine halts.  The far end's run is a computation on `Φ` alone.

Nothing here is about a particular machine.
-/

namespace TM

namespace Cut

open MR (Reach)

variable {Q Φ : Type}

/-- What the far end does with the head: it halts, it comes back in a new state, or its simulation gives up
(`stuck`, which proves nothing). -/
inductive Res (Φ : Type) where
  | halt
  | next (φ : Φ)
  | stuck

/-- The far end, handed the head again after each return, halts within `b` hand-backs. -/
def runsOut (next : Φ → Res Φ) : Nat → Φ → Bool
  | 0, φ =>
    match next φ with
    | .halt => true
    | _ => false
  | b + 1, φ =>
    match next φ with
    | .halt => true
    | .next φ' => runsOut next b φ'
    | .stuck => false

/-- `k` rounds of the far end. -/
def iter (next : Φ → Res Φ) : Nat → Φ → Option Φ
  | 0, φ => some φ
  | k + 1, φ =>
    match next φ with
    | .next φ' => iter next k φ'
    | _ => none

/-- Rounds add up: `k` rounds from `φ` to `ψ`, then a halt within `b` hand-backs from `ψ`. -/
theorem runsOut_iter {next : Φ → Res Φ} : ∀ (k b : Nat) (φ ψ : Φ), iter next k φ = some ψ →
    runsOut next b ψ = true → runsOut next (k + b) φ = true
  | 0, b, φ, ψ, h, hb => by
    simp [iter] at h; subst h; simpa using hb
  | k + 1, b, φ, ψ, h, hb => by
    have e2 : k + 1 + b = (k + b) + 1 := by omega
    rw [e2]
    cases e : next φ with
    | halt => simp [runsOut, e]
    | stuck => simp [iter, e] at h
    | next φ' =>
      simp only [iter, e] at h
      simp only [runsOut, e]
      exact runsOut_iter k b φ' ψ h hb

theorem iter_add {next : Φ → Res Φ} : ∀ (j k : Nat) (φ ψ χ : Φ), iter next j φ = some ψ → iter next k ψ = some χ →
    iter next (j + k) φ = some χ
  | 0, k, φ, ψ, χ, h, hk => by
    simp [iter] at h; subst h; simpa using hk
  | j + 1, k, φ, ψ, χ, h, hk => by
    have e2 : j + 1 + k = (j + k) + 1 := by omega
    rw [e2]
    cases e : next φ with
    | halt => simp [iter, e] at h
    | stuck => simp [iter, e] at h
    | next φ' =>
      simp only [iter, e] at h
      simp only [iter, e]
      exact iter_add j k φ' ψ χ h hk

variable (δ : Q → Bool → Option (Bool × Dir × Q))

/-- **Two ends joined at a cut.**  The far end is exact (`far_run`, `far_halt`, for every near tape), the near end
hands the head back while its budget lasts (`near`), the far end halts within the budget (`runsOut`): the machine
halts. -/
theorem halts_of_far {inC outC : Φ → Tape → Cfg Q} {next : Φ → Res Φ} {P : Nat → Φ → Tape → Prop}
    (far_run : ∀ φ φ', next φ = .next φ' → ∀ T, Reach δ (inC φ T) (outC φ' T))
    (far_halt : ∀ φ, next φ = .halt → ∀ T, Halts δ (inC φ T))
    (near : ∀ b φ φ' T, next φ = .next φ' → P (b + 1) φ T → ∃ T', Reach δ (outC φ' T) (inC φ' T') ∧ P b φ' T') :
    ∀ (b : Nat) (φ : Φ) (T : Tape), runsOut next b φ = true → P b φ T → Halts δ (inC φ T)
  | 0, φ, T, h, _ => by
    cases e : next φ with
    | halt => exact far_halt φ e T
    | next φ' => simp [runsOut, e] at h
    | stuck => simp [runsOut, e] at h
  | b + 1, φ, T, h, hP => by
    cases e : next φ with
    | halt => exact far_halt φ e T
    | stuck => simp [runsOut, e] at h
    | next φ' =>
      simp only [runsOut, e] at h
      obtain ⟨T', hr, hP'⟩ := near b φ φ' T e hP
      exact ((far_run φ φ' e T).trans δ hr).halts δ (halts_of_far far_run far_halt near b φ' T' h hP')

/-- The same from any configuration that reaches an in-configuration. -/
theorem halts_of_reach {inC outC : Φ → Tape → Cfg Q} {next : Φ → Res Φ} {P : Nat → Φ → Tape → Prop}
    (far_run : ∀ φ φ', next φ = .next φ' → ∀ T, Reach δ (inC φ T) (outC φ' T))
    (far_halt : ∀ φ, next φ = .halt → ∀ T, Halts δ (inC φ T))
    (near : ∀ b φ φ' T, next φ = .next φ' → P (b + 1) φ T → ∃ T', Reach δ (outC φ' T) (inC φ' T') ∧ P b φ' T')
    {c : Cfg Q} {b : Nat} {φ : Φ} {T : Tape} (hc : Reach δ c (inC φ T)) (h : runsOut next b φ = true)
    (hP : P b φ T) : Halts δ c :=
  hc.halts δ (halts_of_far δ far_run far_halt near b φ T h hP)

end Cut

end TM
