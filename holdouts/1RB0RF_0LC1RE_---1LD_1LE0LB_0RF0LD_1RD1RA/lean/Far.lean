import Orbit
import TM.PowSieve

/-!
# 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: the stack map, run far

`run` iterates the proved map `next` of `Orbit.lean`.  The steps are not counted: in the states `A(a)` and `S(a; ...)` the
tape has a 1 more than `a` cells right of the head, which takes at least `a` steps from blank tape (`len_le`).
-/

namespace H55875

open TM

/-- `K` rounds of the map. -/
def run : Nat → State → Option State
  | 0, s => some s
  | K + 1, s => match next s with
    | none => none
    | some s' => run K s'

theorem run_ok : ∀ (K : Nat) (s s' : State) (c : Config), Rel s c → run K s = some s' →
    ∃ t c', steps t c = some c' ∧ Rel s' c' := by
  intro K
  induction K with
  | zero => intro s s' c hr h; cases h; exact ⟨0, c, rfl, hr⟩
  | succ K ih =>
    intro s s' c hr h
    simp only [run] at h
    split at h
    · cases h
    · rename_i s₁ e
      have := step_rel s c hr
      rw [e] at this
      obtain ⟨c₁, ⟨t, ht⟩, h₁⟩ := this
      obtain ⟨u, d, hu, hd⟩ := ih s₁ s' c₁ h₁ h
      exact ⟨_, d, steps_seq trans ht hu, hd⟩

/-- The first number of the state. -/
def State.len : State → Nat
  | .A a => a
  | .S a _ => a
  | .raw _ => 0

theorem rep_at (X : Tape) : ∀ (n i : Nat), i < n → rep n [true, false] X (2 * i) = true := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem len_le {t : Nat} {s : State} {c : Config} (h : steps t init = some c) (hr : Rel s c) : s.len ≤ t := by
  have go : ∀ (a : Nat) (X : Tape), c.r = cons false (rep a [true, false] X) → a ≤ t := by
    intro a X e
    cases a with
    | zero => omega
    | succ a =>
      have := TM.PowSieve.time_ge h (i := 2 * a + 1) (Or.inr (by rw [e]; exact rep_at X (a + 1) a (by omega)))
      omega
  cases s with
  | A a => simp only [Rel] at hr; subst hr; exact go a _ rfl
  | S a cs => simp only [Rel] at hr; subst hr; exact go a _ rfl
  | raw f => exact Nat.zero_le _

/-- Whether the map does not stop within `K` rounds from `A(103)` and is then at a state with first number at least `B`. -/
def far (K B : Nat) : Bool :=
  match run K (.A 103) with
  | none => false
  | some s => decide (B ≤ s.len)

/-- **Bounded run.** If `far K B` evaluates to `true`, the machine does not halt in its first `B` steps. -/
theorem far_ok {K B : Nat} (h : far K B = true) : ∀ t, t ≤ B → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  · cases h
  · rename_i s e
    obtain ⟨u, c, hu, hr⟩ := run_ok K (.A 103) s (AT 103) rfl e
    have h1 := steps_seq trans blank_A103 hu
    have h2 := len_le h1 hr
    have hB := of_decide_eq_true h
    exact TM.PowSieve.runs_to fun _ => ⟨_, _, by omega, h1⟩

/-- No halt in the first 10^845 steps, checked by the kernel. -/
theorem no_halt_kernel : ∀ t, t ≤ 10 ^ 845 → ∃ c, steps t init = some c := far_ok (K := 10000) (by decide +kernel)

end H55875
