import TM.PairBlocks

/-!
# A machine that burns fuel cannot halt before the fuel is gone

Some machines run a map that multiplies a number by about `p / q` in every round and pays for the round with at most `d`
units of a fuel counter; only a round without enough fuel can halt.  So a state with fuel `f` is good for `f / d` more
rounds, whatever the numbers do, and after them the number is at least `(p / q)^(f / d)`.  A number that is written on
the tape as a block of cells takes at least as many steps to reach.  Together (`burn_steps`): **no halt in the first
`2^X` steps, where `X` is a fixed fraction of the fuel.**  The fuel is itself a huge number, so this goes far beyond
every bound that comes from following the run.
-/

namespace TM.FuelRun

/-- `i` rounds are safe while the fuel lasts, and the size grows by `p / q` in each. -/
theorem burn {σ : Type} {R : σ → Prop} {size fuel : σ → Nat} {d p q : Nat}
    (step : ∀ s, R s → d ≤ fuel s → ∃ s', R s' ∧ fuel s ≤ fuel s' + d ∧ p * size s ≤ q * size s') :
    ∀ i s, R s → d * i ≤ fuel s → ∃ s', R s' ∧ fuel s ≤ fuel s' + d * i ∧ p ^ i * size s ≤ q ^ i * size s' := by
  intro i
  induction i with
  | zero => intro s hs _; exact ⟨s, hs, by omega, by simp⟩
  | succ i ih =>
    intro s hs hf
    rw [Nat.mul_succ] at hf
    obtain ⟨s₁, h₁, f₁, g₁⟩ := step s hs (by omega)
    obtain ⟨s₂, h₂, f₂, g₂⟩ := ih s₁ h₁ (by omega)
    refine ⟨s₂, h₂, by rw [Nat.mul_succ]; omega, ?_⟩
    calc p ^ (i + 1) * size s = p ^ i * (p * size s) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ p ^ i * (q * size s₁) := Nat.mul_le_mul_left _ g₁
      _ = q * (p ^ i * size s₁) := Nat.mul_left_comm ..
      _ ≤ q * (q ^ i * size s₂) := Nat.mul_le_mul_left _ g₂
      _ = q ^ (i + 1) * size s₂ := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm q]

variable {Q : Type} {tr : Q → Bool → Option (Bool × Dir × Q)} {q₀ : Q}

/-- A 1 at distance `i` left of the head shows that at least `i` steps were made. -/
theorem time_left {T i : Nat} {c : Cfg Q} (h : TM.steps tr T (blankCfg q₀) = some c) (hc : c.l i = true) :
    ∃ c', TM.steps tr i (blankCfg q₀) = some c' := by
  have hT : i ≤ T := Classical.byContradiction fun hn => by
    have := (PairBlocks.support tr T 0 c (fun _ _ => ⟨rfl, rfl⟩) h i (by omega)).1
    rw [hc] at this; cases this
  rw [show T = i + (T - i) by omega] at h
  exact steps_le tr h

/-- The same for a 1 right of the head. -/
theorem time_right {T i : Nat} {c : Cfg Q} (h : TM.steps tr T (blankCfg q₀) = some c) (hc : c.r (i + 1) = true) :
    ∃ c', TM.steps tr i (blankCfg q₀) = some c' := by
  have hT : i ≤ T := Classical.byContradiction fun hn => by
    have := (PairBlocks.support tr T 0 c (fun _ _ => ⟨rfl, rfl⟩) h i (by omega)).2
    rw [hc] at this; cases this
  rw [show T = i + (T - i) by omega] at h
  exact steps_le tr h

/-- **No halt in the first `2^X` steps**, for `X` up to `a / (b d)` of the fuel, when `2^a ≤ (p / q)^b`. -/
theorem burn_steps {σ : Type} {R : σ → Prop} {size fuel : σ → Nat} {d p q : Nat}
    (step : ∀ s, R s → d ≤ fuel s → ∃ s', R s' ∧ fuel s ≤ fuel s' + d ∧ p * size s ≤ q * size s')
    (time : ∀ s, R s → ∃ c, TM.steps tr (size s) (blankCfg q₀) = some c)
    {a b : Nat} (hq : 0 < q) (hab : 2 ^ a * q ^ b ≤ p ^ b) {s : σ} (hs : R s) (h₁ : 1 ≤ size s)
    (X j : Nat) (hj : d * (b * j) ≤ fuel s) (hX : X ≤ a * j) :
    ∃ c, TM.steps tr (2 ^ X) (blankCfg q₀) = some c := by
  obtain ⟨s', hs', -, hg⟩ := burn step (b * j) s hs hj
  have hb : 2 ^ (a * j) * q ^ (b * j) ≤ p ^ (b * j) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hab j
  have hq' : 0 < q ^ (b * j) := Nat.pow_pos hq
  have h₂ : 2 ^ (a * j) ≤ size s' := by
    refine Nat.le_of_mul_le_mul_left ?_ hq'
    calc q ^ (b * j) * 2 ^ (a * j) = 2 ^ (a * j) * q ^ (b * j) := Nat.mul_comm ..
      _ ≤ p ^ (b * j) := hb
      _ ≤ p ^ (b * j) * size s := Nat.le_mul_of_pos_right _ h₁
      _ ≤ q ^ (b * j) * size s' := hg
  have h₃ : 2 ^ X ≤ size s' := Nat.le_trans (Nat.pow_le_pow_right (by decide) hX) h₂
  obtain ⟨c, hc⟩ := time s' hs'
  rw [show size s' = 2 ^ X + (size s' - 2 ^ X) by omega] at hc
  exact steps_le tr hc

end TM.FuelRun
