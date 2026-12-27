import Bound

/-!
# Space Needle: the checked terms as a number of steps

The orbit of `g` passes through `X (Fit k - 3) 1` for every `k` before the first power of two (`orbit_Fit`), and
`X b c` has a 1 in cell `b`.  From blank tape a 1 in cell `b` takes at least `b` steps (`time_ge`: in `s` steps the
head writes nothing beyond cell `s`).  So the run is defined for `Fit k - 3` steps once the first `k` terms are not
powers of two (`runs_Fit`), with no hypothesis about halting.

* `no_halt_kernel`: no halt in the first `2^18000` steps (20,000 terms, kernel);
* `no_halt_native`: no halt in the first `2^282000` steps (300,000 terms, `native_decide`), more than 10^84,890.
-/

namespace H101957

open TM

/-- In `s` steps from a configuration blank beyond cell `e`, nothing is written beyond cell `e + s`. -/
theorem cell_lt {c : Config} : ∀ {s : Nat} {c₀ : Config} {e : Nat}, TM.steps trans s c₀ = some c →
    (∀ i, e < i → c₀.l i = false ∧ c₀.r i = false) → ∀ i, e + s < i → c.l i = false ∧ c.r i = false
  | 0, c₀, e, h, hb, i, hi => by cases h; exact hb i hi
  | s + 1, c₀, e, h, hb, i, hi => by
    cases h₁ : TM.step trans c₀ with
    | none => simp [TM.steps, h₁] at h
    | some c₁ =>
      rw [TM.steps_succ_of_step trans s h₁] at h
      refine cell_lt (e := e + 1) h (fun i hi => ?_) i (by omega)
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have a := hb (i + 1) (by omega)
      have b := hb (i + 2 + 1) (by omega)
      simp only [TM.step] at h₁
      split at h₁
      · cases h₁
      · cases h₁; exact ⟨a.1, b.2⟩
      · cases h₁; exact ⟨b.1, a.2⟩

/-- A 1 in cell `i` takes at least `i` steps from blank tape. -/
theorem time_ge {s i : Nat} {c : Config} (h : steps s init = some c) (hi : c.r i = true) : i ≤ s := by
  apply Classical.byContradiction; intro hn
  have := (cell_lt h (e := 0) (fun _ _ => ⟨rfl, rfl⟩) i (by omega)).2
  rw [this] at hi; cases hi

theorem X_one (b c : Nat) : (X (b + 1) c).r (b + 1) = true := by
  show rep (b + 1) T _ b = true
  induction b with
  | zero => rfl
  | succ b ih => exact ih

/-- If none of the first `k` terms is a power of two, the run is defined for `Fit k - 3` steps. -/
theorem runs_Fit (k : Nat) (h : ∀ i < k, odd (Fit i) ≠ 1) : ∀ s, s ≤ Fit k - 3 → ∃ c, steps s init = some c := by
  rcases orbit_Fit k with ⟨k', hk', hp⟩ | ⟨N, -, ho, hb⟩
  · exact absurd hp (h k' hk')
  obtain ⟨m, -, hs, -⟩ := orbit_reach N hb
  rw [ho] at hs
  have hm : Fit k - 3 ≤ m := by
    have := Fit_ge k
    obtain ⟨b, hb'⟩ : ∃ b, Fit k - 3 = b + 1 := ⟨Fit k - 4, by omega⟩
    rw [hb'] at hs ⊢
    exact time_ge hs (X_one b 1)
  intro s hs'
  obtain ⟨d, rfl⟩ : ∃ d, m = s + d := ⟨m - s, by omega⟩
  exact steps_le trans hs

theorem Fit_big_kernel : 2 ^ 18000 + 3 ≤ Fit 20000 := by decide +kernel

/-- **No halt in the first `2^18000` steps**, kernel only. -/
theorem no_halt_kernel : ∀ s, s ≤ 2 ^ 18000 → ∃ c, steps s init = some c := fun s hs =>
  runs_Fit 20000 Fit_kernel s (by have := Fit_big_kernel; omega)

theorem Fit_big_native : 2 ^ 282000 + 3 ≤ Fit 300000 := by native_decide

/-- **No halt in the first `2^282000` steps** (more than 10^84,890), with `native_decide`. -/
theorem no_halt_native : ∀ s, s ≤ 2 ^ 282000 → ∃ c, steps s init = some c := fun s hs =>
  runs_Fit 300000 Fit_native s (by have := Fit_big_native; omega)

end H101957
