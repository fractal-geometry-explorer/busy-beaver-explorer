import Late

/-!
# 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE: few of the tapes `P n` halt

The macro map never sends two numbers to the same number (`TM.PowSieve.Stp.inj`).  So for every `d` and every threshold `h t` at most
one `n` lands on `h t` after exactly `d` rounds, and from level `k` only `2d` thresholds can be met after `d` rounds.

* `few_halt`: of the `5·2^k - 2` tapes `P n` with `h k < n < h (k + 1)`, all but at most `D (D + 1)` run on for more than `D` rounds;
* `orb_run`: the run from blank tape is the path of the map from 4.  With `TM.PowSieve.runs_apart` it never shares a number with the
  runs of the two sister machines, which start from 10 and 1.
-/

namespace H50372

open TM TM.PowSieve

/-- Without a threshold in the first `D` numbers the orbit follows the map for `D + 1` rounds. -/
theorem orbit_run {k n D : Nat} (hn : 0 < n) (ha : At k n) (h : ∀ d x t, d ≤ D → Run n d x → ¬ Hit t x) :
    ∀ i, i ≤ D + 1 → ∃ x t, orbit i n = some (x, t) ∧ Run n i x
  | 0, _ => ⟨n, 0, rfl, .zero⟩
  | i + 1, hi => by
    obtain ⟨x, t, e, r⟩ := orbit_run hn ha h i (by omega)
    have := r.le
    obtain ⟨k', h₁, h₂⟩ := r.at ha fun t => h i x t (by omega) r
    obtain ⟨t', ht⟩ := pstep_closed k' x (by unfold H50372.h; omega) (by unfold H50372.h; rw [(pow_facts k').2]; omega)
    exact ⟨_, _, orbit_snoc i n x t _ t' e ht, r.succ ⟨h₁, h₂, by omega⟩⟩

/-- **Few starts halt.**  Of the `5·2^k - 2` tapes `P n` at level `k`, all but at most `D (D + 1)` run on for more than `D` macro
steps, and so for more than `D` machine steps. -/
theorem few_halt (k D : Nat) : ∃ L : List Nat, L.length = D * (D + 1) ∧ ∀ n, 0 < n → h k < n → n < h (k + 1) → n ∉ L →
    ∃ x t, orbit (D + 1) n = some (x, t) ∧ D < t ∧ steps t (P n) = some (P x) := by
  obtain ⟨L, hl, hL⟩ := few k D
  refine ⟨L, hl, fun n hn h₁ h₂ hm => ?_⟩
  have ha : At k n := by
    have := pow_facts k
    unfold h at h₁ h₂; unfold At
    constructor <;> omega
  obtain ⟨x, t, e, -⟩ := orbit_run (D := D) hn ha (fun d x t hd r ht => hm (hL n d x t ha hd r ht)) (D + 1) (Nat.le_refl _)
  exact ⟨x, t, e, orbit_steps_ge _ _ _ _ e, orbit_sound _ _ _ _ e⟩

/-- There are `5·2^k - 2` numbers at level `k`. -/
theorem level_size (k : Nat) (hk : 1 ≤ k) : h (k + 1) - h k - 1 = 5 * 2 ^ k - 2 := by
  have := pow_facts k
  unfold h; omega

theorem orbit_none : ∀ i a, orbit i a = none → orbit (i + 1) a = none
  | 0, a, e => by cases e
  | i + 1, a, e => by
    unfold orbit at e ⊢
    cases e₁ : pstep a with
    | halt _ => rfl
    | unknown => rfl
    | go m t₁ =>
      rw [e₁] at e
      simp only [Option.map_eq_none_iff] at e ⊢
      exact orbit_none i m e

theorem orbit_halt : ∀ i a x t u, orbit i a = some (x, t) → pstep x = .halt u → orbit (i + 1) a = none
  | 0, a, x, t, u, e, h => by cases e; unfold orbit; rw [h]
  | i + 1, a, x, t, u, e, h => by
    unfold orbit at e ⊢
    cases e₁ : pstep a with
    | halt _ => rfl
    | unknown => rfl
    | go m t₁ =>
      rw [e₁] at e
      simp only [Option.map_eq_some_iff, Option.map_eq_none_iff] at e ⊢
      obtain ⟨⟨q, v⟩, e, e'⟩ := e
      cases e'
      exact orbit_halt i m _ _ u e h

/-- **The run from blank tape is the path of the map from 4.** -/
theorem orb_run : ∀ i x, orb i = some x → Run 4 i x := by
  refine run_of_orb (k := 1) rfl (by decide) (by unfold At; decide) orb_step (fun i e => ?_) (fun i x t e ht h => ?_)
  · unfold orb at *
    rw [Option.map_eq_none_iff] at *; exact orbit_none i 4 e
  · unfold orb at *
    rw [Option.map_eq_some_iff] at e
    obtain ⟨⟨q, v⟩, e, rfl⟩ := e
    obtain ⟨u, hu⟩ := pstep_halt t ht
    have : q = H50372.h t := by unfold Hit at h; unfold H50372.h; simp only at h; omega
    rw [Option.map_eq_none_iff]
    exact orbit_halt i 4 q v u e (by rw [this]; exact hu)

#print axioms few_halt
#print axioms orb_run
#print axioms TM.PowSieve.runs_apart

end H50372
