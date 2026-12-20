import RandomMachines.Coupling

/-!
# The birthday floor: `P(halt) ≥ ⌊√n⌋ / 4n`

Run a uniformly random halt-free table.  While the states `s₀, s₁, …, s_t` are all
different, every step consults a key that has not been consulted before, so
`|U| ≥ t + 1`.  Lazy revelation makes the chance of that exact: the next state
`s_{t+1}` is read from a fresh entry, so it is uniform and independent of the past,
and

`P(s₀, …, s_t distinct) = (n-1)(n-2)⋯(n-t) / n^t`  (`card_fresh`).

Summing over `t < ⌊√n⌋` gives `E|U| ≥ ⌊√n⌋ / 2` (`expected_used_ge`), and with the
coupling identity, `P(halt) ≥ ⌊√n⌋ / 4n` with one halting transition
(`one_halt_prob_ge`).  This is the `≈ 1/√N` halting floor, with a smaller constant
than the asymptotic `1.25/√N` from the exact birthday integral.
-/

set_option linter.unusedSectionVars false

namespace RandomMachines

open Finset

variable {n : ℕ} [NeZero n]

namespace HTable

/-- The state after `i` steps. -/
def st (H : HTable n) (i : ℕ) : Fin n := (H.run i).state

/-- The states `s₀, …, s_t` are all different. -/
def Fresh (H : HTable n) (t : ℕ) : Prop := ∀ i ≤ t, ∀ j ≤ t, H.st i = H.st j → i = j

/-- The states seen in steps `0, …, t`. -/
def seen (H : HTable n) (t : ℕ) : Finset (Fin n) := (range (t + 1)).image H.st

lemma fresh_zero (H : HTable n) : H.Fresh 0 := by
  intro i hi j hj _; omega

lemma Fresh.mono {H : HTable n} {t t' : ℕ} (h : H.Fresh t) (ht : t' ≤ t) : H.Fresh t' :=
  fun i hi j hj hij => h i (hi.trans ht) j (hj.trans ht) hij

lemma card_seen {H : HTable n} {t : ℕ} (h : H.Fresh t) : (H.seen t).card = t + 1 := by
  rw [seen, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact h i (by omega) j (by omega) hij

lemma fresh_succ_iff {H : HTable n} {t : ℕ} :
    H.Fresh (t + 1) ↔ H.Fresh t ∧ H.st (t + 1) ∉ H.seen t := by
  constructor
  · intro h
    refine ⟨h.mono (Nat.le_succ t), ?_⟩
    simp only [seen, mem_image, mem_range, not_exists, not_and]
    intro i hi hst
    have := h i (by omega) (t + 1) le_rfl hst
    omega
  · rintro ⟨h, hnot⟩ i hi j hj hij
    simp only [seen, mem_image, mem_range, not_exists, not_and] at hnot
    rcases Nat.lt_or_ge i (t + 1) with hi' | hi' <;> rcases Nat.lt_or_ge j (t + 1) with hj' | hj'
    · exact h i (by omega) j (by omega) hij
    · have hj1 : j = t + 1 := by omega
      subst hj1; exact absurd hij (hnot i hi')
    · have hi1 : i = t + 1 := by omega
      subst hi1; exact absurd hij.symm (hnot j hj')
    · omega

/-- A fresh run uses at least `t + 1` distinct keys. -/
lemma card_used_ge {H : HTable n} {t : ℕ} (h : H.Fresh t) : t + 1 ≤ H.used.card := by
  have hsub : (range (t + 1)).image (fun i => (H.run i).key) ⊆ H.used := by
    intro τ hτ
    obtain ⟨i, -, rfl⟩ := mem_image.1 hτ
    exact mem_used.2 ⟨i, rfl⟩
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact h i (by omega) j (by omega) (congrArg Prod.fst hij)

/-! ## Lazy revelation -/

/-- The key consulted at step `t`. -/
def kappa (H : HTable n) (t : ℕ) : Key n := (H.run t).key

/-- Change the next state of the entry consulted at step `t` to `a`. -/
def setNext (H : HTable n) (t : ℕ) (a : Fin n) : HTable n :=
  Function.update H (H.kappa t) ((H (H.kappa t)).1, (H (H.kappa t)).2.1, a)

lemma st_succ (H : HTable n) (t : ℕ) : H.st (t + 1) = (H (H.kappa t)).2.2 := rfl

/-- On a fresh run, changing the entry consulted at step `t` leaves steps `0, …, t`
unchanged, because that entry was never consulted before. -/
lemma run_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a : Fin n) :
    ∀ i ≤ t, (H.setNext t a).run i = H.run i
  | 0, _ => rfl
  | i + 1, hi => by
    have ih := run_setNext h a i (by omega)
    have hne : (H.run i).key ≠ H.kappa t := by
      intro e
      have := h i (by omega) t le_rfl (congrArg Prod.fst e)
      omega
    rw [run_succ, run_succ, ih, setNext, Function.update_of_ne hne]

lemma kappa_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a : Fin n) :
    (H.setNext t a).kappa t = H.kappa t := by
  rw [kappa, run_setNext h a t le_rfl, kappa]

lemma st_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a : Fin n) :
    ∀ i ≤ t, (H.setNext t a).st i = H.st i := fun i hi => by
  rw [st, run_setNext h a i hi, st]

lemma st_succ_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a : Fin n) :
    (H.setNext t a).st (t + 1) = a := by
  rw [st_succ, kappa_setNext h a, setNext, Function.update_self]

lemma fresh_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a : Fin n) :
    (H.setNext t a).Fresh t := fun i hi j hj hij => by
  rw [st_setNext h a i hi, st_setNext h a j hj] at hij
  exact h i hi j hj hij

lemma seen_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a : Fin n) :
    (H.setNext t a).seen t = H.seen t := by
  unfold seen
  refine image_congr fun i hi => ?_
  simp only [coe_range, Set.mem_Iio] at hi
  exact st_setNext h a i (by omega)

lemma setNext_setNext {H : HTable n} {t : ℕ} (h : H.Fresh t) (a b : Fin n) :
    (H.setNext t a).setNext t b = H.setNext t b := by
  have hk := kappa_setNext h a
  have he : (H.setNext t a) (H.kappa t) = ((H (H.kappa t)).1, (H (H.kappa t)).2.1, a) :=
    Function.update_self _ _ _
  rw [setNext, hk, he]
  unfold setNext
  exact Function.update_idem _ _ _

lemma setNext_self (H : HTable n) (t : ℕ) : H.setNext t (H.st (t + 1)) = H := by
  unfold setNext
  rw [st_succ]
  exact Function.update_eq_self _ _

end HTable

open HTable

/-- Fresh tables whose step-`t` entry points to state `0`: one representative of
each class of tables that differ only in that entry's next state. -/
def FreshBase (n : ℕ) [NeZero n] (t : ℕ) : Type :=
  {H : HTable n // H.Fresh t ∧ H.st (t + 1) = 0}

noncomputable instance (t : ℕ) : Fintype (FreshBase n t) := by
  unfold FreshBase; classical infer_instance

/-- Lazy revelation as a bijection: a fresh table is a base table together with the
uniform next state `s_{t+1}`. -/
def freshEquiv (t : ℕ) : {H : HTable n // H.Fresh t} ≃ FreshBase n t × Fin n where
  toFun H := (⟨H.1.setNext t 0, fresh_setNext H.2 0, st_succ_setNext H.2 0⟩, H.1.st (t + 1))
  invFun p := ⟨p.1.1.setNext t p.2, fresh_setNext p.1.2.1 p.2⟩
  left_inv H := by
    apply Subtype.ext
    simp only
    rw [setNext_setNext H.2, setNext_self]
  right_inv p := by
    obtain ⟨⟨H, hF, h0⟩, a⟩ := p
    have e1 : (H.setNext t a).setNext t 0 = H := by rw [setNext_setNext hF, ← h0, setNext_self]
    exact Prod.ext (Subtype.ext e1) (st_succ_setNext hF a)

open Classical in
/-- One more fresh step: `#Fresh(t+1) · n = #Fresh(t) · (n - (t+1))`. -/
theorem card_fresh_succ (t : ℕ) :
    Fintype.card {H : HTable n // H.Fresh (t + 1)} * n =
      Fintype.card {H : HTable n // H.Fresh t} * (n - (t + 1)) := by
  have e1 : {H : HTable n // H.Fresh (t + 1)} ≃
      {p : FreshBase n t × Fin n // p.2 ∉ p.1.1.seen t} :=
    { toFun := fun H =>
        ⟨freshEquiv t ⟨H.1, H.2.mono (Nat.le_succ t)⟩, by
          have := (fresh_succ_iff.1 H.2).2
          simpa [freshEquiv, seen_setNext (H.2.mono (Nat.le_succ t))] using this⟩
      invFun := fun p => ⟨((freshEquiv t).symm p.1).1, by
          rw [fresh_succ_iff]
          refine ⟨((freshEquiv t).symm p.1).2, ?_⟩
          have := p.2
          simpa [freshEquiv, st_succ_setNext p.1.1.2.1, seen_setNext p.1.1.2.1] using this⟩
      left_inv := fun H => by
        apply Subtype.ext
        simp
      right_inv := fun p => by
        apply Subtype.ext
        simp }
  have hB : ∀ b : FreshBase n t, Fintype.card {a : Fin n // a ∉ b.1.seen t} = n - (t + 1) := by
    intro b
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, card_seen b.2.1]
  rw [Fintype.card_congr e1, Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun (b : FreshBase n t) (a : Fin n) => a ∉ b.1.seen t),
    Fintype.card_sigma, Fintype.card_congr (freshEquiv t), Fintype.card_prod, Fintype.card_fin]
  simp_rw [hB]
  rw [sum_const, card_univ, smul_eq_mul]
  ring

open Classical in
/-- **Lazy revelation, closed form:**
`#{H : s₀, …, s_t distinct} · n^t = #HTable · (n-1)(n-2)⋯(n-t)`. -/
theorem card_fresh (t : ℕ) :
    Fintype.card {H : HTable n // H.Fresh t} * n ^ t =
      Fintype.card (HTable n) * (n - 1).descFactorial t := by
  induction t with
  | zero =>
    simp only [pow_zero, mul_one, Nat.descFactorial_zero]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fresh_zero)
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, mul_right_comm, card_fresh_succ, mul_right_comm, ih,
      Nat.descFactorial_succ]
    have : n - 1 - t = n - (t + 1) := by omega
    rw [this]; ring

/-- `n^t (1 - t(t+1)/2n) ≤ (n-1)(n-2)⋯(n-t)`. -/
lemma descFactorial_lower (t : ℕ) :
    (n : ℚ) ^ t * (1 - t * (t + 1) / (2 * n)) ≤ (n - 1).descFactorial t := by
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases Nat.lt_or_ge (n - 1) t with ht | ht
  · -- too many steps: the left side is ≤ 0
    have hn1 : (n : ℚ) ≤ t := by
      have : n ≤ t := by omega
      exact_mod_cast this
    have : 1 - t * (t + 1) / (2 * n) ≤ (0 : ℚ) := by
      have h1 : (1 : ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hn1 (by positivity : (0 : ℚ) ≤ t + 1)]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) this) (Nat.cast_nonneg _)
  · induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      have hD : (0 : ℚ) ≤ (n - 1 - t : ℚ) := by
        have : (t : ℚ) + 1 ≤ n := by exact_mod_cast (show t + 1 ≤ n by omega)
        linarith
      calc (n : ℚ) ^ (t + 1) * (1 - (t + 1) * (t + 1 + 1) / (2 * n))
          ≤ (n - 1 - t) * ((n : ℚ) ^ t * (1 - t * (t + 1) / (2 * n))) := by
            rw [pow_succ]
            have key : (n : ℚ) * (1 - (t + 1) * (t + 1 + 1) / (2 * n)) ≤
                (n - 1 - t) * (1 - t * (t + 1) / (2 * n)) := by
              field_simp
              nlinarith [sq_nonneg (t : ℚ), (Nat.cast_nonneg t : (0 : ℚ) ≤ t)]
            nlinarith [pow_pos hn t]
        _ ≤ (n - 1 - t) * ((n - 1).descFactorial t : ℚ) := by
            exact mul_le_mul_of_nonneg_left ih hD

open Classical in
/-- **Birthday floor on table use:** `E|U| ≥ ⌊√n⌋ / 2`. -/
theorem expected_used_ge :
    (Nat.sqrt n : ℚ) / 2 ≤ (∑ H : HTable n, (H.used.card : ℚ)) / Fintype.card (HTable n) := by
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hH : (0 : ℚ) < Fintype.card (HTable n) := by exact_mod_cast Fintype.card_pos
  set T := Nat.sqrt n
  -- each run uses at least as many keys as it has fresh prefixes below `T`
  have hrun : ∀ H : HTable n,
      (∑ t ∈ range T, if H.Fresh t then (1 : ℚ) else 0) ≤ H.used.card := by
    intro H
    rw [sum_boole]
    set s := (range T).filter fun t => H.Fresh t
    by_cases hs : s.Nonempty
    · have hmax := mem_filter.1 (s.max'_mem hs)
      have hsub : s ⊆ range (s.max' hs + 1) := fun t ht =>
        mem_range.2 (Nat.lt_succ_of_le (s.le_max' t ht))
      have := card_le_card hsub
      rw [card_range] at this
      exact_mod_cast this.trans (card_used_ge hmax.2)
    · rw [not_nonempty_iff_eq_empty.1 hs]; simp
  -- each fresh probability below `T` is at least `1/2`
  have hprob : ∀ t ∈ range T,
      Fintype.card (HTable n) / 2 ≤ (∑ H : HTable n, if H.Fresh t then (1 : ℚ) else 0) := by
    intro t ht
    have htT : t + 1 ≤ T := mem_range.1 ht
    have htt : (t : ℚ) * (t + 1) ≤ n := by
      have h1 : t * (t + 1) ≤ T * T := Nat.mul_le_mul (by omega) htT
      have h2 : T * T ≤ n := Nat.sqrt_le n
      exact_mod_cast h1.trans h2
    rw [sum_boole, ← Fintype.card_subtype]
    have hc := card_fresh (n := n) t
    have hc' : (Fintype.card {H : HTable n // H.Fresh t} : ℚ) * n ^ t =
        Fintype.card (HTable n) * (n - 1).descFactorial t := by exact_mod_cast hc
    have hd := descFactorial_lower (n := n) t
    have hhalf : (1 : ℚ) / 2 ≤ 1 - t * (t + 1) / (2 * n) := by
      have : (t : ℚ) * (t + 1) / (2 * n) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hnt : (0 : ℚ) < n ^ t := pow_pos hn t
    have : (Fintype.card (HTable n) : ℚ) / 2 * n ^ t ≤
        Fintype.card {H : HTable n // H.Fresh t} * n ^ t := by
      rw [hc']
      calc (Fintype.card (HTable n) : ℚ) / 2 * n ^ t
          = Fintype.card (HTable n) * (n ^ t * (1 / 2)) := by ring
        _ ≤ Fintype.card (HTable n) * (n ^ t * (1 - t * (t + 1) / (2 * n))) := by gcongr
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right this hnt
  rw [le_div_iff₀ hH]
  calc (T : ℚ) / 2 * Fintype.card (HTable n)
      = ∑ _t ∈ range T, (Fintype.card (HTable n) : ℚ) / 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ range T, ∑ H : HTable n, if H.Fresh t then (1 : ℚ) else 0 := sum_le_sum hprob
    _ = ∑ H : HTable n, ∑ t ∈ range T, if H.Fresh t then (1 : ℚ) else 0 := sum_comm
    _ ≤ ∑ H : HTable n, (H.used.card : ℚ) := sum_le_sum fun H _ => hrun H

open Classical in
/-- **The `1/√n` halting floor**, one halting transition:
`P(halt) ≥ ⌊√n⌋ / 4n`. -/
theorem one_halt_prob_ge :
    (Nat.sqrt n : ℚ) / (4 * n) ≤
      (Fintype.card {x : OneHalt n // x.toTable.Halts} : ℚ) / Fintype.card (OneHalt n) := by
  rw [one_halt_prob]
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hH : (0 : ℚ) < Fintype.card (HTable n) := by exact_mod_cast Fintype.card_pos
  have h := expected_used_ge (n := n)
  rw [le_div_iff₀ hH] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ 4 * n)]

end RandomMachines
