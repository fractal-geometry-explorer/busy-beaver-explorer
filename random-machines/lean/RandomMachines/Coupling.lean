import RandomMachines.Machine

/-!
# The coupling identity

Take a halt-free table `H` and turn the keys in a set `S` into halting transitions.
The new machine runs exactly like `H` until it first consults a key in `S`, so it
halts iff `S` meets the set `U = H.used` of keys the infinite run of `H` consults.

Consequences:

* **One halting transition.**  If the halting key is uniform among the `2n` keys and
  the other entries are uniform actions, then `P(halt) = E|U| / 2n`
  (`one_halt_prob`).
* **Independent halts.**  If each key is halting independently with probability
  `p`, then `P(no halt) = E[(1-p)^|U|]` (`bernoulli_no_halt`).
-/

set_option linter.unusedSectionVars false

namespace RandomMachines

open Finset

variable {n : ℕ} [NeZero n]

namespace HTable

/-- Before any key of `S` is consulted, the modified machine follows `H`. -/
lemma run_withHalts (H : HTable n) (S : Finset (Key n)) :
    ∀ k, (∀ j < k, (H.run j).key ∉ S) → (H.withHalts S).run k = some (H.run k)
  | 0, _ => rfl
  | k + 1, h => by
    have ih := run_withHalts H S k (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk : (H.run k).key ∉ S := h k (Nat.lt_succ_self k)
    simp [ih, Table.step, withHalts, hk]

/-- **Coupling lemma.**  The modified machine halts iff `S` meets `U`. -/
theorem halts_withHalts_iff (H : HTable n) (S : Finset (Key n)) :
    (H.withHalts S).Halts ↔ ∃ τ ∈ S, τ ∈ H.used := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hne
    push Not at hne
    have := run_withHalts H S k fun j _ hj => hne _ hj (mem_used.2 ⟨j, rfl⟩)
    rw [this] at hk
    exact Option.some_ne_none _ hk
  · rintro ⟨τ, hτS, hτU⟩
    classical
    have hex : ∃ k, (H.run k).key ∈ S := by
      obtain ⟨k, hk⟩ := mem_used.1 hτU
      exact ⟨k, hk ▸ hτS⟩
    refine ⟨Nat.find hex + 1, ?_⟩
    have hrun := run_withHalts H S (Nat.find hex) fun j hj => Nat.find_min hex hj
    simp [hrun, Table.step, withHalts, Nat.find_spec hex]

/-- Equivalently: the modified machine never halts iff `S` avoids `U`. -/
theorem not_halts_withHalts_iff (H : HTable n) (S : Finset (Key n)) :
    ¬ (H.withHalts S).Halts ↔ Disjoint S H.used := by
  rw [halts_withHalts_iff, Finset.disjoint_left]
  push Not
  rfl

/-- With a single halting key `τ`: halts iff `τ ∈ U`. -/
theorem halts_withHalts_singleton (H : HTable n) (τ : Key n) :
    (H.withHalts {τ}).Halts ↔ τ ∈ H.used := by
  simp [halts_withHalts_iff]

end HTable

/-! ## The one-halting-transition model -/

/-- A table with exactly one halting transition: the halting key `τ` and an action
for every other key.  `OneHalt.toTable` is injective and its image is exactly the
set of tables with exactly one `none` entry (`OneHalt.range_toTable`), so the
uniform distribution on `OneHalt n` is the one-halting-transition model. -/
abbrev OneHalt (n : ℕ) := Σ τ : Key n, ({σ : Key n // σ ≠ τ} → Act n)

namespace OneHalt

instance : Nonempty (OneHalt n) := ⟨⟨(0, false), fun _ => (false, Dir.L, 0)⟩⟩

/-- The transition table of a one-halt machine. -/
def toTable (x : OneHalt n) : Table n :=
  fun σ => if h : σ = x.1 then none else some (x.2 ⟨σ, h⟩)

lemma toTable_injective : Function.Injective (toTable (n := n)) := by
  rintro ⟨τ, f⟩ ⟨τ', f'⟩ h
  have hτ : τ = τ' := by
    have := congrFun h τ
    by_contra hne
    simp [toTable, hne] at this
  subst hτ
  congr 1
  funext ⟨σ, hσ⟩
  have := congrFun h σ
  simpa [toTable, hσ] using this

lemma range_toTable :
    Set.range (toTable (n := n)) = {T : Table n | ∃! τ, T τ = none} := by
  ext T
  constructor
  · rintro ⟨⟨τ, f⟩, rfl⟩
    refine ⟨τ, by simp [toTable], fun σ hσ => ?_⟩
    by_contra hne
    simp [toTable, hne] at hσ
  · rintro ⟨τ, hτ, huniq⟩
    have hsome : ∀ σ : {σ : Key n // σ ≠ τ}, (T σ).isSome := fun σ => by
      cases hT : T σ with
      | none => exact absurd (huniq _ hT) σ.2
      | some _ => rfl
    refine ⟨⟨τ, fun σ => (T σ).get (hsome σ)⟩, funext fun σ => ?_⟩
    by_cases h : σ = τ
    · subst h; simp [toTable, hτ]
    · simp [toTable, h]

end OneHalt

lemma halts_toTable_split (τ : Key n) (H : HTable n) :
    (H.withHalts {τ}).Halts ↔
      (OneHalt.toTable ⟨τ, (Equiv.funSplitAt τ (Act n) H).2⟩).Halts := by
  have : H.withHalts {τ} = OneHalt.toTable ⟨τ, (Equiv.funSplitAt τ (Act n) H).2⟩ := by
    funext σ
    by_cases h : σ = τ <;> simp [HTable.withHalts, OneHalt.toTable, h, Equiv.funSplitAt,
      Equiv.piSplitAt]
  rw [this]

open Classical in
/-- Summing a function of `withHalts H {τ}` over all `(H, τ)` counts each one-halt
machine `4n` times, once for each value of the entry that the halt replaces. -/
lemma sum_withHalts_singleton (g : Table n → ℕ) :
    ∑ H : HTable n, ∑ τ : Key n, g (H.withHalts {τ}) =
      4 * n * ∑ x : OneHalt n, g x.toTable := by
  rw [Finset.sum_comm, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hH : ∀ H : HTable n, H.withHalts {τ} =
      OneHalt.toTable ⟨τ, (Equiv.funSplitAt τ (Act n) H).2⟩ := fun H => by
    funext σ
    by_cases h : σ = τ <;> simp [HTable.withHalts, OneHalt.toTable, h, Equiv.funSplitAt,
      Equiv.piSplitAt]
  simp_rw [hH]
  rw [← (Equiv.funSplitAt τ (Act n)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp
  left; ring

open Classical in
/-- **Counting form of `P(halt) = E|U| / 2n`.** -/
theorem card_one_halt_halts :
    4 * n * Fintype.card {x : OneHalt n // x.toTable.Halts} =
      ∑ H : HTable n, H.used.card := by
  have h := sum_withHalts_singleton (n := n) fun T => if T.Halts then 1 else 0
  have hl : Fintype.card {x : OneHalt n // x.toTable.Halts} =
      ∑ x : OneHalt n, if x.toTable.Halts then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter]
  rw [hl, ← h]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp_rw [HTable.halts_withHalts_singleton]
  rw [← Finset.card_filter]
  congr 1
  ext
  simp

/-- The number of one-halt machines: `4n · #OneHalt = 2n · #HTable`. -/
theorem card_one_halt :
    4 * n * Fintype.card (OneHalt n) = 2 * n * Fintype.card (HTable n) := by
  have h := sum_withHalts_singleton (n := n) fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [← h, card_key]; ring

open Classical in
/-- **Exact halting probability with one halting transition:**
`P(halt) = E|U| / 2n`, where the halting key is uniform, the other entries are
uniform actions, and `U` is the set of keys used by a uniform halt-free table. -/
theorem one_halt_prob :
    (Fintype.card {x : OneHalt n // x.toTable.Halts} : ℚ) / Fintype.card (OneHalt n) =
      (∑ H : HTable n, (H.used.card : ℚ)) / (2 * n * Fintype.card (HTable n)) := by
  have h1 := card_one_halt_halts (n := n)
  have h2 := card_one_halt (n := n)
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hO : (Fintype.card (OneHalt n) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1' : (4 * n : ℚ) * Fintype.card {x : OneHalt n // x.toTable.Halts} =
      ∑ H : HTable n, (H.used.card : ℚ) := by exact_mod_cast h1
  have h2' : (4 * n : ℚ) * Fintype.card (OneHalt n) = 2 * n * Fintype.card (HTable n) := by
    exact_mod_cast h2
  rw [← h1', ← h2']
  field_simp

/-! ## The independent-halts model -/

/-- The weight of a halting set `S` when each key halts independently with
probability `p`. -/
def bernoulliWeight (p : ℝ) (S : Finset (Key n)) : ℝ :=
  p ^ S.card * (1 - p) ^ (2 * n - S.card)

lemma sum_bernoulliWeight (p : ℝ) : ∑ S : Finset (Key n), bernoulliWeight p S = 1 := by
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset (Key n))
  simp only [add_sub_cancel, one_pow, Finset.card_univ, card_key] at this
  rw [← this, ← Finset.powerset_univ]
  rfl

open Classical in
/-- For a fixed halt-free table, the probability that independent halts with
probability `p` are all missed is `(1-p)^|U|`. -/
theorem bernoulli_no_halt_fixed (p : ℝ) (H : HTable n) :
    ∑ S : Finset (Key n), (if (H.withHalts S).Halts then 0 else bernoulliWeight p S) =
      (1 - p) ^ H.used.card := by
  have hC : H.usedᶜ.card + H.used.card = 2 * n := by
    rw [Finset.card_compl, card_key]
    have : H.used.card ≤ 2 * n := by
      have := H.used.card_le_univ
      rwa [card_key] at this
    omega
  have key : ∀ S : Finset (Key n),
      (if (H.withHalts S).Halts then 0 else bernoulliWeight p S) =
        if S ∈ H.usedᶜ.powerset then p ^ S.card * (1 - p) ^ (H.usedᶜ.card - S.card) * (1 - p) ^ H.used.card
        else 0 := by
    intro S
    have hiff : ¬ (H.withHalts S).Halts ↔ S ∈ H.usedᶜ.powerset := by
      rw [HTable.not_halts_withHalts_iff, Finset.mem_powerset,
        Finset.subset_compl_iff_disjoint_right]
    by_cases hS : S ∈ H.usedᶜ.powerset
    · have hle : S.card ≤ H.usedᶜ.card := Finset.card_le_card (Finset.mem_powerset.1 hS)
      simp only [hiff.2 hS, hS, ↓reduceIte, bernoulliWeight]
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    · have hh : (H.withHalts S).Halts := by simpa using mt hiff.1 hS
      simp only [hh, hS, ↓reduceIte]
  simp_rw [key]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul,
    Finset.sum_pow_mul_eq_add_pow]
  simp

open Classical in
/-- **Independent halts:** if the halt-free part `H` is uniform and each key halts
independently with probability `p`, then `P(no halt) = E[(1-p)^|U|]`, so
`P(halt) = 1 - E[(1-p)^|U|]`. -/
theorem bernoulli_no_halt (p : ℝ) :
    (∑ H : HTable n, ∑ S : Finset (Key n),
        (if (H.withHalts S).Halts then 0 else bernoulliWeight p S)) / Fintype.card (HTable n) =
      (∑ H : HTable n, (1 - p) ^ H.used.card) / Fintype.card (HTable n) := by
  simp_rw [bernoulli_no_halt_fixed]

end RandomMachines
