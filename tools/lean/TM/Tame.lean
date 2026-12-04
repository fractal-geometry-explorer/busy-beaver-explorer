/-!
# Tame invariants: why congruences plus polynomial conditions cannot trap some Collatz-like orbits

Shared by the `NoTame.lean` files of machine folders.  A property of natural numbers is eventually decided (`EvDec`)
if from some point on it always holds or never holds.  Boolean combinations of eventually decided properties are
eventually decided (`EvDec.not/and/or`), so are integer polynomial sign conditions (`peval_evdec`), and so are their
restrictions to an arithmetic progression (`EvDec.affine`).  A set of numbers is tame mod M (`TameOn S M`) if on
every residue class mod M it is eventually decided.

`bounded_of_tame`: if S misses every value `c·2^(k+e) - k - d` and these values meet every residue class mod M at
arbitrarily large values (`Hits c e d M`), then a set S tame mod M is bounded.  `hits_le64` turns a list of checked
witnesses (`okW`; printed by `tools/py/tame_witnesses.py`) into `Hits` for every M ≤ 64.  `TameOn.comp_affine`:
tameness survives n ↦ a n + b.  Written by hand.
-/

namespace Tame

/-! ## Eventually decided properties -/

/-- From some point on `f` always holds, or from some point on it never holds. -/
def EvDec (f : Nat → Prop) : Prop := (∃ N, ∀ x, N ≤ x → f x) ∨ (∃ N, ∀ x, N ≤ x → ¬ f x)

theorem EvDec.not {f : Nat → Prop} (h : EvDec f) : EvDec (fun x => ¬ f x) := by
  rcases h with ⟨N, hN⟩ | ⟨N, hN⟩
  · exact Or.inr ⟨N, fun x hx h' => h' (hN x hx)⟩
  · exact Or.inl ⟨N, hN⟩

theorem EvDec.and {f g : Nat → Prop} (hf : EvDec f) (hg : EvDec g) : EvDec (fun x => f x ∧ g x) := by
  rcases hf with ⟨N, hN⟩ | ⟨N, hN⟩
  · rcases hg with ⟨N', hN'⟩ | ⟨N', hN'⟩
    · exact Or.inl ⟨N + N', fun x hx => ⟨hN x (by omega), hN' x (by omega)⟩⟩
    · exact Or.inr ⟨N + N', fun x hx h => hN' x (by omega) h.2⟩
  · exact Or.inr ⟨N, fun x hx h => hN x hx h.1⟩

theorem EvDec.or {f g : Nat → Prop} (hf : EvDec f) (hg : EvDec g) : EvDec (fun x => f x ∨ g x) := by
  rcases hf with ⟨N, hN⟩ | ⟨N, hN⟩
  · exact Or.inl ⟨N, fun x hx => Or.inl (hN x hx)⟩
  · rcases hg with ⟨N', hN'⟩ | ⟨N', hN'⟩
    · exact Or.inl ⟨N', fun x hx => Or.inr (hN' x hx)⟩
    · exact Or.inr ⟨N + N', fun x hx h => h.elim (hN x (by omega)) (hN' x (by omega))⟩

theorem le_mul_self_of_pos {M j : Nat} (hM : 0 < M) : j ≤ M * j := by
  have := Nat.mul_le_mul_right j (show 1 ≤ M from hM)
  rwa [Nat.one_mul] at this

theorem EvDec.affine {f : Nat → Prop} (h : EvDec f) (M r : Nat) (hM : 0 < M) :
    EvDec (fun j => f (M * j + r)) := by
  rcases h with ⟨N, hN⟩ | ⟨N, hN⟩
  · exact Or.inl ⟨N, fun j hj => hN _ (by have := le_mul_self_of_pos (j := j) hM; omega)⟩
  · exact Or.inr ⟨N, fun j hj => hN _ (by have := le_mul_self_of_pos (j := j) hM; omega)⟩

/-- An integer polynomial, coefficients from the constant term up. -/
def peval : List Int → Int → Int
  | [], _ => 0
  | a :: q, x => a + x * peval q x

theorem peval_trich (c : List Int) :
    (∃ N : Nat, ∀ x : Nat, N ≤ x → 0 < peval c x) ∨ (∃ N : Nat, ∀ x : Nat, N ≤ x → peval c x < 0) ∨
      (∃ N : Nat, ∀ x : Nat, N ≤ x → peval c x = 0) := by
  induction c with
  | nil => exact Or.inr (Or.inr ⟨0, fun x _ => rfl⟩)
  | cons a q ih =>
    rcases ih with ⟨N, hN⟩ | ⟨N, hN⟩ | ⟨N, hN⟩
    · refine Or.inl ⟨N + a.natAbs + 1, fun x hx => ?_⟩
      have hq := hN x (by omega)
      have h1 : 0 ≤ (x : Int) * (peval q x - 1) := Int.mul_nonneg (Int.natCast_nonneg x) (by omega)
      rw [Int.mul_sub, Int.mul_one] at h1
      simp only [peval]
      omega
    · refine Or.inr (Or.inl ⟨N + a.natAbs + 1, fun x hx => ?_⟩)
      have hq := hN x (by omega)
      have h1 : 0 ≤ (x : Int) * (-1 - peval q x) := Int.mul_nonneg (Int.natCast_nonneg x) (by omega)
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one] at h1
      simp only [peval]
      omega
    · have e : ∀ x : Nat, N ≤ x → peval (a :: q) x = a := fun x hx => by
        simp only [peval, hN x hx, Int.mul_zero, Int.add_zero]
      rcases Int.lt_trichotomy 0 a with h | h | h
      · exact Or.inl ⟨N, fun x hx => by rw [e x hx]; exact h⟩
      · exact Or.inr (Or.inr ⟨N, fun x hx => by rw [e x hx]; exact h.symm⟩)
      · exact Or.inr (Or.inl ⟨N, fun x hx => by rw [e x hx]; exact h⟩)

theorem peval_evdec (c : List Int) : EvDec (fun x : Nat => 0 ≤ peval c x) := by
  rcases peval_trich c with ⟨N, hN⟩ | ⟨N, hN⟩ | ⟨N, hN⟩
  · exact Or.inl ⟨N, fun x hx => by have := hN x hx; omega⟩
  · exact Or.inr ⟨N, fun x hx => by have := hN x hx; omega⟩
  · exact Or.inl ⟨N, fun x hx => by have := hN x hx; omega⟩

/-! ## Tame sets that miss a family of values -/

/-- On every residue class mod M, membership in S is eventually decided. -/
def TameOn (S : Nat → Prop) (M : Nat) : Prop := ∀ r, r < M → EvDec (fun j => S (M * j + r))

/-- The values `c 2^(k+e) - k - d` meet every residue class mod M at arbitrarily large values. -/
def Hits (c e d M : Nat) : Prop :=
  ∀ r, r < M → ∀ N, ∃ j, N ≤ j ∧ ∃ k, M * j + r = c * 2 ^ (k + e) - k - d

theorem fin_bound (P : Nat → Nat → Prop) (hmono : ∀ r N N', N ≤ N' → P r N → P r N') :
    ∀ M, (∀ r, r < M → ∃ N, P r N) → ∃ B, ∀ r, r < M → P r B := by
  intro M
  induction M with
  | zero => intro _; exact ⟨0, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ M ih =>
    intro h
    obtain ⟨B, hB⟩ := ih (fun r hr => h r (by omega))
    obtain ⟨N, hN⟩ := h M (by omega)
    refine ⟨B + N, fun r hr => ?_⟩
    rcases Nat.lt_or_ge r M with h' | h'
    · exact hmono r B _ (by omega) (hB r h')
    · rw [show r = M by omega]; exact hmono M N _ (by omega) hN

/-- A set that is tame mod M and misses a family that meets every residue class mod M at arbitrarily large values
is bounded. -/
theorem bounded_of_tame {S : Nat → Prop} {M c e d : Nat} (hM : 0 < M)
    (hbasin : ∀ k, ¬ S (c * 2 ^ (k + e) - k - d)) (hT : TameOn S M) (hH : Hits c e d M) :
    ∃ B, ∀ x, S x → x < B := by
  have h1 : ∀ r, r < M → ∃ N, ∀ j, N ≤ j → ¬ S (M * j + r) := by
    intro r hr
    rcases hT r hr with ⟨N, hN⟩ | h
    · obtain ⟨j, hj, k, hk⟩ := hH r hr N
      have h2 : S (M * j + r) := hN j hj
      rw [hk] at h2
      exact absurd h2 (hbasin k)
    · exact h
  obtain ⟨B, hB⟩ := fin_bound (fun r N => ∀ j, N ≤ j → ¬ S (M * j + r))
    (fun r N N' hle h j hj => h j (by omega)) M h1
  refine ⟨M * B, fun x hx => ?_⟩
  apply Classical.byContradiction
  intro hlt
  have hdiv : B ≤ x / M := (Nat.le_div_iff_mul_le hM).2 (by rw [Nat.mul_comm]; omega)
  have := hB (x % M) (Nat.mod_lt x hM) (x / M) hdiv
  rw [Nat.div_add_mod] at this
  exact this hx

/-- Tameness survives an affine change of variable `n ↦ a n + b` with `a > 0`. -/
theorem TameOn.comp_affine {S : Nat → Prop} {M a b : Nat} (hM : 0 < M) (ha : 0 < a) (hT : TameOn S M) :
    TameOn (fun n => S (a * n + b)) M := by
  intro r _
  have h := (hT _ (Nat.mod_lt (a * r + b) hM)).affine a ((a * r + b) / M) ha
  have e : ∀ j, M * (a * j + (a * r + b) / M) + (a * r + b) % M = a * (M * j + r) + b := by
    intro j
    have := Nat.div_add_mod (a * r + b) M
    rw [Nat.mul_add, Nat.add_assoc, this, Nat.mul_add, Nat.mul_left_comm]
    omega
  rcases h with ⟨N, hN⟩ | ⟨N, hN⟩
  · exact Or.inl ⟨N, fun j hj => by have := hN j hj; simp only at this; rwa [e] at this⟩
  · exact Or.inr ⟨N, fun j hj => by have := hN j hj; simp only at this; rwa [e] at this⟩

/-- A set given by one integer polynomial sign condition per residue class mod M is tame mod M. -/
theorem tame_of_poly {S : Nat → Prop} {M : Nat} (hM : 0 < M) (cs : Nat → List Int)
    (hS : ∀ x, S x ↔ 0 ≤ peval (cs (x % M)) x) : TameOn S M := by
  intro r hr
  have hmod : ∀ j, (M * j + r) % M = r := fun j => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rcases (peval_evdec (cs r)).affine M r hM with ⟨N, hN⟩ | ⟨N, hN⟩
  · exact Or.inl ⟨N, fun j hj => (hS _).2 (by rw [hmod]; exact hN j hj)⟩
  · exact Or.inr ⟨N, fun j hj h => hN j hj (by have := (hS _).1 h; rwa [hmod] at this)⟩

/-! ## Witnesses: every residue class mod M ≤ 64 is met -/

/-- For `(M, P, is)`: `2^(6+P) ≡ 2^6 (mod M)`, and for each r < M the value at k = 6 + is[r] is r mod M. -/
def okW (c e d : Nat) : Nat × Nat × List Nat → Bool
  | (M, P, is) => 0 < M && 0 < P && 2 ^ (6 + P) % M == 2 ^ 6 % M &&
      (List.range M).all (fun r => (c * 2 ^ (6 + is.getD r 0 + e) - (6 + is.getD r 0) - d) % M == r)

theorem pow_period {M P : Nat} (h : 2 ^ (6 + P) % M = 2 ^ 6 % M) :
    ∀ t a, 2 ^ (6 + a + P * t) % M = 2 ^ (6 + a) % M := by
  intro t
  induction t with
  | zero => intro a; rfl
  | succ t ih =>
    intro a
    have e1 : 2 ^ (6 + a + P * (t + 1)) = 2 ^ (6 + P) * 2 ^ (a + P * t) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ]; omega
    have e2 : 2 ^ (6 + a + P * t) = 2 ^ 6 * 2 ^ (a + P * t) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e1, Nat.mul_mod, h, ← Nat.mul_mod, ← e2, ih]

theorem mod_cancel {a b c a' b' c' M : Nat} (hM : 0 < M) (h1 : a + b = c) (h2 : a' + b' = c')
    (hb : b % M = b' % M) (hc : c % M = c' % M) : a % M = a' % M := by
  have ha := Nat.mod_lt a hM; have ha' := Nat.mod_lt a' hM; have hbb := Nat.mod_lt b hM
  have k1 : c % M = (a % M + b % M) % M := by rw [← h1, Nat.add_mod]
  have k2 : c' % M = (a' % M + b' % M) % M := by rw [← h2, Nat.add_mod]
  rw [hc, k2, ← hb] at k1
  -- k1 : (a' % M + b % M) % M = (a % M + b % M) % M
  have red : ∀ u, u < M → (u + b % M) % M = if u + b % M < M then u + b % M else u + b % M - M := by
    intro u hu
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [red _ ha, red _ ha'] at k1
  split at k1 <;> split at k1 <;> omega

theorem hits_of_okW (c e d : Nat) (hbig : ∀ k, 2 * k + d ≤ c * 2 ^ (k + e)) (M P : Nat) (is : List Nat)
    (h : okW c e d (M, P, is) = true) : Hits c e d M := by
  simp only [okW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hM, hP⟩, hper⟩, hall⟩ := h
  intro r hr N
  have hr0 := hall r hr
  generalize is.getD r 0 = i at hr0
  obtain ⟨k, hk⟩ : ∃ k, k = 6 + i + P * (M * N) := ⟨_, rfl⟩
  have hpow : 2 ^ (k + e) % M = 2 ^ (6 + i + e) % M := by
    have := pow_period hper (M * N) (i + e)
    rw [show 6 + (i + e) + P * (M * N) = k + e by omega, show 6 + (i + e) = 6 + i + e by omega] at this
    exact this
  have hcp : c * 2 ^ (k + e) % M = c * 2 ^ (6 + i + e) % M := by
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
  have hkd : (k + d) % M = (6 + i + d) % M := by
    rw [show k + d = 6 + i + d + M * (P * N) by
      rw [hk, Nat.mul_left_comm]; omega, Nat.add_mul_mod_self_left]
  have b1 := hbig k
  have b0 := hbig (6 + i)
  have hv : (c * 2 ^ (k + e) - k - d) % M = r := by
    rw [← hr0]
    exact mod_cancel hM (b := k + d) (b' := 6 + i + d) (by omega) (by omega) hkd hcp
  have hMN : M * N ≤ P * (M * N) := by
    have := Nat.mul_le_mul_right (M * N) (show 1 ≤ P from hP); rwa [Nat.one_mul] at this
  refine ⟨(c * 2 ^ (k + e) - k - d) / M, ?_, k, ?_⟩
  · apply (Nat.le_div_iff_mul_le hM).2
    rw [Nat.mul_comm]; omega
  · rw [← hv]; exact Nat.div_add_mod _ M

theorem pow_ge (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem hits_from (c e d : Nat) (hbig : ∀ k, 2 * k + d ≤ c * 2 ^ (k + e)) (W : List (Nat × Nat × List Nat))
    (hW : W.all (okW c e d) = true) (M : Nat) (hmem : W.any (fun w => w.1 == M) = true) : Hits c e d M := by
  simp only [List.any_eq_true, beq_iff_eq] at hmem
  obtain ⟨⟨M', P, is⟩, hw, rfl⟩ := hmem
  simp only [List.all_eq_true] at hW
  exact hits_of_okW c e d hbig M' P is (hW _ hw)

theorem hits_le64 (c e d : Nat) (hbig : ∀ k, 2 * k + d ≤ c * 2 ^ (k + e)) (W : List (Nat × Nat × List Nat))
    (hW : W.all (okW c e d) = true) (hc : (List.range 65).all (fun M => M == 0 || W.any (fun w => w.1 == M)) = true)
    {M : Nat} (h0 : 0 < M) (h : M ≤ 64) : Hits c e d M := by
  simp only [List.all_eq_true, List.mem_range] at hc
  have h2 := hc M (by omega)
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with h2 | h2
  · omega
  · exact hits_from c e d hbig W hW M h2

end Tame
