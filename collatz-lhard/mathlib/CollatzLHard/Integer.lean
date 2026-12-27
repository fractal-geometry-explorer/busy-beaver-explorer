import CollatzLHard.Coalescence

/-!
# From the 2-adic seed to a natural number of the right length

`Coalescence.ord_hard_unconditional` speaks about a 2-adic seed `3^D (c₀ + Σ_t [b_t] δ_t + 2^(T+1) H)` and its parity
after `T` steps.  The draft's problem is `F(x) = T^bitlength(x)(x) mod 2` on natural numbers.  This file closes that
gap with explicit functions, so that nothing is left to an existence statement that depends on the instance:

* `seedOf K y`: an explicit natural number with exactly `K + 6` binary digits and `F (seedOf K y) = par (T^K y)`
  (`seedOf_spec`; Section 6, "Matching the length": a representative of `y` modulo `2^(K+1)` in `[9·2^(K−1), 18·2^(K−1))`
  not divisible by 3, then the six-step prefix);
* `ord_hard_integer`: for every `n` there are a step count `T` and **natural numbers** `c₀, δ_t < 2^(T+1)`, chosen
  from `n` alone, such that for every ORD instance on `n` vertices the number
  `x = seedOf T (c₀ + Σ_t [b_t] δ_t)` has exactly `T + 6` binary digits and `F x = [a precedes b]`.

So the reduction is: control bits (each a single input literal) ↦ a sum of selected advice constants ↦ `seedOf`
(reduce modulo `2^(T+1)`, compare, add a constant, divide by 9, add a constant).  That this map is a threshold
circuit is not formalized.
-/

namespace Collatz

/-- Number of binary digits of a positive natural number. -/
def bitlength (x : ℕ) : ℕ := Nat.log 2 x + 1

/-- The problem `F` of the draft: the parity after as many steps as `x` has binary digits. -/
def F (x : ℕ) : ℕ := par (Tn (bitlength x) x)

/-- The prefix constant `b` for the residue `c` modulo 9 (the six pairs of Section 6). -/
def prefB (c : ℤ) : ℤ :=
  if c = 1 then 4 else if c = 2 then 8 else if c = 4 then 24 else if c = 5 then 34 else if c = 7 then 49 else 48

/-- The six-step prefix: `T⁶(64q + b) = 9q + c`. -/
theorem prefix_step (q c : ℤ) (hc : c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 7 ∨ c = 8) :
    Tn 6 (64 * q + prefB c) = 9 * q + c := by
  have key : ∀ b c' : ℤ, Tn 6 b = c' → un 6 b = 2 → Tn 6 (64 * q + b) = 9 * q + c' := by
    intro b c' h1 h2
    have := Tn_shift 6 b q
    rw [h1, h2] at this
    rw [show 64 * q + b = b + 2 ^ 6 * q by ring, this]; ring
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 4 1 (by decide) (by decide)
  · exact key 8 2 (by decide) (by decide)
  · exact key 24 4 (by decide) (by decide)
  · exact key 34 5 (by decide) (by decide)
  · exact key 49 7 (by decide) (by decide)
  · exact key 48 8 (by decide) (by decide)

/-- The representative of `y` modulo `2^(K+1)` in `[9·2^(K−1), 18·2^(K−1))` that is not divisible by 3. -/
def seedZ (K : ℕ) (y : ℤ) : ℤ :=
  if (2 : ℤ) ^ (K - 1) ≤ y % (4 * 2 ^ (K - 1)) then
    (if (y % (4 * 2 ^ (K - 1)) + 8 * 2 ^ (K - 1)) % 3 = 0 then y % (4 * 2 ^ (K - 1)) + 12 * 2 ^ (K - 1)
      else y % (4 * 2 ^ (K - 1)) + 8 * 2 ^ (K - 1))
  else
    (if (y % (4 * 2 ^ (K - 1)) + 12 * 2 ^ (K - 1)) % 3 = 0 then y % (4 * 2 ^ (K - 1)) + 16 * 2 ^ (K - 1)
      else y % (4 * 2 ^ (K - 1)) + 12 * 2 ^ (K - 1))

/-- **The seed**: an explicit function of the residue `y`. -/
def seedOf (K : ℕ) (y : ℤ) : ℕ :=
  if K = 0 then (if y % 2 = 0 then 48 else 34)
  else (64 * (seedZ K y / 9) + prefB (seedZ K y % 9)).toNat

theorem two_pow_mod3 (n : ℕ) : (2 : ℤ) ^ n % 3 = 1 ∨ (2 : ℤ) ^ n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem seedZ_spec (K : ℕ) (hK : 1 ≤ K) (y : ℤ) :
    (∃ j : ℤ, seedZ K y = y + 2 ^ (K + 1) * j) ∧ 9 * (2 : ℤ) ^ (K - 1) ≤ seedZ K y ∧
      seedZ K y < 18 * 2 ^ (K - 1) ∧ seedZ K y % 3 ≠ 0 := by
  have h2K : (2 : ℤ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have hM1 : (1 : ℤ) ≤ 2 ^ (K - 1) := one_le_pow₀ (by norm_num)
  have hM3 := two_pow_mod3 (K - 1)
  rw [h2K]
  unfold seedZ
  generalize (2 : ℤ) ^ (K - 1) = M at *
  have hr0 : 0 ≤ y % (4 * M) := Int.emod_nonneg _ (by omega)
  have hr1 : y % (4 * M) < 4 * M := Int.emod_lt_of_pos _ (by omega)
  have hy : y % (4 * M) + 4 * M * (y / (4 * M)) = y := Int.emod_add_mul_ediv y (4 * M)
  generalize y % (4 * M) = r at *
  generalize y / (4 * M) = d at *
  split_ifs with h1 h2 h2
  · exact ⟨⟨3 - d, by linear_combination hy⟩, by omega, by omega, by omega⟩
  · exact ⟨⟨2 - d, by linear_combination hy⟩, by omega, by omega, by omega⟩
  · exact ⟨⟨4 - d, by linear_combination hy⟩, by omega, by omega, by omega⟩
  · exact ⟨⟨3 - d, by linear_combination hy⟩, by omega, by omega, by omega⟩

/-- **Matching the length, explicitly**: `seedOf K y` has exactly `K + 6` binary digits, and `F` of it is the parity
of `y` after `K` steps. -/
theorem seedOf_spec (K : ℕ) (y : ℤ) :
    bitlength (seedOf K y) = K + 6 ∧ F (seedOf K y) = par (Tn K y) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have e : par (Tn 0 y) = if y % 2 = 0 then 0 else 1 := by simp [Tn, par]
    have b48 : bitlength 48 = 6 := by
      unfold bitlength; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 5) (by norm_num) (by norm_num)]
    have b34 : bitlength 34 = 6 := by
      unfold bitlength; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 5) (by norm_num) (by norm_num)]
    have f48 : F 48 = 0 := by unfold F; rw [b48]; decide
    have f34 : F 34 = 1 := by unfold F; rw [b34]; decide
    rw [e]; unfold seedOf
    by_cases h : y % 2 = 0 <;> simp [h, b48, b34, f48, f34]
  · obtain ⟨⟨j, hj⟩, hz1, hz2, hz3⟩ := seedZ_spec K hK y
    have hM1 : (1 : ℤ) ≤ 2 ^ (K - 1) := one_le_pow₀ (by norm_num)
    have hne : K ≠ 0 := by omega
    set z := seedZ K y with hzdef
    have hc : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    have hb : 0 ≤ prefB (z % 9) ∧ prefB (z % 9) < 64 := by
      rcases hc with h | h | h | h | h | h <;> rw [h] <;> simp [prefB]
    have hx : seedOf K y = (64 * (z / 9) + prefB (z % 9)).toNat := by simp [seedOf, hne, hzdef]
    have hxi : (0 : ℤ) ≤ 64 * (z / 9) + prefB (z % 9) := by omega
    have hP5 : (2 : ℤ) ^ (K + 5) = 64 * 2 ^ (K - 1) := by
      rw [show K + 5 = (K - 1) + 6 by omega, pow_add]; ring
    have hP6 : (2 : ℤ) ^ (K + 5 + 1) = 128 * 2 ^ (K - 1) := by
      rw [show K + 5 + 1 = (K - 1) + 7 by omega, pow_add]; ring
    have hbl : bitlength (seedOf K y) = K + 6 := by
      unfold bitlength
      rw [hx, Nat.log_eq_of_pow_le_of_lt_pow (m := K + 5)]
      · zify; rw [Int.toNat_of_nonneg hxi, hP5]; omega
      · zify; rw [Int.toNat_of_nonneg hxi, hP6]; omega
    refine ⟨hbl, ?_⟩
    unfold F
    rw [hbl, hx, Int.toNat_of_nonneg hxi, Tn_add K 6, prefix_step _ _ hc,
      show 9 * (z / 9) + z % 9 = z by omega, hj, par_Tn_mod]

end Collatz

namespace Collatz.Adic

open Collatz.Ord

/-- Sum of the natural-number constants selected by the bits. -/
def selSumN : List ℕ → List Bool → ℕ
  | δ :: δs, b :: bs => (if b then δ else 0) + selSumN δs bs
  | _, _ => 0

theorem appr_eq (n : ℕ) (x : Z2) : ∃ k : Z2, ((x.appr n : ℕ) : Z2) = x + 2 ^ n * k := by
  have h := PadicInt.appr_spec n x
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by push_cast at hk ⊢; linear_combination -hk⟩

/-- Reducing every constant modulo `2^n` (with a factor `u` folded in) changes the selected sum by a multiple of
`2^n`. -/
theorem selSumN_appr (n : ℕ) (u : Z2) : ∀ (δs : List Z2) (bs : List Bool),
    ∃ k : Z2, ((selSumN (δs.map fun δ => (u * δ).appr n) bs : ℕ) : Z2) = u * selSum δs bs + 2 ^ n * k := by
  intro δs
  induction δs with
  | nil => intro bs; exact ⟨0, by simp [selSumN, selSum]⟩
  | cons δ δs ih =>
    intro bs
    rcases bs with _ | ⟨b, bs⟩
    · exact ⟨0, by simp [selSumN, selSum]⟩
    · obtain ⟨k, hk⟩ := ih bs
      obtain ⟨k', hk'⟩ := appr_eq n (u * δ)
      simp only [List.map_cons, selSumN, selSum, Nat.cast_add, hk]
      rcases b with _ | _
      · exact ⟨k, by simp⟩
      · exact ⟨k' + k, by simp only [ite_true, hk']; ring⟩

/-- **ORD reduces to `F` on natural numbers of one length.**  For every `n` (and every large enough `w ≥ 8n`) there
are a step count `T` and natural numbers `c₀, δ_t < 2^(T+1)`, chosen from `n` alone, such that for every line `π`
through `0, …, n − 1` and all `a`, `b` on it, the number `x = seedOf T (c₀ + Σ_t [b_t] δ_t)`, with `b_t` the control
bits of the instance, has exactly `T + 6` binary digits and `F x = [a precedes b]`. -/
theorem ord_hard_integer :
    ∃ K : ℕ, 17 ≤ K ∧ ∃ w0 : ℕ, ∀ w, w0 ≤ w → ∀ n, 1 ≤ n → 8 * n ≤ w →
      ∃ (T c0 : ℕ) (δs : List ℕ), δs.length = (wordPos n).length ∧
        T ≤ (wordPos n).length * draftCost K w + 2 + Nat.log 2 ((4 * n + 1) * (w ^ 20 * Lw K w ^ 4) ^ 30) ∧
        c0 < 2 ^ (T + 1) ∧ (∀ δ ∈ δs, δ < 2 ^ (T + 1)) ∧
        ∀ (π : List ℕ), π.Nodup → π.length = n → (∀ v ∈ π, v < n) → ∀ a b, a ∈ π → b ∈ π →
          bitlength (seedOf T ((c0 + selSumN δs (ordBits n π a b) : ℕ) : ℤ)) = T + 6 ∧
          F (seedOf T ((c0 + selSumN δs (ordBits n π a b) : ℕ) : ℤ)) = if precedes π a b then 1 else 0 := by
  obtain ⟨K, hK, w0, h⟩ := ord_hard_unconditional
  refine ⟨K, hK, w0, fun w hw n hn hnw => ?_⟩
  obtain ⟨T, c0, δs, hlen, hT, hpar⟩ := h w hw n hn hnw
  set u : Z2 := 3 ^ ((w ^ 20 * Lw K w ^ 4) ^ 30) with hu
  refine ⟨T, (u * c0).appr (T + 1), δs.map (fun δ => (u * δ).appr (T + 1)), by simpa using hlen, hT,
    PadicInt.appr_lt _ _, ?_, fun π hnd hl hπ a b ha hb => ?_⟩
  · intro δ hδ
    obtain ⟨δ', -, rfl⟩ := List.mem_map.mp hδ
    exact PadicInt.appr_lt _ _
  · obtain ⟨hbl, hF⟩ := seedOf_spec T
      (((u * c0).appr (T + 1) + selSumN (δs.map fun δ => (u * δ).appr (T + 1)) (ordBits n π a b) : ℕ) : ℤ)
    refine ⟨hbl, ?_⟩
    rw [hF, ← hpar π hnd hl hπ a b ha hb 0]
    obtain ⟨k1, hk1⟩ := appr_eq (T + 1) (u * c0)
    obtain ⟨k2, hk2⟩ := selSumN_appr (T + 1) u δs (ordBits n π a b)
    rw [← par_cast, ← (Tn_cast T _).1]
    have e : ((((u * c0).appr (T + 1) + selSumN (δs.map fun δ => (u * δ).appr (T + 1)) (ordBits n π a b) : ℕ) : ℤ) : Z2) =
        u * (c0 + selSum δs (ordBits n π a b) + 2 ^ (T + 1) * 0) + 2 ^ (T + 1) * (k1 + k2) := by
      rw [Int.cast_natCast, Nat.cast_add, hk1, hk2]; ring
    rw [e, par_Tn_mod]

end Collatz.Adic
