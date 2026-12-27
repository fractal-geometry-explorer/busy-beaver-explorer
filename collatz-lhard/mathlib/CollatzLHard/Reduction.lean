import CollatzLHard.Integer

/-!
# From the 2-adic seed to an integer of the right length

`Coalescence.ord_hard_unconditional` gives, for every `n`, 2-adic constants `c₀, δ_t` and a step count `t` such that
the parity after `t` steps of `3^D (c₀ + Σ_t [b_t] δ_t)` answers ORD.  The problem `F` of the draft takes a natural
number `x` and runs exactly `bitlength x` steps.  This file closes that gap in a form that needs no division and no
case split on the value of the sum:

* the seed is doubled (one more step, so the step count `K = t + 1` is positive);
* the six prefix pairs `(b_i, c_i)` of Section 6 (`T⁶(64q + b_i) = 9q + c_i`) give six candidates.  The factor
  `3^D`, the inverse of `9` and the offsets `c_i`, `b_i` are folded into natural-number advice constants
  `A_i, Δ_t < 2^(t+8)`, so that candidate `i` is

      X_i = (A_i + Σ_t [b_t] Δ_t) mod 2^(t+8);

* `ord_integer`: **some candidate has exactly `t + 7` binary digits, and every candidate with `t + 7` digits has
  `F(X_i) = [a precedes b]`**.

`Integer.ord_hard_integer` reaches the same goal with one explicit function `seedOf` (a case split on the value of
the sum and an exact division by `9`); the form here trades that for six parallel candidates, which is what a
constant-depth circuit wants.  So the reduction is: one sum of selected advice constants, added to six constants, reduced modulo a power of two (drop
the high bits), and a choice between the six results that looks at two bits of each.  `Circuit.lean` turns this into
threshold circuits.
-/

namespace Collatz

theorem bitlength_eq {x K : ℕ} (h1 : 2 ^ K ≤ x) (h2 : x < 2 ^ (K + 1)) : bitlength x = K + 1 := by
  unfold bitlength
  rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

/-! ## The six-step prefix -/

/-- The six prefix pairs `(b, c)` of Section 6: the inputs `b`. -/
def pb : Fin 6 → ℕ := ![4, 8, 24, 34, 49, 48]

/-- The six prefix pairs `(b, c)` of Section 6: the outputs `c`, the six units modulo `9`. -/
def pc : Fin 6 → ℕ := ![1, 2, 4, 5, 7, 8]

theorem pb_lt (i : Fin 6) : pb i < 64 := by fin_cases i <;> simp [pb]

theorem prefix_steps (i : Fin 6) (q : ℤ) : Tn 6 (64 * q + pb i) = 9 * q + pc i := by
  have key : ∀ i : Fin 6, Tn 6 (pb i) = pc i ∧ un 6 (pb i) = 2 := by decide
  obtain ⟨h1, h2⟩ := key i
  have := Tn_shift 6 (pb i) q
  rw [h1, h2] at this
  rw [show 64 * q + (pb i : ℤ) = pb i + 2 ^ 6 * q by ring, this]; ring

/-- **Some candidate has the right size.**  If `9 q_i + c_i ≡ y (mod 2^(k+2))` and `0 ≤ q_i < 2^(k+2)` for each of the
six pairs, then some `q_i` lies in `[2^k, 2^(k+1))`. -/
theorem exists_good (k : ℕ) (y : ℤ) (q : Fin 6 → ℤ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i < 2 ^ (k + 2))
    (hq : ∀ i, (2 : ℤ) ^ (k + 2) ∣ 9 * q i + pc i - y) : ∃ i, 2 ^ k ≤ q i ∧ q i < 2 ^ (k + 1) := by
  have hcop : IsCoprime ((2 : ℤ) ^ (k + 2)) 9 := IsCoprime.pow_left ⟨-4, 1, by norm_num⟩
  set M : ℤ := 2 ^ k with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have h4 : (2 : ℤ) ^ (k + 2) = 4 * M := by rw [hM]; ring
  have h2 : (2 : ℤ) ^ (k + 1) = 2 * M := by rw [hM]; ring
  rw [h4] at hq1 hq hcop; rw [h2]
  have hM3 : M % 3 ≠ 0 := by have := two_pow_mod3 k; rw [hM]; omega
  clear_value M
  -- a representative z ≡ y with 9M ≤ z < 18M and 3 ∤ z
  have hzex : ∃ z : ℤ, (∃ j : ℤ, z = y + 4 * M * j) ∧ 9 * M ≤ z ∧ z < 18 * M ∧ z % 3 ≠ 0 := by
    have hr0 : 0 ≤ y % (4 * M) := Int.emod_nonneg _ (by omega)
    have hr1 : y % (4 * M) < 4 * M := Int.emod_lt_of_pos _ (by omega)
    have e : y % (4 * M) + 4 * M * (y / (4 * M)) = y := Int.emod_add_mul_ediv y (4 * M)
    have hshift : ∀ j : ℤ, ∃ j' : ℤ, y % (4 * M) + 4 * M * j = y + 4 * M * j' :=
      fun j => ⟨j - y / (4 * M), by linear_combination e⟩
    generalize y % (4 * M) = r at hr0 hr1 hshift
    by_cases hr : M ≤ r
    · by_cases h3 : (r + 4 * M * 2) % 3 = 0
      · exact ⟨r + 4 * M * 3, hshift 3, by omega, by omega, by omega⟩
      · exact ⟨r + 4 * M * 2, hshift 2, by omega, by omega, h3⟩
    · by_cases h3 : (r + 4 * M * 3) % 3 = 0
      · exact ⟨r + 4 * M * 4, hshift 4, by omega, by omega, by omega⟩
      · exact ⟨r + 4 * M * 3, hshift 3, by omega, by omega, h3⟩
  obtain ⟨z, ⟨j, hzy⟩, hz1, hz2, hz3⟩ := hzex
  have hc : ∃ i : Fin 6, z % 9 = pc i := by
    have : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨0, by simp [pc, h]⟩
    · exact ⟨1, by simp [pc, h]⟩
    · exact ⟨2, by simp [pc, h]⟩
    · exact ⟨3, by simp [pc, h]⟩
    · exact ⟨4, by simp [pc, h]⟩
    · exact ⟨5, by simp [pc, h]⟩
  obtain ⟨i, hi⟩ := hc
  refine ⟨i, ?_⟩
  have hzq : z = 9 * (z / 9) + pc i := by omega
  have hd : 4 * M ∣ (z / 9 - q i) * 9 := by
    obtain ⟨s, hs⟩ := hq i
    exact ⟨j - s, by linear_combination -hzq + hzy - hs⟩
  have hd' := hcop.dvd_of_dvd_mul_right hd
  have h0 := hq0 i
  have h1 := hq1 i
  have : z / 9 - q i = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  constructor <;> omega

end Collatz

namespace Collatz.Adic

open Collatz.Ord

/-! ## Natural-number representatives -/

/-- A natural number below `2^L` congruent to `y` modulo `2^L`. -/
noncomputable def nrep (L : ℕ) (y : Z2) : ℕ := Classical.choose (exists_int_rep L y) % 2 ^ L

theorem nrep_lt (L : ℕ) (y : Z2) : nrep L y < 2 ^ L := Nat.mod_lt _ (by positivity)

theorem dvd_sub_mod (L n : ℕ) : (2 : Z2) ^ L ∣ (n : Z2) - ((n % 2 ^ L : ℕ) : Z2) := by
  refine ⟨((n / 2 ^ L : ℕ) : Z2), ?_⟩
  have := Nat.mod_add_div n (2 ^ L)
  have h : ((n % 2 ^ L + 2 ^ L * (n / 2 ^ L) : ℕ) : Z2) = (n : Z2) := by rw [this]
  push_cast at h
  linear_combination -h

theorem nrep_spec (L : ℕ) (y : Z2) : (2 : Z2) ^ L ∣ y - nrep L y := by
  have h1 := Classical.choose_spec (exists_int_rep L y)
  have h2 := dvd_sub_mod L (Classical.choose (exists_int_rep L y))
  have := dvd_add h1 h2
  unfold nrep
  convert this using 1; ring

theorem selSumN_map_mul (c : ℕ) : ∀ (δs : List ℕ) (bs : List Bool),
    selSumN (δs.map (c * ·)) bs = c * selSumN δs bs
  | [], _ => by simp [selSumN]
  | _ :: _, [] => by simp [selSumN]
  | δ :: δs, b :: bs => by
    simp only [List.map_cons, selSumN, selSumN_map_mul c δs bs]
    cases b <;> simp [Nat.mul_add]

theorem selSum_rep (L : ℕ) (u : Z2) : ∀ (δs : List Z2) (bs : List Bool),
    (2 : Z2) ^ L ∣ u * selSum δs bs - (selSumN (δs.map fun δ => nrep L (u * δ)) bs : ℕ)
  | [], _ => by simp [selSum, selSumN]
  | _ :: _, [] => by simp [selSum, selSumN]
  | δ :: δs, b :: bs => by
    have ih := selSum_rep L u δs bs
    simp only [List.map_cons, selSum, selSumN]
    cases b
    · simpa using ih
    · have := dvd_add (nrep_spec L (u * δ)) ih
      simp only [ite_true]; push_cast
      convert this using 1; ring

/-! ## From the 2-adic seed to integers -/

/-- If the parity after `t` steps of `3^D (s + 2^(t+1) H)` is `ans` for every `H`, then every integer congruent to
`2 · 3^D · s` modulo `2^(t+2)` has parity `ans` after `t + 1` steps. -/
theorem par_int_of_seed (t D : ℕ) (s : Z2) (ans : ℕ)
    (h : ∀ H : Z2, par (Tn t (3 ^ D * (s + 2 ^ (t + 1) * H))) = ans) (z : ℤ)
    (hz : (2 : Z2) ^ (t + 2) ∣ (z : Z2) - 2 * 3 ^ D * s) : Collatz.par (Collatz.Tn (t + 1) z) = ans := by
  obtain ⟨k, hk⟩ := hz
  have h3 : (3 : Z2) ^ D * p3 (-(D : ℤ)) = 1 := by
    rw [← p3_nat, ← p3_add]; simp [p3]
  have e : (z : Z2) = 2 * (3 ^ D * (s + 2 ^ (t + 1) * (p3 (-(D : ℤ)) * k))) := by
    linear_combination hk - (2 ^ (t + 2) * k) * h3
  have hT : ∀ u : Z2, T (2 * u) = u := by
    intro u; apply cancel_two; rw [two_T]
    have : par (2 * u) = 0 := by unfold par; simp
    rw [this]; simp
  rw [← par_cast, ← (Tn_cast (t + 1) z).1, e]
  simp only [Tn]
  rw [hT]; exact h _

theorem mul64_add_mod (a b P : ℕ) (hb : b < 64) : (64 * a + b) % (64 * P) = 64 * (a % P) + b := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  have hr := Nat.mod_lt a hP
  have e := Nat.mod_add_div a P
  have : 64 * a + b = 64 * (a % P) + b + 64 * P * (a / P) := by
    conv_lhs => rw [← e]
    ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **The integer form of the reduction.**  There are constants `K₀`, `w₀` such that for every `n ≥ 1` there are a
step count `t` and natural-number advice constants `A_0, …, A_5` and `Δ_s` (one per control bit), depending on `n`
alone, with: for every line `π` on the vertices `0, …, n − 1` and every `a`, `b` on it, among the six candidates

    X_i = (A_i + Σ_s [b_s] Δ_s) mod 2^(t+8)

some `X_i` has exactly `t + 7` binary digits, and every `X_i` with exactly `t + 7` binary digits has
`F(X_i) = [a precedes b]`. -/
theorem ord_integer :
    ∃ K0 w0 : ℕ, ∀ n, 1 ≤ n → ∃ (t : ℕ) (A : Fin 6 → ℕ) (Δ : List ℕ), Δ.length = (wordPos n).length ∧
      t ≤ (wordPos n).length * draftCost K0 (w0 + 8 * n) + 2 +
        Nat.log 2 ((4 * n + 1) * ((w0 + 8 * n) ^ 20 * Lw K0 (w0 + 8 * n) ^ 4) ^ 30) ∧
      ∀ (π : List ℕ), π.Nodup → π.length = n → (∀ v ∈ π, v < n) → ∀ a b, a ∈ π → b ∈ π →
        (∃ i, 2 ^ (t + 6) ≤ (A i + selSumN Δ (ordBits n π a b)) % 2 ^ (t + 8) ∧
          (A i + selSumN Δ (ordBits n π a b)) % 2 ^ (t + 8) < 2 ^ (t + 7)) ∧
        ∀ i, 2 ^ (t + 6) ≤ (A i + selSumN Δ (ordBits n π a b)) % 2 ^ (t + 8) →
          (A i + selSumN Δ (ordBits n π a b)) % 2 ^ (t + 8) < 2 ^ (t + 7) →
          F ((A i + selSumN Δ (ordBits n π a b)) % 2 ^ (t + 8)) = if precedes π a b then 1 else 0 := by
  obtain ⟨K0, -, w0, hw0⟩ := ord_hard_unconditional
  refine ⟨K0, w0, fun n hn => ?_⟩
  obtain ⟨t, c0, δs, hlen, ht, hpar⟩ := hw0 (w0 + 8 * n) (by omega) n hn (by omega)
  set D := ((w0 + 8 * n) ^ 20 * Lw K0 (w0 + 8 * n) ^ 4) ^ 30 with hD
  clear_value D
  -- `u = 1/9`, and the advice constants
  set u : Z2 := p3 (-2) with hu
  have h9 : (9 : Z2) * u = 1 := by
    have : (9 : Z2) = p3 2 := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, p3_nat]; norm_num
    rw [this, hu, ← p3_add]; simp [p3]
  clear_value u
  set Δq : List ℕ := δs.map fun δ => nrep (t + 2) (u * (2 * 3 ^ D) * δ) with hΔq
  set Aq : Fin 6 → ℕ := fun i => nrep (t + 2) (u * (2 * 3 ^ D * c0 - pc i)) with hAq
  refine ⟨t, fun i => 64 * Aq i + pb i, Δq.map (64 * ·), by simp [hΔq, hlen], ht, ?_⟩
  intro π hnd hl hπ a b ha hb
  set bs := ordBits n π a b with hbs
  set S := selSumN Δq bs with hS
  set ans : ℕ := if precedes π a b then 1 else 0 with hans
  set q : Fin 6 → ℕ := fun i => (Aq i + S) % 2 ^ (t + 2) with hq
  -- the candidates are `64 q_i + b_i`
  have hX : ∀ i, (64 * Aq i + pb i + selSumN (Δq.map (64 * ·)) bs) % 2 ^ (t + 8) = 64 * q i + pb i := by
    intro i
    rw [selSumN_map_mul, show 2 ^ (t + 8) = 64 * 2 ^ (t + 2) by ring,
      show 64 * Aq i + pb i + 64 * S = 64 * (Aq i + S) + pb i by ring, mul64_add_mod _ _ _ (pb_lt i)]
  have hq1 : ∀ i, q i < 2 ^ (t + 2) := fun i => Nat.mod_lt _ (by positivity)
  -- `9 q_i + c_i ≡ 2 · 3^D (c₀ + Σ)` modulo `2^(t+2)`
  set Y : Z2 := 2 * 3 ^ D * (c0 + selSum δs bs) with hY
  have hcong : ∀ i, (2 : Z2) ^ (t + 2) ∣ ((9 * (q i : ℤ) + pc i : ℤ) : Z2) - Y := by
    intro i
    have h1 : (2 : Z2) ^ (t + 2) ∣ u * (2 * 3 ^ D * c0 - pc i) - (Aq i : ℕ) := nrep_spec (t + 2) _
    have h2 : (2 : Z2) ^ (t + 2) ∣ u * (2 * 3 ^ D) * selSum δs bs - (S : ℕ) := selSum_rep (t + 2) _ δs bs
    have h3 : (2 : Z2) ^ (t + 2) ∣ ((Aq i + S : ℕ) : Z2) - ((q i : ℕ) : Z2) := dvd_sub_mod (t + 2) (Aq i + S)
    obtain ⟨k1, hk1⟩ := h1
    obtain ⟨k2, hk2⟩ := h2
    obtain ⟨k3, hk3⟩ := h3
    refine ⟨-9 * (k1 + k2 + k3), ?_⟩
    rw [hY]
    push_cast at hk3 ⊢
    linear_combination -9 * hk1 - 9 * hk2 - 9 * hk3 +
      ((2 * 3 ^ D * c0 - (pc i : Z2)) + 2 * 3 ^ D * selSum δs bs) * h9
  have hpow6 : 2 ^ (t + 6) = 64 * 2 ^ t := by ring
  have hpow7 : 2 ^ (t + 7) = 64 * 2 ^ (t + 1) := by ring
  constructor
  · -- some candidate has the right size
    have hgood := exists_good t (nrep (t + 2) Y) (fun i => (q i : ℤ)) (fun i => by positivity)
      (fun i => by exact_mod_cast hq1 i) (fun i => by
        have h1 := hcong i
        have h2 := nrep_spec (t + 2) Y
        have := dvd_add h1 h2
        have key : ((2 : ℕ) : Z2) ^ (t + 2) ∣ ((9 * (q i : ℤ) + pc i - nrep (t + 2) Y : ℤ) : Z2) := by
          convert this using 1; push_cast; ring
        exact_mod_cast (PadicInt.pow_p_dvd_int_iff (t + 2) _).mp key)
    obtain ⟨i, hi1, hi2⟩ := hgood
    refine ⟨i, ?_⟩
    rw [hX i, hpow6, hpow7]
    have hi1' : 2 ^ t ≤ q i := by exact_mod_cast hi1
    have hi2' : q i < 2 ^ (t + 1) := by exact_mod_cast hi2
    have := pb_lt i
    constructor <;> omega
  · intro i h1 h2
    have hbl := bitlength_eq h1 h2
    rw [F, hbl]
    rw [hX i]
    rw [show t + 6 + 1 = (t + 1) + 6 by ring, Collatz.Tn_add]
    have := prefix_steps i (q i)
    push_cast
    rw [this]
    exact par_int_of_seed t D (c0 + selSum δs bs) ans (fun H => hpar π hnd hl hπ a b ha hb H) _ (by
        have := hcong i
        rw [hY] at this
        convert this using 1)

end Collatz.Adic
