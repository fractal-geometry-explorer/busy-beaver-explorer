import Basic

/-!
# The finite computations of the draft, for all values of the free parameters

Each table entry of the draft is checked by evaluation on one small number, and the affine shift law (`Basic.shift`)
turns it into a statement for every value of the higher bits.

* `switch`: the seven-step switch of Section 5, Step 2 (74, 75, 76 ↦ 17, 16, 17, three odd steps each), and
  `switch_swaps`: the two settings exchange which output has the lower offset.
* `prefix_steps`: the six-step prefix of Section 6, `T⁶(64q + b) = 9q + c` for all six pairs.
* `seed_length`: the whole "Matching the length" step of Section 6.  For every `K ≥ 1` and every integer `y` there is
  a natural number `x` with exactly `K + 6` binary digits whose parity after `K + 6` steps equals the parity of `y`
  after `K` steps.  So `F x` is the parity the packed residue was built to produce.
* `mod8_table`: the three-step table of Appendix A (absorption), for every value of the quotient.
* `lemma2_path`, `launch_up`, `launch_down`, `descend`: the exact moves of Lemma 2 on the pair parameters `(d, c)`,
  which `Basic.pair_step` ties to the real records.
-/

namespace Collatz

theorem Tn_add (k : Nat) : ∀ (m : Nat) (x : Int), Tn (k + m) x = Tn k (Tn m x) := by
  intro m
  induction m with
  | zero => intro x; rfl
  | succ m ih => intro x; rw [← Nat.add_assoc]; simp only [Tn]; exact ih (T x)

/-! ## The seven-step switch -/

theorem switch (q : Int) :
    Tn 7 (74 + 128 * q) = 17 + 27 * q ∧ un 7 (74 + 128 * q) = 3 ∧
    Tn 7 (75 + 128 * q) = 16 + 27 * q ∧ un 7 (75 + 128 * q) = 3 ∧
    Tn 7 (76 + 128 * q) = 17 + 27 * q ∧ un 7 (76 + 128 * q) = 3 := by
  have h1 := shift 7 74 q; have h2 := shift 7 75 q; have h3 := shift 7 76 q
  have a1 : Tn 7 74 = 17 := by decide
  have a2 : Tn 7 75 = 16 := by decide
  have a3 : Tn 7 76 = 17 := by decide
  have b1 : un 7 74 = 3 := by decide
  have b2 : un 7 75 = 3 := by decide
  have b3 : un 7 76 = 3 := by decide
  simp only [a1, a2, a3, b1, b2, b3] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- The two records `b + 3^a H` and `b + 1 + 3^a H` enter the switch as `74 + 128q`, `75 + 128q` in one setting and
as `75 + 128q`, `76 + 128q` in the other (the residues differ by `3^(−a)`, which shifts both offsets by one).  The
record with the lower input offset leaves with the higher output offset in the first setting and the lower one in the
second, and in both settings the two outputs are `16 + 27q` and `17 + 27q`. -/
theorem switch_swaps (q : Int) :
    (Tn 7 (74 + 128 * q) = Tn 7 (75 + 128 * q) + 1) ∧ (Tn 7 (75 + 128 * q) + 1 = Tn 7 (76 + 128 * q)) := by
  obtain ⟨a, -, b, -, c, -⟩ := switch q
  omega

/-! ## The six-step prefix -/

/-- The six pairs `(b, c)` of Section 6. -/
def prefixPairs : List (Int × Int) := [(4, 1), (8, 2), (24, 4), (34, 5), (49, 7), (48, 8)]

theorem prefix_steps (q : Int) : ∀ p ∈ prefixPairs, Tn 6 (64 * q + p.1) = 9 * q + p.2 := by
  intro p hp
  have key : ∀ p ∈ prefixPairs, Tn 6 p.1 = p.2 ∧ un 6 p.1 = 2 := by decide
  obtain ⟨h1, h2⟩ := key p hp
  have := Tn_shift 6 p.1 q
  rw [h1, h2] at this
  rw [show 64 * q + p.1 = p.1 + 2 ^ 6 * q by omega, this]
  omega

/-! ## Matching the length -/

/-- Number of binary digits of a positive natural number. -/
def bitlength (x : Nat) : Nat := Nat.log2 x + 1

/-- The problem `F` of the draft. -/
def F (x : Nat) : Nat := par (Tn (bitlength x) x)

theorem bitlength_eq {x K : Nat} (h1 : 2 ^ K ≤ x) (h2 : x < 2 ^ (K + 1)) : bitlength x = K + 1 := by
  have hx : x ≠ 0 := by have := Nat.two_pow_pos K; omega
  unfold bitlength
  rw [(Nat.log2_eq_iff hx).mpr ⟨h1, h2⟩]

theorem par_add_even (z w : Int) (hw : w % 2 = 0) : par (z + w) = par z := by
  obtain ⟨m, rfl⟩ : ∃ m, w = 2 * m := ⟨w / 2, by omega⟩
  exact par_add_two_mul z m

theorem two_pow_mod3 (n : Nat) : (2 : Int) ^ n % 3 = 1 ∨ (2 : Int) ^ n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- **Matching the length** (Section 6).  For `K ≥ 1` and any residue `y` there is a seed `x` with exactly `K + 6`
binary digits and `F x = par (T^K y)`. -/
theorem seed_length (K : Nat) (hK : 1 ≤ K) (y : Int) :
    ∃ x : Nat, bitlength x = K + 6 ∧ F x = par (Tn K y) := by
  -- N = 2^K is even and at least 2
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ K = 2 * M := ⟨2 ^ (K - 1), by
    rw [← Nat.pow_succ']; congr 1; omega⟩
  have hM1 : 1 ≤ M := by have := Nat.two_pow_pos K; omega
  have hN : (2 : Int) ^ K = 2 * (M : Int) := by exact_mod_cast hM
  have hM3 : (M : Int) % 3 ≠ 0 := by
    have := two_pow_mod3 K; rw [hN] at this; omega
  -- a representative z ≡ y (mod 2N) with 9N/2 ≤ z < 9N and 3 ∤ z
  have hzex : ∃ z : Int, (z - y) % (4 * M) = 0 ∧ 9 * M ≤ z ∧ z < 18 * M ∧ z % 3 ≠ 0 := by
    have hr0 : 0 ≤ y % (4 * (M : Int)) := Int.emod_nonneg _ (by omega)
    have hr1 : y % (4 * (M : Int)) < 4 * M := Int.emod_lt_of_pos _ (by omega)
    have hdiv : (y % (4 * (M : Int)) - y) % (4 * M) = 0 := by
      rw [Int.sub_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.sub_self, Int.zero_emod]
    have hshift : ∀ j : Int, (y % (4 * (M : Int)) + 4 * M * j - y) % (4 * M) = 0 := by
      intro j
      rw [show y % (4 * (M : Int)) + 4 * M * j - y = (y % (4 * (M : Int)) - y) + 4 * M * j by omega,
        Int.add_mul_emod_self_left, hdiv]
    generalize y % (4 * (M : Int)) = r at hr0 hr1 hshift
    by_cases hr : M ≤ r
    · by_cases h3 : (r + 4 * M * 2) % 3 = 0
      · exact ⟨r + 4 * M * 3, hshift 3, by omega, by omega, by omega⟩
      · exact ⟨r + 4 * M * 2, hshift 2, by omega, by omega, h3⟩
    · by_cases h3 : (r + 4 * M * 3) % 3 = 0
      · exact ⟨r + 4 * M * 4, hshift 4, by omega, by omega, by omega⟩
      · exact ⟨r + 4 * M * 3, hshift 3, by omega, by omega, h3⟩
  obtain ⟨z, hzy, hz1, hz2, hz3⟩ := hzex
  -- write z = 9q + c and pick the prefix pair with this c
  have hc : ∃ p ∈ prefixPairs, z % 9 = p.2 := by
    have : z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 4 ∨ z % 9 = 5 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨(4, 1), by simp [prefixPairs], h⟩
    · exact ⟨(8, 2), by simp [prefixPairs], h⟩
    · exact ⟨(24, 4), by simp [prefixPairs], h⟩
    · exact ⟨(34, 5), by simp [prefixPairs], h⟩
    · exact ⟨(49, 7), by simp [prefixPairs], h⟩
    · exact ⟨(48, 8), by simp [prefixPairs], h⟩
  obtain ⟨p, hp, hpc⟩ := hc
  have hpb : 0 ≤ p.1 ∧ p.1 < 64 := by
    simp [prefixPairs] at hp; rcases hp with h | h | h | h | h | h <;> simp [h]
  have hpc9 : 0 < p.2 ∧ p.2 < 9 := by
    simp [prefixPairs] at hp; rcases hp with h | h | h | h | h | h <;> simp [h]
  have hq : 2 * M ≤ (z / 9) * 2 ∧ z / 9 < 2 * M := by omega
  have hxi : (0 : Int) ≤ 64 * (z / 9) + p.1 := by omega
  have hP5 : ((2 ^ (K + 5) : Nat) : Int) = 64 * M := by rw [Nat.pow_add, hM]; push_cast; omega
  have hP6 : ((2 ^ (K + 5 + 1) : Nat) : Int) = 128 * M := by
    rw [show K + 5 + 1 = K + 6 by omega, Nat.pow_add, hM]; push_cast; omega
  have hbl : bitlength (64 * (z / 9) + p.1).toNat = K + 6 := by
    apply bitlength_eq <;> omega
  refine ⟨(64 * (z / 9) + p.1).toNat, hbl, ?_⟩
  · unfold F
    rw [hbl, Int.toNat_of_nonneg hxi, Tn_add, prefix_steps _ p hp]
    have hz : 9 * (z / 9) + p.2 = y + 2 ^ K * (2 * ((z - y) / (4 * M))) := by
      rw [hN]
      have : z = 9 * (z / 9) + p.2 := by omega
      have h4 : (z - y) = 4 * M * ((z - y) / (4 * M)) :=
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hzy)).symm
      have h5 : 2 * (M : Int) * (2 * ((z - y) / (4 * M))) = 4 * M * ((z - y) / (4 * M)) := by grind
      omega
    rw [hz, Tn_shift]
    apply par_add_even
    rw [show (3 : Int) ^ un K y * (2 * ((z - y) / (4 * ↑M))) = 2 * (3 ^ un K y * ((z - y) / (4 * ↑M))) by grind]
    omega

/-! ## The three-step table of Appendix A -/

/-- Rows `(r, s, e)`: for an odd difference `d = 8q + r`, choosing `X ≡ s (mod 8)` gives one odd input on each of the
paths from `X` and `X + d` during three steps, and new difference `3q + e`. -/
def mod8Rows : List (Int × Int × Int) := [(1, 4, 0), (3, 2, 1), (5, 5, 2), (7, 5, 3)]

theorem mod8_table (q h : Int) : ∀ row ∈ mod8Rows,
    let X := row.2.1 + 8 * h; let d := 8 * q + row.1
    un 3 X = 1 ∧ un 3 (X + d) = 1 ∧ Tn 3 (X + d) - Tn 3 X = 3 * q + row.2.2 := by
  intro row hrow
  have key : ∀ row ∈ mod8Rows, un 3 row.2.1 = 1 ∧ un 3 (row.2.1 + row.1) = 1 ∧
      Tn 3 (row.2.1 + row.1) - Tn 3 row.2.1 = row.2.2 := by decide
  obtain ⟨k1, k2, k3⟩ := key row hrow
  dsimp only
  have s1 := shift 3 row.2.1 h
  have s2 := shift 3 (row.2.1 + row.1) (h + q)
  rw [show row.2.1 + 8 * h + (8 * q + row.1) = row.2.1 + row.1 + 2 ^ 3 * (h + q) by omega]
  rw [show row.2.1 + 8 * h = row.2.1 + 2 ^ 3 * h by omega]
  rw [k1] at s1; rw [k2] at s2
  refine ⟨s1.2, s2.2, ?_⟩
  rw [s1.1, s2.1]; simp; omega

/-! ## Lemma 2: exact moves on a pair -/

/-- The pair parameters after one step when `X` has parity `x`: the parity of `Y = 3^d X + c` is that of `x + c`, the
gap becomes `d + y − x` and the displacement `(3^y c + y − 3^d' x)/2` (`Basic.pair_step`).  `none` if the gap would
become negative (then the two records exchange roles). -/
def pstep (d : Nat) (c : Int) (x : Nat) : Option (Nat × Int) :=
  let y : Nat := if (x + c) % 2 = 0 then 0 else 1
  if x ≤ d + y then
    let d' := d + y - x
    some (d', (3 ^ y * c + y - 3 ^ d' * x) / 2)
  else none

/-- `pstep` is what really happens: if `Y = 3^d X + c`, `X` has parity `x` and `pstep d c x = some (d', c')`, then
`T Y = 3^d' T X + c'`. -/
theorem pstep_sound (X c : Int) (d : Nat) (d' : Nat) (c' : Int) (hs : pstep d c (par X) = some (d', c')) :
    T (3 ^ d * X + c) = 3 ^ d' * T X + c' := by
  unfold pstep at hs
  have hy : par (3 ^ d * X + c) = (if ((par X : Nat) + c) % 2 = 0 then 0 else 1) := by
    rw [par_pow_mul_add]; unfold par
    by_cases h1 : X % 2 = 0 <;> by_cases h2 : (X + c) % 2 = 0 <;> simp [h1, h2] <;> omega
  generalize hyv : (if ((par X : Nat) + c) % 2 = 0 then 0 else 1 : Nat) = y at hs hy
  dsimp only at hs
  split at hs
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have := pair_step X c d (d + y - par X) (par X) y rfl hy (by omega)
    omega
  · simp at hs

/-- The special path of Lemma 2 that avoids merging at `(1, 1)`, with the parities of `X` chosen at each step. -/
theorem lemma2_path :
    pstep 1 1 0 = some (2, 2) ∧ pstep 2 2 0 = some (2, 1) ∧
    pstep 2 1 1 = some (1, -1) ∧ pstep 1 (-1) 1 = some (0, -1) := by decide

/-- The move it avoids: from `(1, 1)` the choice `x = 1` merges the records. -/
theorem lemma2_merge : pstep 1 1 1 = some (0, 0) := by decide

/-- Launch upward: two choices `x = 0` send `(d, 1)` to `(d + 1, 1)`. -/
theorem launch_up (d : Nat) : pstep d 1 0 = some (d + 1, 2) ∧ pstep (d + 1) 2 0 = some (d + 1, 1) := by
  simp [pstep]

/-- Launch downward: `x = 0` sends `(d, −1)` to `(d + 1, −1)`. -/
theorem launch_down (d : Nat) : pstep d (-1) 0 = some (d + 1, -1) := by
  simp [pstep]

/-- The descent step of Lemma 2: for odd `c` and `d ≥ 1`, the choice `x = 1` lowers the gap by one and replaces `c`
by `(c − 3^(d−1))/2`. -/
theorem descend (d : Nat) (c : Int) (hd : 1 ≤ d) (hc : c % 2 = 1) :
    pstep d c 1 = some (d - 1, (c - 3 ^ (d - 1)) / 2) := by
  have : (1 + c) % 2 = 0 := by omega
  simp [pstep, this]
  omega

/-- Both inputs odd at `c = 0`: `(d, 0)` with `d > 0` goes to `(d, (1 − 3^d)/2)`. -/
theorem unmerge (d : Nat) : pstep d 0 1 = some (d, (1 - 3 ^ d) / 2) := by
  simp [pstep]

end Collatz
