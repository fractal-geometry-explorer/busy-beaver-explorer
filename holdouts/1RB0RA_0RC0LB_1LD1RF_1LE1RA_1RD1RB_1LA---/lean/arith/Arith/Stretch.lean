import Arith.Read

/-! # A long stretch of even blocks that has caught up with its level

The blocks come in pairs `A n ≈ 3 s 8^n`, `B n ≈ 4 s 8^n`.  Before pair `n` the last block is about `s 8^n / 2`, of size
`y n = y 0 + n log_φ 8`.  A finite list of pieces of `[0, 6)` says at which level and parity the counter is when
`y n mod 6` lies in a piece (`Piece`); one pair leads from piece to piece (`stepOk`, a finite check), and `y n` never falls
between the pieces (`clear_bd`, Baker-Davenport). -/

namespace H97509
open Real

variable {K : Prec}

/-! ### Shifting all levels by 3 -/

theorem pv_add (m z : ℕ) : pv (m + 3*z) = pv m := by unfold pv; congr 1; simp

def sh (K : Prec) (z : ℤ) (i : ℤ × ℤ) : ℤ × ℤ := (i.1 + 3*z*K.D, i.2 + 3*z*K.D)

theorem ups_sh (m p z : ℕ) (i : ℤ × ℤ) :
    ups K (m+3*z) p (sh K z i) = (ups K m p i).map fun u => (u.1 + 3*z, u.2) := by
  unfold ups sh
  have h1 : pv (m + 3*z + 2) = pv (m+2) := by rw [show m+3*z+2 = m+2+3*z by omega, pv_add]
  rw [pv_add, h1]
  push_cast
  have a1 : (i.2 + 3*z*K.D + K.e ≤ (m + 3*z) * K.D) ↔ (i.2 + K.e ≤ m * K.D) := by constructor <;> intro h <;> linarith
  have a2 : ((m + 3*z) * K.D + K.e ≤ i.1 + 3*z*K.D) ↔ (m * K.D + K.e ≤ i.1) := by constructor <;> intro h <;> linarith
  have a3 : (i.2 + 3*z*K.D + K.e ≤ (m + 3*z + 2) * K.D) ↔ (i.2 + K.e ≤ (m+2) * K.D) := by constructor <;> intro h <;> linarith
  have a4 : ((m + 3*z + 2) * K.D + K.e ≤ i.1 + 3*z*K.D) ↔ ((m+2) * K.D + K.e ≤ i.1) := by constructor <;> intro h <;> linarith
  have a5 : (i.2 + 3*z*K.D + K.e ≤ (m + 3*z + 2) * K.D + K.two.1) ↔ (i.2 + K.e ≤ (m+2) * K.D + K.two.1) := by
    constructor <;> intro h <;> linarith
  have a6 : ((m + 3*z + 2) * K.D + K.two.2 + K.e ≤ i.1 + 3*z*K.D) ↔ ((m+2) * K.D + K.two.2 + K.e ≤ i.1) := by
    constructor <;> intro h <;> linarith
  have a7 : (i.2 + 3*z*K.D + K.e ≤ (m + 3*z + 4) * K.D) ↔ (i.2 + K.e ≤ (m+4) * K.D) := by constructor <;> intro h <;> linarith
  simp only [a1, a2, a3, a4, a5, a6, a7]
  split_ifs <;> simp <;> omega

theorem fine_sh (l z : ℕ) (i : ℤ × ℤ) : fine K (l+3*z) (sh K z i) = fine K l i := by
  unfold fine sh
  push_cast
  congr 1
  apply propext
  constructor <;> rintro (h | ⟨h, k⟩ | ⟨u, h, k⟩)
  · left; linarith
  · right; left; constructor <;> linarith
  · right; right; refine ⟨u, ?_, ?_⟩ <;> linarith
  · left; linarith
  · right; left; constructor <;> linarith
  · right; right; refine ⟨u, ?_, ?_⟩ <;> linarith

theorem zeros_sh (n l p q z : ℕ) (i : ℤ × ℤ) :
    zeros K n (l+3*z) p q (sh K z i) = (zeros K n l p q i).map fun u => (u.1 + 3*z, u.2) := by
  induction n generalizing l p q with
  | zero => rfl
  | succ n ih =>
    unfold zeros
    rw [pv_add, fine_sh, show l + 3*z + 1 = l+1+3*z by omega, ih]
    split_ifs <;> simp

theorem rd_sh (m p q z : ℕ) (i k : ℤ × ℤ) :
    rd K (m+3*z) p (sh K z i) q (sh K z k) = (rd K m p i q k).map fun u => (u.1 + 3*z, u.2) := by
  unfold rd
  rw [ups_sh]
  cases ups K m p i with
  | none => rfl
  | some u => simp [zeros_sh]

/-! ### Pairs -/

/-- the first `n` pairs -/
def pref (A B : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => pref A B n ++ [A n, B n]

theorem rd2_sh (m p q z : ℕ) (i k k' : ℤ × ℤ) :
    rd2 K (m+3*z) p (sh K z i) q (sh K z k) (sh K z k') = (rd2 K m p i q k k').map fun u => (u.1 + 3*z, u.2) := by
  unfold rd2
  rw [rd_sh]
  cases rd K m p i q k with
  | none => rfl
  | some u => simp [rd_sh]

theorem rd2_sound (hK : K.Ok) {m p q : ℕ} {i k k' : ℤ × ℤ} {a b b' c : ℕ} (ha : In K i a) (hb : In K k b) (hb' : In K k' b')
    (hm : 2*K.E + 40 ≤ m) (h1 : 1 ≤ c) (h3 : c ≤ 3) (hp : (a+c) % 2 = p) (hq : b % 2 = q) (hq' : b' % 2 = q) {m' p' : ℕ}
    (h : rd2 K m p i q k k' = some (m', p')) (y : List ℕ) :
    ∃ c', Go K.up m (a+c) (b :: b' :: y) m' (b'+c') y ∧ 1 ≤ c' ∧ c' ≤ 3 ∧ (b'+c') % 2 = p' ∧ m < m' := by
  unfold rd2 at h
  split at h
  · cases h
  · rename_i l p1 h0
    obtain ⟨c1, g, r1, r2, r3, r4⟩ := rd_sound hK ha hb hm h1 h3 hp hq h0 (b' :: y)
    obtain ⟨c2, g', s1, s2, s3, s4⟩ := rd_sound hK hb hb' (by omega) r1 r2 r3 hq' h y
    exact ⟨c2, g.trans g', s1, s2, s3, by omega⟩

/-- the state of the counter: level `m`, `x = a + c` with parity `p`, after the block `a` -/
def At (u : Bool) (m0 x0 : ℕ) (l : List ℕ) (a m p : ℕ) : Prop := ∃ c, Go u m0 x0 l m (a+c) [] ∧ 1 ≤ c ∧ c ≤ 3 ∧ (a+c) % 2 = p

theorem At.pair (hK : K.Ok) {m0 x0 : ℕ} {l : List ℕ} {a m p q : ℕ} {i k k' : ℤ × ℤ} {b b' : ℕ} (h : At K.up m0 x0 l a m p)
    (ha : In K i a) (hb : In K k b) (hb' : In K k' b') (hm : 2*K.E + 40 ≤ m) (hq : b % 2 = q) (hq' : b' % 2 = q) {m' p' : ℕ}
    (e : rd2 K m p i q k k' = some (m', p')) : At K.up m0 x0 (l ++ [b, b']) b' m' p' ∧ m < m' := by
  obtain ⟨c, g, h1, h3, hp⟩ := h
  obtain ⟨c', g', r1, r2, r3, r4⟩ := rd2_sound hK ha hb hb' hm h1 h3 hp hq hq' e []
  exact ⟨⟨c', (g.app [b, b']).trans (by simpa using g'), r1, r2, r3⟩, r4⟩

/-! ### Baker-Davenport -/

/-- `t + n ρ - κ` stays `g` away from every integer, for `n ≤ M` -/
theorem bd {t ρ κ g ζ η : ℝ} {q p r : ℤ} {M : ℕ} (hq : 0 < q) (h1 : r + ζ ≤ q * (t - κ)) (h2 : q * (t - κ) ≤ r + 1 - ζ)
    (h3 : |q * ρ - p| ≤ η) (h4 : q * g + M * η < ζ) (n : ℕ) (hn : n ≤ M) (u : ℤ) : g < |t + n * ρ - κ - u| := by
  by_contra hc
  push Not at hc
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
  have a1 : |q * (t + n * ρ - κ - u)| ≤ q * g := by rw [abs_mul, abs_of_pos hq']; gcongr
  have a2 : |n * (q * ρ - p)| ≤ M * η := by
    rw [abs_mul, Nat.abs_cast]; gcongr
  have a3 : (q * (t + n * ρ - κ - u) : ℝ) = q * (t - κ) + n * (q * ρ - p) - ((q * u - n * p : ℤ):ℝ) := by push_cast; ring
  rw [a3] at a1
  obtain ⟨b1, b2⟩ := abs_le.mp a1
  obtain ⟨c1, c2⟩ := abs_le.mp a2
  have d1 : ((r:ℤ):ℝ) < ((q * u - n * p : ℤ):ℝ) := by linarith
  have d2 : ((q * u - n * p : ℤ):ℝ) < ((r+1:ℤ):ℝ) := by push_cast at *; linarith
  have := Int.cast_lt.mp d1; have := Int.cast_lt.mp d2
  omega

#print axioms At.pair
#print axioms bd

end H97509
