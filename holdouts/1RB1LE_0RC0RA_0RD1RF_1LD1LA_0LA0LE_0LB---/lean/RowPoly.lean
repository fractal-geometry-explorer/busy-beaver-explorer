import RowLaw
import RowFast

/-!
# Rows as numbers

`pol xs` is the polynomial of a row as a number, `D c` multiplies by `(1 + x)^c`, and `Cg m` is equality modulo `1 + x^m`.  `Sp` says what
a block of `c` letters does to every row whose polynomial is known modulo `1 + x^m`; `Sp.comb` puts two blocks together.
-/

namespace RowFast

open RowLaw

theorem testBit_pol (r : List Nat) (j : Nat) : (pol r).testBit j = poly r j := by
  induction r with
  | nil => simp [pol, poly]
  | cons a r ih =>
    simp only [pol, poly, Nat.testBit_xor, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    congr 1
    by_cases h : j = size r
    · subst h; simp
    · have h' : ¬ size r = j := fun e => h e.symm
      simp [h, h']

theorem pol_lt (r : List Nat) : pol r < 2 ^ size r :=
  Nat.lt_pow_two_of_testBit _ fun j h => by rw [testBit_pol]; exact poly_high r j h

/-- Multiplication by `(1 + x)^c`. -/
def D : Nat → Nat → Nat
  | 0, P => P
  | c + 1, P => D c (P ^^^ P <<< 1)

theorem shl_xor (a b s : Nat) : (a ^^^ b) <<< s = a <<< s ^^^ b <<< s := Nat.shiftLeft_xor_distrib
theorem shr_xor (a b s : Nat) : (a ^^^ b) >>> s = a >>> s ^^^ b >>> s := Nat.shiftRight_xor_distrib

theorem D_xor (c a b : Nat) : D c (a ^^^ b) = D c a ^^^ D c b := by
  induction c generalizing a b with
  | zero => rfl
  | succ c ih => simp only [D, shl_xor]; rw [← ih]; congr 1; ac_rfl

theorem D_shl (c a s : Nat) : D c (a <<< s) = D c a <<< s := by
  induction c generalizing a with
  | zero => rfl
  | succ c ih => simp only [D]; rw [← ih, shl_xor]; congr 2; simp only [← Nat.shiftLeft_add]; congr 1; omega

theorem D_add (a b P : Nat) : D (a + b) P = D a (D b P) := by
  induction b generalizing P with
  | zero => rfl
  | succ b ih => exact ih _

theorem D_comm (a b P : Nat) : D a (D b P) = D b (D a P) := by rw [← D_add, ← D_add, Nat.add_comm]

theorem D_pow (k P : Nat) : D (2 ^ k) P = P ^^^ P <<< 2 ^ k := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, D_add, ih, ih, shl_xor, ← Nat.shiftLeft_add]
    have e : ∀ a b c : Nat, a ^^^ b ^^^ (b ^^^ c) = a ^^^ c := by
      intro a b c; rw [Nat.xor_assoc, ← Nat.xor_assoc b b, Nat.xor_self, Nat.zero_xor]
    exact e _ _ _

/-- Equal modulo `1 + x^m`. -/
def Cg (m P Q : Nat) : Prop := ∃ K, P ^^^ Q = K ^^^ K <<< m

theorem xor_swap4 (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by ac_rfl
theorem xor_mid (a b c : Nat) : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b b, Nat.xor_self, Nat.zero_xor]

theorem Cg.refl (m P : Nat) : Cg m P P := ⟨0, by simp⟩
theorem Cg.symm {m P Q : Nat} : Cg m P Q → Cg m Q P := fun ⟨K, h⟩ => ⟨K, by rw [Nat.xor_comm]; exact h⟩
theorem Cg.trans {m P Q S : Nat} : Cg m P Q → Cg m Q S → Cg m P S := fun ⟨K, h⟩ ⟨L, k⟩ => ⟨K ^^^ L, by
  rw [← xor_mid P Q S, h, k, shl_xor]; ac_rfl⟩
theorem Cg.xor {m P Q S T : Nat} : Cg m P Q → Cg m S T → Cg m (P ^^^ S) (Q ^^^ T) := fun ⟨K, h⟩ ⟨L, k⟩ => ⟨K ^^^ L, by
  rw [xor_swap4, h, k, shl_xor]; ac_rfl⟩
theorem Cg.shl {m P Q : Nat} (s : Nat) : Cg m P Q → Cg m (P <<< s) (Q <<< s) := fun ⟨K, h⟩ => ⟨K <<< s, by
  rw [← shl_xor, h, shl_xor, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add, Nat.add_comm m s]⟩
theorem Cg.half {m P Q : Nat} : Cg (2 * m) P Q → Cg m P Q := fun ⟨K, h⟩ => ⟨K ^^^ K <<< m, by
  rw [h, shl_xor, xor_mid, ← Nat.shiftLeft_add, Nat.two_mul]⟩
theorem Cg.wrap (m P : Nat) : Cg m (P <<< m) P := ⟨P, Nat.xor_comm _ _⟩
theorem Cg.wraps (m P q : Nat) : Cg m (P <<< (m * q)) P := by
  induction q with
  | zero => exact Cg.refl _ _
  | succ q ih =>
    rw [Nat.mul_succ, Nat.shiftLeft_add]
    exact (Cg.wrap m _).trans ih

theorem low_eq (x m : Nat) : low x m = x % 2 ^ m := by
  rw [low, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
theorem low_lt (x m : Nat) : low x m < 2 ^ m := by rw [low_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos m)
theorem testBit_low (x m j : Nat) : (low x m).testBit j = (decide (j < m) && x.testBit j) := by
  rw [low_eq, Nat.testBit_mod_two_pow]
theorem low_add (x m : Nat) : low x m ^^^ (x >>> m) <<< m = x := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, testBit_low, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : j < m
  · have : ¬ j ≥ m := by omega
    simp [h, this]
  · have h' : j ≥ m := by omega
    simp [h, h']

theorem fold_eq (x m : Nat) : fold x m = low x m ^^^ x >>> m := by
  unfold fold
  split
  · rename_i h
    rw [Nat.one_shiftLeft] at h
    rw [Nat.shiftRight_eq_zero _ _ h, Nat.xor_zero, low_eq, Nat.mod_eq_of_lt h]
  · rfl

theorem low_xor (a b m : Nat) : low (a ^^^ b) m = low a m ^^^ low b m := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [testBit_low, Nat.testBit_xor]; cases decide (j < m) <;> simp

theorem Cg.fold (m x : Nat) : Cg m x (fold x m) := by
  unfold RowFast.fold
  split
  · exact Cg.refl _ _
  · have := (Cg.refl m (low x m)).xor (Cg.wrap m (x >>> m))
    rwa [low_add] at this

theorem xor_lt {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a ^^^ b < 2 ^ k := Nat.xor_lt_two_pow ha hb
theorem shl_lt {a s k l : Nat} (ha : a < 2 ^ k) (h : k + s ≤ l) : a <<< s < 2 ^ l := by
  rw [Nat.shiftLeft_eq]
  calc a * 2 ^ s < 2 ^ k * 2 ^ s := (Nat.mul_lt_mul_right (Nat.two_pow_pos s)).2 ha
    _ = 2 ^ (k + s) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) h
theorem shr_lt {a s k l : Nat} (ha : a < 2 ^ k) (h : k ≤ l + s) : a >>> s < 2 ^ l := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) h)
theorem lt_le {a k l : Nat} (ha : a < 2 ^ k) (h : k ≤ l) : a < 2 ^ l :=
  Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) h)

theorem fold_lt {x m : Nat} (h : x < 2 ^ (2 * m)) : fold x m < 2 ^ m := by
  unfold fold
  split
  · rename_i h; rwa [Nat.one_shiftLeft] at h
  · exact xor_lt (low_lt _ _) (shr_lt h (by omega))

/-- The high bits of `M + x^h M` are those of `M`. -/
theorem half_lt {M h k : Nat} (hh : 0 < h) (b : M ^^^ M <<< h < 2 ^ (h + k)) : M < 2 ^ k := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  obtain ⟨B, hB⟩ : ∃ B, M < 2 ^ B := ⟨M, Nat.lt_two_pow_self⟩
  suffices ∀ n j, k ≤ j → B ≤ j + n → M.testBit j = false from this B j hj (by omega)
  intro n
  induction n with
  | zero => intro j _ h; exact Nat.testBit_lt_two_pow (lt_le hB (by omega))
  | succ n ih =>
    intro j h1 h2
    have e : (M ^^^ M <<< h).testBit (j + h) = false := Nat.testBit_lt_two_pow (lt_le b (by omega))
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, ih (j + h) (by omega) (by omega)] at e
    simpa using e

/-- `(1 + x^h) P` modulo `1 + x^(2h)` gives `P` modulo `1 + x^h`. -/
theorem cancel {h P N : Nat} (hh : 0 < h) (hN : N < 2 ^ (2 * h)) (c : Cg (2 * h) (P ^^^ P <<< h) N) : Cg h P (low N h) := by
  obtain ⟨K, e⟩ := c
  let M := P ^^^ K ^^^ K <<< h
  have hM : N = M ^^^ M <<< h := by
    have : N = (P ^^^ P <<< h) ^^^ (K ^^^ K <<< (2 * h)) := by
      rw [← e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [this, ← xor_mid K (K <<< h) (K <<< (2 * h))]
    simp only [M, shl_xor, ← Nat.shiftLeft_add, Nat.two_mul]; ac_rfl
  have hl : M < 2 ^ h := half_lt hh (by rw [← hM, ← Nat.two_mul]; exact hN)
  have : low N h = M := by
    rw [hM]; apply Nat.eq_of_testBit_eq; intro j
    rw [testBit_low, Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hj : j < h
    · have : ¬ j ≥ h := by omega
      simp [hj, this]
    · simp [hj, Nat.testBit_lt_two_pow (lt_le hl (by omega : h ≤ j))]
  rw [this]
  exact ⟨K, by simp only [M]; rw [Nat.xor_assoc P, ← Nat.xor_assoc P, Nat.xor_self, Nat.zero_xor]⟩

/-! ## Letters -/

/-- The first `c` letters of a number. -/
def lets : Nat → Nat → List Bool
  | 0, _ => []
  | c + 1, x => x.testBit 0 :: lets c (x >>> 1)

theorem lets_congr {c x y : Nat} (h : ∀ j < c, x.testBit j = y.testBit j) : lets c x = lets c y := by
  induction c generalizing x y with
  | zero => rfl
  | succ c ih =>
    simp only [lets]
    rw [h 0 (by omega)]; congr 1
    exact ih fun j hj => by simpa only [Nat.testBit_shiftRight] using h (1 + j) (by omega)

theorem lets_add (a b x : Nat) : lets (a + b) x = lets a x ++ lets b (x >>> a) := by
  induction a generalizing x with
  | zero => simp [lets]
  | succ a ih => rw [Nat.add_right_comm]; simp only [lets, List.cons_append, ih]; rw [← Nat.shiftRight_add, Nat.add_comm 1 a]

theorem lets_low (c x : Nat) : lets c (low x c) = lets c x := lets_congr fun j h => by simp [testBit_low, h]

theorem lets_join {a b x y : Nat} (hx : x < 2 ^ a) : lets (a + b) (x ^^^ y <<< a) = lets a x ++ lets b y := by
  rw [lets_add]; congr 1
  · refine lets_congr fun j h => ?_
    have : ¬ j ≥ a := by omega
    simp [Nat.testBit_shiftLeft, this]
  · congr 1
    rw [shr_xor, Nat.shiftLeft_shiftRight, Nat.shiftRight_eq_zero _ _ hx, Nat.zero_xor]

theorem rows_append (t u : List Bool) (r : List Nat) :
    rows (t ++ u) r = ((rows t r).1 ++ (rows u (rows t r).2).1, (rows u (rows t r).2).2) := by
  induction t generalizing r with
  | nil => rfl
  | cons l t ih => simp only [List.cons_append, rows, ih]

theorem pw_eq (i : Nat) : pw i = 2 ^ i := by
  unfold pw; split
  · simp [pwTab]
  · rfl

theorem mskGet {n i : Nat} (h : i < (Array.ofFn (n := n) fun i => 2 ^ 2 ^ i.val - 1).size) :
    (Array.ofFn (n := n) fun i => 2 ^ 2 ^ i.val - 1)[i] = 2 ^ 2 ^ i - 1 := by rw [Array.getElem_ofFn]

theorem msk_eq (i : Nat) : msk i = 2 ^ 2 ^ i - 1 := by
  unfold msk; split
  · exact mskGet _
  · rfl

theorem and_msk (x i : Nat) : x &&& msk i = low x (2 ^ i) := by rw [msk_eq, low, Nat.one_shiftLeft]

/-! ## Blocks -/

/-- `r` says what `c` letters do. -/
structure Sp (m c Q v inp : Nat) (r : R) : Prop where
  out : r.out < 2 ^ c
  A : r.A < 2 ^ c
  B : r.B < 2 ^ c
  E : r.E ≤ c
  Z : r.Z ≤ c
  run : ∀ xs, Cg m (pol xs) Q → (∃ a b, size xs + m * a = v + m * b) →
    (rows (lets c inp) xs).1 = lets c r.out ∧ size (rows (lets c inp) xs).2 + r.Z = size xs + r.E ∧
    D c (pol (rows (lets c inp) xs).2) = pol xs <<< r.E ^^^ r.A ^^^ r.B <<< size (rows (lets c inp) xs).2

theorem Sp.nil (m Q v inp : Nat) : Sp m 0 Q v inp ⟨0, 0, 0, 0, 0⟩ :=
  ⟨by simp, by simp, by simp, by simp, by simp, fun xs _ _ => ⟨rfl, rfl, by simp [lets, rows, D]⟩⟩

theorem odd_cg (xs : List Nat) : Cg 1 (pol xs) (odd xs).toNat := by
  induction xs with
  | nil => exact Cg.refl _ _
  | cons a xs ih =>
    have h := (Cg.wraps 1 1 (size xs)).xor ih
    rw [Nat.one_mul] at h
    simp only [pol, odd]
    cases ho : odd xs <;> simpa [ho] using h

theorem cg_one {P Q : Nat} (hP : P < 2) (hQ : Q < 2) (h : Cg 1 P Q) : P = Q := by
  obtain ⟨K, e⟩ := h
  have : K < 2 ^ 0 := half_lt (h := 1) (by omega) (by rw [← e]; exact xor_lt (k := 1) hP hQ)
  obtain rfl : K = 0 := by omega
  rcases (by omega : P = 0 ∨ P = 1) with rfl | rfl <;> rcases (by omega : Q = 0 ∨ Q = 1) with rfl | rfl <;> simp at e ⊢

theorem testBit_one_at (b : Bool) (s j : Nat) : (b.toNat <<< s).testBit j = (b && j == s) := by
  cases b
  · simp
  · rw [Bool.toNat_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : j = s
    · subst h; simp
    · have h' : ¬ s = j := fun e => h e.symm
      simp [h, h']

theorem testBit_shl1 (P j : Nat) : (P <<< 1).testBit j = mulx P.testBit j := by
  cases j <;> simp [mulx, Nat.testBit_shiftLeft]

/-- `RowLaw.law` for numbers. -/
theorem law_pol (l : Bool) (xs : List Nat) : D 1 (pol (row l xs).2) =
    pol xs <<< (!(row l xs).1).toNat ^^^ (!(row l xs).1).toNat ^^^ (!l).toNat <<< size (row l xs).2 := by
  apply Nat.eq_of_testBit_eq; intro j
  have t0 := testBit_one_at (!(row l xs).1) 0 j
  rw [Nat.shiftLeft_zero] at t0
  have hp : ∀ r, (pol r).testBit = poly r := fun r => funext (testBit_pol r)
  have hs : (pol xs <<< (!(row l xs).1).toNat).testBit j = shift (!(row l xs).1) (poly xs) j := by
    cases (row l xs).1
    · exact (testBit_shl1 _ _).trans (by rw [hp]; rfl)
    · simp [shift, testBit_pol]
  simp only [D, Nat.testBit_xor, t0, testBit_one_at, testBit_shl1, hp, hs, law]

/-- **One letter.** -/
theorem one_ok {c Q v inp : Nat} (hc : c ≤ 1) (hQ : Q < 2) : Sp 1 c Q v inp (one c Q v inp) := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact Sp.nil 1 Q v inp
  have hl : inp % 2 < 2 := Nat.mod_lt _ (by omega)
  have ho : ((inp % 2) ^^^ Q) < 2 ^ 1 := xor_lt (k := 1) hl hQ
  refine ⟨ho, ?_, ?_, ?_, ?_, fun xs cg _ => ?_⟩
  · simp only [one]; simp; omega
  · simp only [one]; simp <;> omega
  · simp only [one]; simp
  · simp only [one]; simp
  have q : (odd xs).toNat = Q := cg_one (by cases odd xs <;> simp) hQ ((odd_cg xs).symm.trans cg)
  have hs := size_eq (inp.testBit 0) xs
  have hl := law_pol (inp.testBit 0) xs
  have oe := out_eq (inp.testBit 0) xs
  have h0 : inp.testBit 0 = decide (inp % 2 = 1) := by simp [Nat.testBit_zero]
  subst q
  simp only [lets, rows, one]
  revert hs hl oe
  rw [h0]
  generalize row (decide (inp % 2 = 1)) xs = p
  obtain ⟨o, x⟩ := p
  intro hs hl oe
  simp only at hs hl oe ⊢
  subst oe
  rcases (by omega : inp % 2 = 0 ∨ inp % 2 = 1) with e | e <;> rw [e] at hs hl ⊢ <;> cases hox : odd xs <;>
    rw [hox] at hs hl <;> simp at hs hl ⊢ <;> exact ⟨by omega, hl⟩

/-- **Two blocks.** -/
theorem Sp.comb {k c Q v inp v1 N : Nat} {r1 r2 r : R} (hc : 2 ^ k ≤ c)
    (s1 : Sp (2 ^ k) (2 ^ k) (fold Q (2 ^ k)) v (low inp (2 ^ k)) r1)
    (hv : ∃ a b, v1 + r1.Z + 2 * 2 ^ k * a = v + r1.E + 2 * 2 ^ k * b)
    (hN : N < 2 ^ (2 * 2 ^ k)) (cN : Cg (2 * 2 ^ k) (Q <<< r1.E ^^^ r1.A ^^^ r1.B <<< v1) N)
    (s2 : Sp (2 ^ k) (c - 2 ^ k) (low N (2 ^ k)) v1 (inp >>> 2 ^ k) r2)
    (ho : r.out = r1.out ^^^ r2.out <<< 2 ^ k) (hA : r.A = r1.A <<< r2.E ^^^ r2.A ^^^ r2.A <<< 2 ^ k)
    (hB : r.B = r1.B <<< r2.Z ^^^ r2.B ^^^ r2.B <<< 2 ^ k) (hE : r.E = r1.E + r2.E) (hZ : r.Z = r1.Z + r2.Z) :
    Sp (2 * 2 ^ k) c Q v inp r := by
  have hp := Nat.two_pow_pos k
  generalize hh : 2 ^ k = h at *
  obtain ⟨d, rfl⟩ : ∃ d, c = h + d := ⟨c - h, by omega⟩
  rw [show h + d - h = d by omega] at s2
  have hrE := s2.E; have hrZ := s2.Z; have hrE1 := s1.E; have hrZ1 := s1.Z
  refine ⟨?_, ?_, ?_, by omega, by omega, ?_⟩
  · rw [ho]; exact xor_lt (lt_le s1.out (by omega)) (shl_lt s2.out (by omega))
  · rw [hA]; exact xor_lt (xor_lt (shl_lt s1.A (by omega)) (lt_le s2.A (by omega))) (shl_lt s2.A (by omega))
  · rw [hB]; exact xor_lt (xor_lt (shl_lt s1.B (by omega)) (lt_le s2.B (by omega))) (shl_lt s2.B (by omega))
  · intro xs cg sz
    have c1 := cg.half.trans (Cg.fold h Q)
    obtain ⟨a, b, sz⟩ := sz
    have a1 := s1.run xs c1 ⟨2 * a, 2 * b, by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm h 2]; exact sz⟩
    rw [lets_low] at a1
    rw [lets_add, rows_append]
    generalize hr1 : rows (lets h inp) xs = p1 at a1
    obtain ⟨o1, x1⟩ := p1
    simp only at a1 ⊢
    obtain ⟨e1, n1, d1⟩ := a1
    obtain ⟨a', b', hv⟩ := hv
    have szv : ∃ a b, size x1 + 2 * h * a = v1 + 2 * h * b := by
      refine ⟨a + b', b + a', ?_⟩
      simp only [Nat.mul_add]; omega
    have k1 : D h (pol x1) = pol x1 ^^^ pol x1 <<< h := by rw [← hh]; exact D_pow k _
    have bb : Cg (2 * h) (r1.B <<< size x1) (r1.B <<< v1) := by
      obtain ⟨a, b, e⟩ := szv
      have u1 := Cg.wraps (2 * h) (r1.B <<< size x1) a
      have u2 := Cg.wraps (2 * h) (r1.B <<< v1) b
      rw [← Nat.shiftLeft_add, e, Nat.shiftLeft_add] at u1
      exact u1.symm.trans u2
    have c2 : Cg h (pol x1) (low N h) := by
      refine cancel hp hN ?_
      rw [← k1, d1]
      exact (((cg.shl _).xor (Cg.refl _ _)).xor bb).trans cN
    obtain ⟨a, b, szv⟩ := szv
    have a2 := s2.run x1 c2 ⟨2 * a, 2 * b, by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm h 2]; exact szv⟩
    generalize rows (lets d (inp >>> h)) x1 = p2 at a2
    obtain ⟨o2, x2⟩ := p2
    simp only at a2 ⊢
    obtain ⟨e2, n2, d2⟩ := a2
    refine ⟨?_, by omega, ?_⟩
    · rw [e1, e2, ho, lets_join s1.out]
    · have kk : ∀ x, D h x = x ^^^ x <<< h := fun x => by rw [← hh]; exact D_pow k x
      have sh : size x1 + r2.E = r2.Z + size x2 := by omega
      rw [D_add, d2, D_xor, D_xor, D_shl, D_shl, d1, kk, kk, hA, hB, hE]
      simp only [shl_xor, ← Nat.shiftLeft_add]
      rw [sh, Nat.add_comm h (size x2)]
      ac_rfl

/-! ## Many letters -/

theorem two_pow_succ' (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]

theorem Sp.weak {m c Q v inp : Nat} {r : R} (s : Sp m c (fold Q m) v inp r) :
    Sp (2 * m) c Q v inp r :=
  ⟨s.out, s.A, s.B, s.E, s.Z, fun xs cg ⟨a, b, sz⟩ => s.run xs (cg.half.trans (Cg.fold m Q)) ⟨2 * a, 2 * b, by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm m 2]; exact sz⟩⟩

theorem low_fold {t h : Nat} : low (t ^^^ t >>> (2 * h)) h = low (fold t (2 * h)) h := by
  rw [fold_eq, low_xor, low_xor]
  congr 1
  apply Nat.eq_of_testBit_eq; intro j
  simp only [testBit_low]
  by_cases hj : j < h
  · have : j < 2 * h := by omega
    simp [hj, this]
  · simp [hj]

/-- `big` does what it says if its base does. -/
theorem big_ok {base : Nat → Nat → Nat → Nat → R} {i : Nat}
    (hb : ∀ c Q v inp, c ≤ 2 ^ i → Q < 2 ^ 2 ^ i → inp < 2 ^ c → Sp (2 ^ i) c Q v inp (base c Q v inp)) (k : Nat) :
    ∀ c Q v inp, c ≤ 2 ^ (i + k) → Q < 2 ^ 2 ^ (i + k) → inp < 2 ^ c →
      Sp (2 ^ (i + k)) c Q v inp (big base i k (2 ^ (i + k)) c Q v inp) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    intro c Q v inp hc hQ hi
    rw [← Nat.add_assoc, two_pow_succ'] at hc hQ ⊢
    have e : (2 * 2 ^ (i + k)) >>> 1 = 2 ^ (i + k) := by rw [Nat.shiftRight_eq_div_pow]; omega
    unfold big
    simp only [e, and_msk, ← fold_eq, low_fold]
    have hq := fold_lt hQ
    have hp := Nat.two_pow_pos (i + k)
    split
    · rename_i h; exact (ih c _ v inp h hq hi).weak
    · rename_i h
      have s1 := ih (2 ^ (i + k)) _ v (low inp (2 ^ (i + k))) (Nat.le_refl _) hq (low_lt _ _)
      generalize big base i k (2 ^ (i + k)) (2 ^ (i + k)) (fold Q (2 ^ (i + k))) v (low inp (2 ^ (i + k))) = r1 at s1
      have hZ := s1.Z
      have hE := s1.E
      refine Sp.comb (by omega) s1 (v1 := v + r1.E + 2 * 2 ^ (i + k) - r1.Z) ⟨0, 1, by omega⟩ (N := _) ?_ ?_
        (ih (c - 2 ^ (i + k)) _ _ _ (by omega) (low_lt _ _) (shr_lt hi (by omega))) rfl rfl rfl rfl rfl
      · refine fold_lt (xor_lt (xor_lt (shl_lt hQ (by omega)) (lt_le s1.A (by omega))) (shl_lt s1.B ?_))
        have := Nat.mod_lt (v + r1.E + 2 * 2 ^ (i + k) - r1.Z) (by omega : 0 < 2 * 2 ^ (i + k))
        omega
      · refine Cg.trans ((Cg.refl _ _).xor ?_) (Cg.fold _ _)
        generalize v + r1.E + 2 * 2 ^ (i + k) - r1.Z = w
        have u := Cg.wraps (2 * 2 ^ (i + k)) (r1.B <<< (w % (2 * 2 ^ (i + k)))) (w / (2 * 2 ^ (i + k)))
        rwa [← Nat.shiftLeft_add, Nat.mod_add_div] at u

theorem Cg.down {i : Nat} (j : Nat) {P Q : Nat} : Cg (2 ^ (i + j)) P Q → Cg (2 ^ i) P Q := by
  induction j with
  | zero => exact id
  | succ j ih => intro h; exact ih (Cg.half (by rwa [← Nat.add_assoc, two_pow_succ'] at h))

theorem folds_ok (j i P : Nat) (h : P < 2 ^ 2 ^ (i + j)) : Cg (2 ^ i) P (folds j i P) ∧ folds j i P < 2 ^ 2 ^ i := by
  induction j generalizing P with
  | zero => exact ⟨Cg.refl _ _, h⟩
  | succ j ih =>
    have h' := fold_lt (x := P) (m := 2 ^ (i + j)) (by rwa [← Nat.add_assoc, two_pow_succ'] at h)
    simp only [folds, and_msk, pw_eq, ← fold_eq]
    exact ⟨((Cg.fold _ _).down j).trans (ih _ h').1, (ih _ h').2⟩

theorem lg_ok (n i : Nat) : n < 2 ^ (i + lg n i) := by
  unfold lg
  simp only
  have : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  split
  · exact lt_le this (by omega)
  · exact lt_le this (by omega)

theorem undo_ok (j m X : Nat) (h : X < 2 ^ (m * 2 ^ j)) : undo j m (X ^^^ X >>> m) = X := by
  induction j generalizing m with
  | zero => simp only [undo]; rw [Nat.shiftRight_eq_zero X m (by simpa using h), Nat.xor_zero]
  | succ j ih =>
    simp only [undo]
    rw [shr_xor, xor_mid, ← Nat.shiftRight_add, ← Nat.two_mul]
    exact ih (2 * m) (by rwa [two_pow_succ', ← Nat.mul_assoc, Nat.mul_comm m 2] at h)

theorem D_lt (c : Nat) {X n : Nat} (h : X < 2 ^ n) : D c X < 2 ^ (n + c) := by
  induction c generalizing X n with
  | zero => exact h
  | succ c ih =>
    have := ih (n := n + 1) (xor_lt (lt_le h (by omega)) (shl_lt (s := 1) h (by omega)))
    rwa [Nat.add_right_comm] at this

theorem divs_ok (n c X i : Nat) (h : X < 2 ^ n) : divs n i c (D (c % 2 ^ i) X) = X := by
  induction i with
  | zero => simp [divs, Nat.mod_one, D]
  | succ i ih =>
    simp only [divs, pw_eq]
    have hb' : ((c >>> i) % 2 = 1) = (c.testBit i = true) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
    simp only [hb']
    have hm : c % 2 ^ (i + 1) = (c.testBit i).toNat * 2 ^ i + c % 2 ^ i := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases (by omega : c / 2 ^ i % 2 = 0 ∨ c / 2 ^ i % 2 = 1) with e | e <;> rw [e] <;> simp [Nat.add_comm]
    split
    · rename_i hb
      rw [hm, hb, Bool.toNat_true, Nat.one_mul, D_add, D_pow]
      have hd := D_lt (c % 2 ^ i) h
      have hr : c % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
      have : (D (c % 2 ^ i) X ^^^ D (c % 2 ^ i) X <<< 2 ^ i) >>> 2 ^ i = D (c % 2 ^ i) X ^^^ D (c % 2 ^ i) X >>> 2 ^ i := by
        rw [shr_xor, Nat.shiftLeft_shiftRight, Nat.xor_comm]
      rw [this, undo_ok _ _ _ (lt_le hd ?_), ih]
      have := lg_ok (n + 2 ^ i) i
      rw [Nat.pow_add] at this
      omega
    · rename_i hb
      rw [hm, Bool.eq_false_iff.2 hb]; simpa using ih

/-! ## Rows -/

/-- `r` stands for the row `xs`. -/
def Rep (xs : List Nat) (r : Row) : Prop := size xs = r.n ∧ pol xs = r.P

/-- `f` reads the letters `t` from `r`. -/
def Reads (r : Row) (len inp : Nat) (a : Nat × Row) : Prop :=
  ∀ xs, Rep xs r → a.1 < 2 ^ len ∧ (rows (lets len inp) xs).1 = lets len a.1 ∧ Rep (rows (lets len inp) xs).2 a.2

theorem block_ok' {c inp : Nat} {r : Row} {i : Nat} {q : R}
    (hq : Sp (2 ^ i) c (folds (lg r.n i) i r.P) r.n inp q) : Reads r c inp
      (q.out, ⟨r.n + q.E - q.Z, divs (r.n + q.E - q.Z) (c.log2 + 1) c ((r.P <<< q.E) ^^^ q.A ^^^ (q.B <<< (r.n + q.E - q.Z)))⟩) := by
  intro xs ⟨h1, h2⟩
  have hP : r.P < 2 ^ 2 ^ (i + lg r.n i) := by
    rw [← h2]; exact lt_le (pol_lt xs) (by rw [h1]; exact Nat.le_of_lt (lg_ok _ _))
  have a := hq.run xs (by rw [h2]; exact (folds_ok _ _ _ hP).1) ⟨0, 0, by rw [h1]⟩
  obtain ⟨a1, a2, a3⟩ := a
  have hs : size (rows (lets c inp) xs).2 = r.n + q.E - q.Z := by omega
  refine ⟨hq.out, a1, hs, ?_⟩
  simp only
  rw [hs, h2] at a3
  rw [← a3]
  have hc : c % 2 ^ (c.log2 + 1) = c := Nat.mod_eq_of_lt Nat.lt_log2_self
  have := divs_ok (r.n + q.E - q.Z) c (pol (rows (lets c inp) xs).2) (c.log2 + 1) (by rw [← hs]; exact pol_lt _)
  rw [hc] at this
  exact this.symm

theorem Reads.seq {r : Row} {h d inp : Nat} {a b : Nat × Row} (h1 : Reads r h (low inp h) a) (h2 : Reads a.2 d (inp >>> h) b) :
    Reads r (h + d) inp (a.1 ^^^ b.1 <<< h, b.2) := by
  intro xs hx
  obtain ⟨a0, a1, a2⟩ := h1 xs hx
  obtain ⟨b0, b1, b2⟩ := h2 _ a2
  rw [lets_low] at a1 b1 b2
  rw [lets_add, rows_append]
  exact ⟨xor_lt (lt_le a0 (by omega)) (shl_lt b0 (by omega)), by simp only [a1, b1]; rw [lets_join a0], b2⟩

end RowFast
