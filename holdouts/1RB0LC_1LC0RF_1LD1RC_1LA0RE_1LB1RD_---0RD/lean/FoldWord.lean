import Fold

/-!
# Words of letters for the fast run

The numbers of `Fold.lean` as lists of letters, chunks of `2^j` letters as binary trees, and the facts about running XORs
that the doubling needs.  With all halves of the chunks in one list, two passes over it are one pass over the chunks
(`scan_scan`), and the sum of the halves after the first pass is the sum of the second halves (`fd_scan`).  So a middle part
of any length can be replaced by the sum of its chunks.
-/

namespace H174142
namespace Fold
open TM

/-! ## Words as lists of letters -/

def bits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => x.testBit 0 :: bits n (x >>> 1)

def W.den (w : W) : List Bool := bits w.n w.x

theorem bits_length : ∀ n x, (bits n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp only [bits, List.length_cons, bits_length n]

theorem bits_congr : ∀ {n x y : Nat}, (∀ i, i < n → x.testBit i = y.testBit i) → bits n x = bits n y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    simp only [bits]
    rw [h 0 (by omega), bits_congr (n := n) (x := x >>> 1) (y := y >>> 1)]
    intro i hi
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]; exact h _ (by omega)

theorem bits_get : ∀ {n x i : Nat}, i < n → (bits n x)[i]? = some (x.testBit i)
  | 0, _, _, h => by omega
  | n + 1, x, 0, _ => rfl
  | n + 1, x, i + 1, h => by
    simp only [bits, List.getElem?_cons_succ]
    rw [bits_get (by omega), Nat.testBit_shiftRight, Nat.add_comm]

theorem bits_add : ∀ n m x, bits (n + m) x = bits n x ++ bits m (x >>> n)
  | 0, m, x => by simp [bits]
  | n + 1, m, x => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [bits, bits_add n m, List.cons_append]
    rw [← Nat.shiftRight_add, Nat.add_comm 1 n]

theorem bits_mod {n m x : Nat} (h : n ≤ m) : bits n (x % 2 ^ m) = bits n x :=
  bits_congr fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [show i < m by omega]

theorem den_cat (a b : W) : (a.cat b).den = a.den ++ b.den := by
  simp only [W.den, W.cat, bits_add]
  congr 1
  · refine bits_congr fun i hi => ?_
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [hi, Nat.not_le.2 hi]
  · refine bits_congr fun i _ => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    simp [Nat.not_lt.2 (Nat.le_add_right a.n i)]

theorem den_take {a : W} {k : Nat} (h : k ≤ a.n) : (a.take k).den = a.den.take k := by
  obtain ⟨n, x⟩ := a
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by simp only at h; omega⟩
  simp only [W.den, W.take, bits_add, bits_mod (Nat.le_refl k)]
  rw [List.take_left' (bits_length _ _)]

theorem den_drop {a : W} {k : Nat} (h : k ≤ a.n) : (a.drop k).den = a.den.drop k := by
  obtain ⟨n, x⟩ := a
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by simp only at h; omega⟩
  simp only [W.den, W.drop, bits_add]
  rw [List.drop_left' (bits_length _ _)]; congr 1; omega

theorem den_split {a : W} {k : Nat} (h : k ≤ a.n) : a.den = (a.take k).den ++ (a.drop k).den := by
  rw [den_take h, den_drop h, List.take_append_drop]

theorem den_length (a : W) : a.den.length = a.n := bits_length _ _

/-! ## Chunks of `2^j` letters, as binary trees -/

def Wd : Nat → Type
  | 0 => Bool
  | j + 1 => Wd j × Wd j

def xr : (j : Nat) → Wd j → Wd j → Wd j
  | 0, a, b => (Bool.xor a b : Bool)
  | j + 1, a, b => (xr j a.1 b.1, xr j a.2 b.2)

def zr : (j : Nat) → Wd j
  | 0 => false
  | j + 1 => (zr j, zr j)

def fl : (j : Nat) → Wd j → List Bool
  | 0, a => [a]
  | j + 1, a => fl j a.1 ++ fl j a.2

def dec : (j : Nat) → Nat → Wd j
  | 0, x => x.testBit 0
  | j + 1, x => (dec j x, dec j (x >>> 2 ^ j))

theorem xr_comm : ∀ (j) (a b : Wd j), xr j a b = xr j b a
  | 0, a, b => Bool.xor_comm a b
  | j + 1, _, _ => Prod.ext (xr_comm j _ _) (xr_comm j _ _)

theorem xr_assoc : ∀ (j) (a b c : Wd j), xr j (xr j a b) c = xr j a (xr j b c)
  | 0, a, b, c => Bool.xor_assoc a b c
  | j + 1, _, _, _ => Prod.ext (xr_assoc j _ _ _) (xr_assoc j _ _ _)

theorem xr_self : ∀ (j) (a : Wd j), xr j a a = zr j
  | 0, a => Bool.xor_self a
  | j + 1, _ => Prod.ext (xr_self j _) (xr_self j _)

theorem xr_zero : ∀ (j) (a : Wd j), xr j a (zr j) = a
  | 0, a => Bool.xor_false a
  | j + 1, _ => Prod.ext (xr_zero j _) (xr_zero j _)

instance (j : Nat) : Std.Commutative (xr j) := ⟨xr_comm j⟩
instance (j : Nat) : Std.Associative (xr j) := ⟨xr_assoc j⟩

theorem zero_xr (j : Nat) (a : Wd j) : xr j (zr j) a = a := by rw [xr_comm, xr_zero]

theorem xr_cancel (j : Nat) (a b : Wd j) : xr j a (xr j a b) = b := by rw [← xr_assoc, xr_self, zero_xr]

theorem fl_length : ∀ (j) (a : Wd j), (fl j a).length = 2 ^ j
  | 0, _ => rfl
  | j + 1, a => by simp only [fl, List.length_append, fl_length j]; rw [Nat.pow_succ]; omega

theorem fl_inj : ∀ (j) {a b : Wd j}, fl j a = fl j b → a = b
  | 0, a, b, h => (List.cons.inj h).1
  | j + 1, a, b, h => by
    simp only [fl] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [fl_length, fl_length])
    exact Prod.ext (fl_inj j h1) (fl_inj j h2)

theorem fl_dec : ∀ j x, fl j (dec j x) = bits (2 ^ j) x
  | 0, x => rfl
  | j + 1, x => by rw [Nat.pow_succ, Nat.mul_two, bits_add]; simp only [fl, dec, fl_dec j]

theorem dec_of_bits {j x : Nat} {a : Wd j} (h : bits (2 ^ j) x = fl j a) : dec j x = a :=
  fl_inj j (by rw [fl_dec, h])

theorem dec_mod (j x : Nat) : dec j (x % 2 ^ 2 ^ j) = dec j x :=
  dec_of_bits (by rw [bits_mod (Nat.le_refl _), fl_dec])

theorem dec_xor : ∀ j x y, dec j (x ^^^ y) = xr j (dec j x) (dec j y)
  | 0, x, y => Nat.testBit_xor ..
  | j + 1, x, y => by
    simp only [dec, xr]
    rw [Nat.shiftRight_xor_distrib, dec_xor j, dec_xor j]

def fls (j : Nat) (C : List (Wd j)) : List Bool := C.flatMap (fl j)

theorem fls_append (j : Nat) (C D : List (Wd j)) : fls j (C ++ D) = fls j C ++ fls j D := List.flatMap_append

theorem fls_length (j : Nat) : ∀ C : List (Wd j), (fls j C).length = C.length * 2 ^ j
  | [] => by simp [fls]
  | c :: C => by
    have h := fls_length j C
    simp only [fls, List.flatMap_cons, List.length_append, fl_length, List.length_cons] at *
    rw [h, Nat.add_mul]; omega

def scan (j : Nat) : Wd j → List (Wd j) → List (Wd j)
  | _, [] => []
  | p, c :: C => xr j p c :: scan j (xr j p c) C

/-- The sum of all chunks, and `a`. -/
def fd (j : Nat) : Wd j → List (Wd j) → Wd j
  | a, [] => a
  | a, c :: C => fd j (xr j a c) C

theorem fd_append (j : Nat) : ∀ (C D : List (Wd j)) (a : Wd j), fd j a (C ++ D) = fd j (fd j a C) D
  | [], _, _ => rfl
  | _ :: C, D, _ => fd_append j C D _

theorem fd_acc (j : Nat) : ∀ (C : List (Wd j)) (a b : Wd j), fd j (xr j a b) C = xr j a (fd j b C)
  | [], _, _ => rfl
  | c :: C, a, b => by simp only [fd]; rw [xr_assoc, fd_acc j C]

theorem fd_eq (j : Nat) (C : List (Wd j)) (a : Wd j) : fd j a C = xr j a (fd j (zr j) C) := by
  rw [← fd_acc, xr_zero]

theorem scan_append (j : Nat) : ∀ (C D : List (Wd j)) (p : Wd j), scan j p (C ++ D) = scan j p C ++ scan j (fd j p C) D
  | [], _, _ => rfl
  | c :: C, D, p => by simp only [List.cons_append, scan, fd, scan_append j C D]

theorem scan_length (j : Nat) : ∀ (C : List (Wd j)) (p : Wd j), (scan j p C).length = C.length
  | [], _ => rfl
  | c :: C, p => by simp only [scan, List.length_cons, scan_length j C]

/-- Every chunk cut into its two halves. -/
def hv (j : Nat) : List (Wd (j + 1)) → List (Wd j)
  | [] => []
  | c :: C => c.1 :: c.2 :: hv j C

theorem fls_hv (j : Nat) : ∀ C : List (Wd (j + 1)), fls j (hv j C) = fls (j + 1) C
  | [] => rfl
  | c :: C => by
    have h := fls_hv j C
    simp only [fls, hv, List.flatMap_cons, fl, List.append_assoc] at *; rw [h]

theorem hv_length (j : Nat) : ∀ C : List (Wd (j + 1)), (hv j C).length = 2 * C.length
  | [] => rfl
  | c :: C => by simp only [hv, List.length_cons, hv_length j C]; omega

theorem fd_hv (j : Nat) : ∀ (C : List (Wd (j + 1))) (a : Wd (j + 1)),
    fd j (xr j a.1 a.2) (hv j C) = xr j (fd (j + 1) a C).1 (fd (j + 1) a C).2
  | [], _ => rfl
  | c :: C, a => by
    simp only [hv, fd]
    rw [← fd_hv j C]
    simp only [xr]
    congr 1; ac_rfl

/-- Two passes over half chunks are one pass over chunks. -/
theorem scan_scan (j : Nat) : ∀ (C : List (Wd (j + 1))) (p q : Wd j),
    scan j q (scan j p (hv j C)) = hv j (scan (j + 1) (xr j q p, q) C)
  | [], _, _ => rfl
  | c :: C, p, q => by
    simp only [hv, scan]
    rw [scan_scan j C]
    have e1 : xr j q (xr j p c.1) = xr j (xr j q p) c.1 := (xr_assoc ..).symm
    have e2 : xr j (xr j q (xr j p c.1)) (xr j (xr j p c.1) c.2) = xr j q c.2 := by
      rw [xr_assoc (a := q), xr_cancel]
    rw [e2, e1]
    have e3 : xr j (xr j q c.2) (xr j (xr j p c.1) c.2) = xr j (xr j q p) c.1 := by
      have : xr j (xr j q c.2) (xr j (xr j p c.1) c.2) = xr j (xr j c.2 c.2) (xr j (xr j q p) c.1) := by ac_rfl
      rw [this, xr_self, zero_xr]
    rw [e3]; rfl

/-- After one pass over half chunks the sum is the sum of the second halves. -/
theorem fd_scan (j : Nat) : ∀ (C : List (Wd (j + 1))) (p : Wd j) (a : Wd (j + 1)),
    fd j a.2 (scan j p (hv j C)) = (fd (j + 1) a C).2
  | [], _, _ => rfl
  | c :: C, p, a => by
    simp only [hv, scan, fd]
    rw [← fd_scan j C (xr j (xr j p c.1) c.2)]
    congr 1
    show _ = xr j a.2 c.2
    rw [xr_assoc, xr_cancel]

/-! ## The chunks of a number -/

def chunks (j : Nat) : Nat → Nat → List (Wd j)
  | 0, _ => []
  | r + 1, x => dec j x :: chunks j r (x >>> 2 ^ j)

theorem chunks_length (j : Nat) : ∀ r x, (chunks j r x).length = r
  | 0, _ => rfl
  | r + 1, x => by simp only [chunks, List.length_cons, chunks_length j r]

theorem fls_chunks (j : Nat) : ∀ r x, fls j (chunks j r x) = bits (r * 2 ^ j) x
  | 0, x => by simp [chunks, fls, bits]
  | r + 1, x => by
    rw [show (r + 1) * 2 ^ j = 2 ^ j + r * 2 ^ j by rw [Nat.succ_mul, Nat.add_comm], bits_add, ← fls_chunks j r]
    simp only [chunks, fls, List.flatMap_cons, fl_dec]

theorem fls_inj (j : Nat) : ∀ {C D : List (Wd j)}, C.length = D.length → fls j C = fls j D → C = D
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | c :: C, d :: D, h, e => by
    simp only [fls, List.flatMap_cons] at e
    obtain ⟨h1, h2⟩ := List.append_inj e (by rw [fl_length, fl_length])
    rw [fl_inj j h1, fls_inj j (by simpa using h) h2]

theorem fold_ok (j : Nat) : ∀ r x a, dec j (foldW (2 ^ j) r x a) = fd j (dec j a) (chunks j r x)
  | 0, _, _ => rfl
  | r + 1, x, a => by simp only [foldW, chunks, fd]; rw [fold_ok j r, dec_xor, dec_mod]

theorem scan_ok (j : Nat) : ∀ r x p, (scanW (2 ^ j) r x p).den = fls j (scan j (dec j p) (chunks j r x))
  | 0, _, _ => rfl
  | r + 1, x, p => by
    simp only [scanW, chunks, scan]
    rw [den_cat, scan_ok j r]
    have h : dec j (p ^^^ x % 2 ^ 2 ^ j) = xr j (dec j p) (dec j x) := by rw [dec_xor, dec_mod]
    simp only [W.den, fls, List.flatMap_cons]
    rw [← fl_dec, h]

theorem scanW_n (h : Nat) : ∀ r x p, (scanW h r x p).n = r * h
  | 0, _, _ => by simp [scanW]
  | r + 1, x, p => by simp only [scanW, W.cat, scanW_n h r]; rw [Nat.succ_mul]; omega

/-! ## Running parities, bit by bit -/

/-- The word after a pass that starts in state `s`. -/
def sc : Bool → List Bool → List Bool
  | _, [] => []
  | s, b :: w => xor s b :: sc (xor s b) w

/-- The state after the pass. -/
def pa : Bool → List Bool → Bool
  | s, [] => s
  | s, b :: w => pa (xor s b) w

theorem sc_append : ∀ (v w : List Bool) (s : Bool), sc s (v ++ w) = sc s v ++ sc (pa s v) w
  | [], _, _ => rfl
  | b :: v, w, s => by simp only [List.cons_append, sc, pa, sc_append v w]

theorem pa_append : ∀ (v w : List Bool) (s : Bool), pa s (v ++ w) = pa (pa s v) w
  | [], _, _ => rfl
  | _ :: v, w, _ => pa_append v w _

theorem sc_length : ∀ (w : List Bool) (s : Bool), (sc s w).length = w.length
  | [], _ => rfl
  | b :: w, s => by simp only [sc, List.length_cons, sc_length w]

theorem sc_eq : ∀ (C : List (Wd 0)) (s : Bool), fls 0 (scan 0 s C) = sc s (fls 0 C)
  | [], _ => rfl
  | c :: C, s => by
    have h := sc_eq C (xor s c)
    simp only [fls, scan, List.flatMap_cons, fl] at *
    exact congrArg _ h

theorem pa_eq : ∀ (C : List (Wd 0)) (s : Bool), fd 0 s C = pa s (fls 0 C)
  | [], _ => rfl
  | c :: C, s => by
    have h := pa_eq C (xor s c)
    simp only [fls, fd, List.flatMap_cons, fl] at *
    exact h

theorem pa_get : ∀ (w : List Bool) (s : Bool), w ≠ [] → (sc s w)[w.length - 1]? = some (pa s w)
  | [], _, h => absurd rfl h
  | [b], s, _ => rfl
  | b :: c :: w, s, _ => by
    have h := pa_get (c :: w) (xor s b) (by simp)
    simpa [sc, pa] using h

theorem dbl_comm : ∀ f s t x, dbl f s (x ^^^ x <<< t) = dbl f s x ^^^ dbl f s x <<< t
  | 0, _, _, _ => rfl
  | f + 1, s, t, x => by
    simp only [dbl]
    rw [← dbl_comm f]
    congr 1
    rw [Nat.shiftLeft_xor_distrib, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, ← Nat.shiftLeft_add,
      Nat.add_comm s t]
    ac_rfl

theorem dbl_inv : ∀ f s x, dbl f s x ^^^ dbl f s x <<< s = x ^^^ x <<< (2 ^ f * s)
  | 0, s, x => by simp [dbl]
  | f + 1, s, x => by
    simp only [dbl]
    have h := dbl_inv f (2 * s) x
    rw [dbl_comm f, show 2 ^ (f + 1) * s = 2 ^ f * (2 * s) by rw [Nat.pow_succ, Nat.mul_assoc], ← h]
    generalize dbl f (2 * s) x = y
    rw [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, ← Nat.two_mul]
    have : y ^^^ y <<< s ^^^ (y <<< s ^^^ y <<< (2 * s)) = y ^^^ (y <<< s ^^^ y <<< s) ^^^ y <<< (2 * s) := by ac_rfl
    rw [this, Nat.xor_self, Nat.xor_zero]

theorem sc_bits : ∀ (n x y : Nat) (s : Bool), (0 < n → y.testBit 0 = xor s (x.testBit 0)) →
    (∀ i, i + 1 < n → y.testBit (i + 1) = xor (y.testBit i) (x.testBit (i + 1))) → bits n y = sc s (bits n x)
  | 0, _, _, _, _, _ => rfl
  | n + 1, x, y, s, h0, h => by
    have e := h0 (by omega)
    simp only [bits, sc]
    rw [e, sc_bits n (x >>> 1) (y >>> 1) (xor s (x.testBit 0))]
    · intro hn
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, ← e]; exact h 0 (by omega)
    · intro i hi
      have := h (i + 1) (by omega)
      simp only [Nat.testBit_shiftRight]
      rw [Nat.add_comm 1 (i + 1), Nat.add_comm 1 i]; exact this

theorem lg'_le (n : Nat) : n ≤ 2 ^ lg' n := by
  unfold lg'; split
  · assumption
  · exact Nat.le_of_lt Nat.lt_two_pow_self

theorem den_pre (s : Bool) (a : W) : (pre s a).den = sc s a.den := by
  obtain ⟨n, x⟩ := a
  have hf := lg'_le n
  have hy : ∀ i, i < n → xor ((dbl (lg' n) 1 x).testBit i) (decide (1 ≤ i) && (dbl (lg' n) 1 x).testBit (i - 1)) = x.testBit i := by
    intro i hi
    have h := congrArg (fun z => z.testBit i) (dbl_inv (lg' n) 1 x)
    simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.mul_one] at h
    rw [show decide (i ≥ 2 ^ lg' n) = false by simp; omega] at h
    simpa using h
  simp only [W.den, pre]
  generalize dbl (lg' n) 1 x = y at hy
  have h1 : bits n (y % 2 ^ n) = sc false (bits n x) := by
    rw [bits_mod (Nat.le_refl _)]
    refine sc_bits _ _ _ _ (fun h => by simpa using hy 0 h) fun i hi => ?_
    have := hy (i + 1) hi
    simp at this
    rw [← this]; cases y.testBit (i + 1) <;> cases y.testBit i <;> rfl
  cases s
  · simpa using h1
  · simp only [ite_true]
    refine sc_bits _ _ _ _ (fun h => ?_) fun i hi => ?_
    · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, ← hy 0 h]
      simp only [h, decide_true, Bool.true_and]
      cases y.testBit 0 <;> rfl
    · have := hy (i + 1) hi
      simp at this
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_xor,
        Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, ← this]
      simp only [hi, show i < n by omega, decide_true, Bool.true_and]
      cases y.testBit (i + 1) <;> cases y.testBit i <;> rfl

theorem pre_n (s : Bool) (a : W) : (pre s a).n = a.n := rfl

/-- The state after a word, read off its running parities. -/
theorem pa_pre (s : Bool) (a : W) : (if a.n = 0 then s else (pre s a).x.testBit (a.n - 1)) = pa s a.den := by
  split
  · next h => simp [W.den, h, bits, pa]
  · next h =>
    have h1 := pa_get a.den s (by intro e; have := den_length a; rw [e] at this; exact h this.symm)
    rw [← den_pre, den_length] at h1
    have h2 : (pre s a).den[a.n - 1]? = some ((pre s a).x.testBit (a.n - 1)) := bits_get (by rw [pre_n]; omega)
    exact Option.some.inj (h2.symm.trans h1)

end Fold
end H174142
