/-!
# A row of counters is a polynomial over F2

The letters are `G = true` and `Z = false`.  A counter that has read `a` letters `G` since its last reset reads `G` as `Z` and becomes
`a + 1`; it reads `Z` as `G` and is replaced by `a` fresh counters.  A row of counters passes each letter on, the first one reads first.
Give every counter the size `a + 1`, let `n` be the sum of the sizes and `P` the sum of `x^k` over the counters, `k` the sum of the sizes
behind it.  Then one letter `l` acts by

* `out = l + P(1)` (swapped when the number of counters is odd),
* `n' + i = n + e` and `(1 + x) P' = x^e P + e + i x^(n')`, with `i = 1` if `Z` is read and `e = 1` if `Z` is written.

This is the arithmetic of `c/omegafast.cpp`.  Kernel proofs, no machine in this file.
-/

namespace RowLaw

/-- One counter reads one letter. -/
def one : Bool → Nat → Bool × List Nat
  | true, a => (false, [a + 1])
  | false, a => (true, List.replicate a 0)

/-- A row reads one letter: what leaves it, and the new row. -/
def row : Bool → List Nat → Bool × List Nat
  | l, [] => (l, [])
  | l, a :: r => ((row (one l a).1 r).1, (one l a).2 ++ (row (one l a).1 r).2)

def size : List Nat → Nat
  | [] => 0
  | a :: r => a + 1 + size r

/-- The coefficient of `x^j`. -/
def poly : List Nat → Nat → Bool
  | [], _ => false
  | _ :: r, j => (j == size r) ^^ poly r j

/-- `x` times a polynomial. -/
def mulx (P : Nat → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => P j

/-- `x^e` times a polynomial. -/
def shift : Bool → (Nat → Bool) → Nat → Bool
  | false, P => P
  | true, P => mulx P

/-- `P(1)`. -/
def odd : List Nat → Bool
  | [] => false
  | _ :: r => !odd r

theorem size_zeros (a : Nat) (r : List Nat) : size (List.replicate a 0 ++ r) = a + size r := by
  induction a with
  | zero => simp
  | succ a ih => simp only [List.replicate_succ, List.cons_append, size, ih]; omega

theorem poly_zeros (a : Nat) (r : List Nat) (j : Nat) :
    poly (List.replicate a 0 ++ r) j = (decide (size r ≤ j ∧ j < size r + a) ^^ poly r j) := by
  induction a with
  | zero => have : ¬ (size r ≤ j ∧ j < size r) := by omega
            simp [this]
  | succ a ih =>
    simp only [List.replicate_succ, List.cons_append, poly, ih, size_zeros, ← Bool.xor_assoc]
    congr 1
    rcases Nat.lt_trichotomy j (a + size r) with h | h | h
    · have h1 : (j == a + size r) = false := by simp; omega
      rw [h1, Bool.false_xor]; congr 1; apply propext; omega
    · have h1 : (j == a + size r) = true := by simp [h]
      have h2 : ¬ (size r ≤ j ∧ j < size r + a) := by omega
      have h3 : size r ≤ j ∧ j < size r + (a + 1) := by omega
      rw [h1, decide_eq_false h2, decide_eq_true h3]; rfl
    · have h1 : (j == a + size r) = false := by simp; omega
      rw [h1, Bool.false_xor]; congr 1; apply propext; omega

theorem out_eq (l : Bool) (r : List Nat) : (row l r).1 = (l ^^ odd r) := by
  induction r generalizing l with
  | nil => simp [row, odd]
  | cons a r ih => cases l <;> simp [row, one, odd, ih]

theorem size_eq (l : Bool) (r : List Nat) :
    size (row l r).2 + (!l).toNat = size r + (!(row l r).1).toNat := by
  induction r generalizing l with
  | nil => simp [row, size]
  | cons a r ih =>
    cases l
    · have := ih true; simp only [row, one, size_zeros, size] at *; simp at *; omega
    · have := ih false; simp only [row, one, size, List.cons_append, List.nil_append] at *; simp at *; omega

/-- **The law.**  `(1 + x) P' = x^e P + e + i x^(n')`, coefficient by coefficient. -/
theorem law (l : Bool) (r : List Nat) (j : Nat) :
    (poly (row l r).2 j ^^ mulx (poly (row l r).2) j) =
      (shift (!(row l r).1) (poly r) j ^^ (!(row l r).1 && j == 0) ^^ (!l && j == size (row l r).2)) := by
  induction r generalizing l j with
  | nil => cases l <;> cases j <;> simp [row, poly, mulx, shift, size]
  | cons a r ih =>
    have h := ih (one l a).1 j
    have hs := size_eq (one l a).1 r
    have e : row l (a :: r) = ((row (one l a).1 r).1, (one l a).2 ++ (row (one l a).1 r).2) := rfl
    rw [e]
    clear ih e
    revert h hs
    generalize row (one l a).1 r = p
    obtain ⟨o, q⟩ := p
    intro h hs
    cases l
    · simp only [one, size_zeros] at *
      cases j with
      | zero =>
        cases o <;> simp [mulx, poly, poly_zeros, shift] at * <;> grind
      | succ j =>
        cases o <;> simp [mulx, poly, poly_zeros, shift] at * <;> grind
    · simp only [one, List.cons_append, List.nil_append] at *
      cases j with
      | zero => cases o <;> simp [mulx, poly, size, shift] at * <;> grind
      | succ j => cases o <;> simp [mulx, poly, size, shift] at * <;> grind

theorem poly_high (r : List Nat) (j : Nat) (h : size r ≤ j) : poly r j = false := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [size] at h
    have : (j == size r) = false := by simp; omega
    simp [poly, this, ih (by omega)]

/-- The size and the polynomial determine the row. -/
theorem ext {r s : List Nat} (hs : size r = size s) (hp : ∀ j, poly r j = poly s j) : r = s := by
  induction r generalizing s with
  | nil => cases s with
    | nil => rfl
    | cons b s => simp only [size] at hs; omega
  | cons a r ih =>
    cases s with
    | nil => simp only [size] at hs; omega
    | cons b s =>
      have top : ∀ t : List Nat, poly t (size t) = false := fun t => poly_high t _ (Nat.le_refl _)
      have e : size r = size s := by
        rcases Nat.lt_trichotomy (size r) (size s) with h | h | h
        · have := hp (size s)
          have h1 : (size s == size r) = false := by simp; omega
          simp [poly, h1, top, poly_high r _ (Nat.le_of_lt h)] at this
        · exact h
        · have := hp (size r)
          have h1 : (size r == size s) = false := by simp; omega
          simp [poly, h1, top, poly_high s _ (Nat.le_of_lt h)] at this
      simp only [size] at hs
      have h2 : r = s := ih e fun j => by have := hp j; simpa [poly, e] using this
      rw [h2, show a = b by omega]

/-- A row reads a word. -/
def rows : List Bool → List Nat → List Bool × List Nat
  | [], r => ([], r)
  | l :: t, r => ((row l r).1 :: (rows t (row l r).2).1, (rows t (row l r).2).2)

end RowLaw
