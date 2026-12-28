/-!
# Numbers as rows of bits: shifts and running XORs

`S x = x ^^^ (x <<< 2)` is multiplication by `1 + z²` over GF(2).  It is linear, commutes with shifts, and is one to one;
its `2^k`-th power is `x ^^^ (x <<< 2^(k+1))`.  That is all the algebra the jumps of `JumpT.lean` and
`JumpX.lean` need.
-/

namespace Shift

theorem ext {x y : Nat} (h : ∀ i, x.testBit i = y.testBit i) : x = y := Nat.eq_of_testBit_eq h

theorem shl_xor (a b k : Nat) : (a ^^^ b) <<< k = (a <<< k) ^^^ (b <<< k) := by
  apply ext; intro i; simp only [Nat.testBit_shiftLeft, Nat.testBit_xor]; cases decide (i ≥ k) <;> simp

theorem shr_xor (a b k : Nat) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply ext; intro i; simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

theorem shl_shl (a j k : Nat) : (a <<< j) <<< k = a <<< (j + k) := (Nat.shiftLeft_add a j k).symm

theorem shl_comm (a j k : Nat) : (a <<< j) <<< k = (a <<< k) <<< j := by rw [shl_shl, shl_shl, Nat.add_comm]

theorem shl_shr (a k : Nat) : (a <<< k) >>> k = a := by
  apply ext; intro i; simp

theorem shl_inj {a b k : Nat} (h : a <<< k = b <<< k) : a = b := by
  rw [← shl_shr a k, h, shl_shr]

theorem zero_shl (k : Nat) : 0 <<< k = 0 := by apply ext; intro i; simp

/-- `a ^^^ b = c` can be solved for `a`. -/
theorem xor_solve {a b c : Nat} (h : a ^^^ b = c) : a = c ^^^ b := by
  rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Rearranging XORs. -/
theorem xor4 (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply ext; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

/-- Multiplication by `1 + z^t`. -/
def U (t x : Nat) : Nat := x ^^^ (x <<< t)

theorem U_xor (t a b : Nat) : U t (a ^^^ b) = U t a ^^^ U t b := by
  unfold U; rw [shl_xor]; exact xor4 _ _ _ _

theorem U_shl (t a k : Nat) : U t (a <<< k) = (U t a) <<< k := by
  unfold U; rw [shl_xor, shl_comm]

theorem U_comm (s t a : Nat) : U s (U t a) = U t (U s a) := by
  show U s (a ^^^ (a <<< t)) = U s a ^^^ ((U s a) <<< t)
  rw [U_xor, U_shl]

theorem U_zero (t : Nat) : U t 0 = 0 := by unfold U; rw [zero_shl]; rfl

theorem U_eq_zero {t a : Nat} (ht : 0 < t) (h : U t a = 0) : a = 0 := by
  apply ext; intro i
  have hb : ∀ j, a.testBit j = (decide (j ≥ t) && a.testBit (j - t)) := by
    intro j
    have := congrArg (fun x => x.testBit j) h
    simp only [U, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.zero_testBit] at this
    revert this
    cases a.testBit j <;> cases (decide (j ≥ t) && a.testBit (j - t)) <;> simp
  rw [Nat.zero_testBit]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [hb]
    by_cases hi : i ≥ t
    · rw [ih (i - t) (by omega)]; simp
    · simp [hi]

theorem xor_eq_zero {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  have := xor_solve h; rwa [Nat.zero_xor] at this

theorem U_inj {t a b : Nat} (ht : 0 < t) (h : U t a = U t b) : a = b := by
  apply xor_eq_zero; apply U_eq_zero ht; rw [U_xor, h, Nat.xor_self]

/-- Squaring: `(1 + z^t)² = 1 + z^(2t)`. -/
theorem U_sq (t a : Nat) : U t (U t a) = U (2 * t) a := by
  unfold U; rw [shl_xor, shl_shl, Nat.two_mul]
  apply ext; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases (a <<< t).testBit i <;> cases (a <<< (t+t)).testBit i <;> rfl

/-- `S^k`. -/
def Si : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => U 2 (Si k x)

theorem Si_xor (k a b : Nat) : Si k (a ^^^ b) = Si k a ^^^ Si k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Si, ih, U_xor]

theorem Si_shl (k a j : Nat) : Si k (a <<< j) = (Si k a) <<< j := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Si, ih, U_shl]

theorem Si_U (k t a : Nat) : Si k (U t a) = U t (Si k a) := by
  unfold U; rw [Si_xor, Si_shl]

theorem Si_add (j k a : Nat) : Si (j + k) a = Si j (Si k a) := by
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.succ_add]; simp only [Si, ih]

theorem Si_comm (j k a : Nat) : Si j (Si k a) = Si k (Si j a) := by
  rw [← Si_add, ← Si_add, Nat.add_comm]

theorem Si_inj {k a b : Nat} (h : Si k a = Si k b) : a = b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (U_inj (by omega) h)

theorem Si_pow (k : Nat) : ∀ a, Si (2 ^ k) a = U (2 ^ (k + 1)) a := by
  induction k with
  | zero => intro a; rfl
  | succ k ih =>
    intro a
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [e, Si_add, ih, ih, U_sq, Nat.pow_succ 2 (k + 1), Nat.mul_comm]

theorem Si_zero (k : Nat) : Si k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Si, ih, U_zero]

/-- `S^e` by the binary digits of `e`: `t` is `2 · 2^i` at digit `i`. -/
def sk : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, x => x
  | f + 1, t, e, x => bif Nat.beq e 0 then x else sk f (t + t) (e / 2) (bif Nat.beq (e % 2) 1 then x ^^^ (x <<< t) else x)

theorem sk_eq : ∀ (f k e x : Nat), e < 2 ^ f → sk f (2 ^ (k + 1)) e x = Si (e * 2 ^ k) x := by
  intro f
  induction f with
  | zero => intro k e x h; have : e = 0 := by simpa using h
            subst this; rw [Nat.zero_mul]; rfl
  | succ f ih =>
    intro k e x h
    unfold sk
    cases he : Nat.beq e 0 with
    | true =>
      have : e = 0 := Nat.eq_of_beq_eq_true he
      subst this; rw [Nat.zero_mul]; rfl
    | false =>
      have e2 : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := by rw [Nat.pow_succ 2 (k + 1)]; omega
      simp only [Bool.cond_false]
      rw [e2, ih (k + 1) (e / 2) _ (by rw [Nat.pow_succ] at h; omega)]
      have e3 : e / 2 * 2 ^ (k + 1) = 2 * (e / 2) * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm 2 (e / 2), Nat.mul_assoc, Nat.mul_comm (2 ^ k) 2]
      have hm := Nat.div_add_mod e 2
      cases h1 : Nat.beq (e % 2) 1 with
      | true =>
        have h1' : e % 2 = 1 := Nat.eq_of_beq_eq_true h1
        simp only [Bool.cond_true]
        show Si _ (U (2 ^ (k + 1)) x) = _
        rw [← Si_pow, ← Si_add, e3]
        congr 1
        conv => rhs; rw [← hm, h1', Nat.add_mul, Nat.one_mul]
      | false =>
        have h1' : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun hh => by rw [hh] at h1; exact absurd h1 (by decide)
          omega
        simp only [Bool.cond_false]
        rw [e3]
        congr 1
        conv => rhs; rw [← hm, h1', Nat.add_zero]

/-- `S^e x`, for `e < 2^64`. -/
def Sk (e x : Nat) : Nat := sk 64 2 e x

theorem Sk_eq {e : Nat} (h : e < 2 ^ 64) (x : Nat) : Sk e x = Si e x := by
  have := sk_eq 64 0 e x h
  simpa [Sk] using this

end Shift
