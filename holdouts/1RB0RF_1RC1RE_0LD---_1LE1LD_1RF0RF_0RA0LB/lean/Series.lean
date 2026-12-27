import Feed

/-!
# Words as power series over the field with two elements

A word is the series whose coefficient `t` is 1 when letter `t` is `a`.  `sh k` multiplies by `x^k`, `pw m` by
`(1+x)^m`.  The words passed on satisfy `(1+x) O0 W = 1 + x W` and `(1+x) O1 W = W`, so after any number of levels the
word `W'` there and the word `W` at the top are tied by `x^d (1+x)^m W' = W + C` for a polynomial `C`.
-/

namespace H143478

def xr (A B : Word) : Word := fun t => (A t).xor (B t)
def sh (k : Nat) (A : Word) : Word := fun t => if t < k then false else A (t - k)
def one : Word := fun t => t == 0
def pw : Nat → Word → Word
  | 0, A => A
  | m + 1, A => let B := pw m A; xr B (sh 1 B)

theorem sh_zero (A : Word) : sh 0 A = A := by funext t; simp [sh]
theorem sh_sh (a b : Nat) (A : Word) : sh a (sh b A) = sh (a + b) A := by
  funext t; simp only [sh]
  by_cases h : t < a
  · simp [h, show t < a + b by omega]
  · by_cases h' : t - a < b
    · simp [h, h', show t < a + b by omega]
    · simp [h, h', show ¬ t < a + b by omega, Nat.sub_sub]
theorem sh_xr (a : Nat) (A B : Word) : sh a (xr A B) = xr (sh a A) (sh a B) := by
  funext t; simp only [sh, xr]; split <;> simp
theorem xr_assoc (A B C : Word) : xr (xr A B) C = xr A (xr B C) := by funext t; simp [xr]
theorem xr_comm (A B : Word) : xr A B = xr B A := by funext t; simp [xr, Bool.xor_comm]
theorem xr_swap (A B C D : Word) : xr (xr A B) (xr C D) = xr (xr A C) (xr B D) := by
  funext t; simp only [xr]; cases A t <;> cases B t <;> cases C t <;> cases D t <;> rfl
theorem xr_cancel (A B : Word) : xr (xr A B) B = A := by funext t; simp [xr]

theorem pw_xr (m : Nat) (A B : Word) : pw m (xr A B) = xr (pw m A) (pw m B) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pw]; rw [ih, sh_xr, xr_swap]
theorem pw_sh (m k : Nat) (A : Word) : pw m (sh k A) = sh k (pw m A) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pw]; rw [ih, sh_xr, sh_sh, sh_sh, Nat.add_comm]
theorem pw_add (a b : Nat) (A : Word) : pw (a + b) A = pw a (pw b A) := by
  induction a with
  | zero => simp [pw]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [pw]; rw [ih]
theorem pw_two (j : Nat) (A : Word) : pw (2 ^ j) A = xr A (sh (2 ^ j) A) := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih =>
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ]; omega, pw_add, ih A, pw_xr, ih, pw_sh, ih, sh_xr, sh_sh]
    generalize sh (2 ^ j) A = B
    funext t; simp only [xr]; cases A t <;> cases B t <;> simp

/-- Agreement of the first `n` letters. -/
def Agr (n : Nat) (A B : Word) : Prop := ∀ t, t < n → A t = B t

theorem Agr.xr {n : Nat} {A B C D : Word} (h : Agr n A B) (h' : Agr n C D) : Agr n (xr A C) (xr B D) := by
  intro t ht; simp [H143478.xr, h t ht, h' t ht]
theorem Agr.sh {n : Nat} {A B : Word} (h : Agr n A B) (k : Nat) : Agr n (sh k A) (sh k B) := by
  intro t ht; simp only [H143478.sh]; split
  · rfl
  · exact h _ (by omega)
theorem Agr.pw {n : Nat} {A B : Word} (h : Agr n A B) (m : Nat) : Agr n (pw m A) (pw m B) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.xr (ih.sh 1)
/-- `(1+x)` can be cancelled. -/
theorem Agr.cancel {n : Nat} {A B : Word} (h : Agr n (H143478.pw 1 A) (H143478.pw 1 B)) : Agr n A B := by
  intro t
  induction t with
  | zero => intro ht; have := h 0 ht; simpa [H143478.pw, H143478.xr, H143478.sh] using this
  | succ t ih =>
    intro ht
    have h1 := h _ ht
    have h2 := ih (by omega)
    simp only [H143478.pw, H143478.xr, H143478.sh, Nat.add_sub_cancel, show ¬ t + 1 < 1 by omega, ite_false, h2] at h1
    revert h1; cases A (t + 1) <;> cases B (t + 1) <;> cases B t <;> simp

theorem pw_O0 (W : Word) : pw 1 (O0 W) = xr one (sh 1 W) := by
  funext t
  cases t with
  | zero => rfl
  | succ t => simp only [pw, xr, sh, O0, one, par, Nat.add_sub_cancel]; cases par W t <;> cases W t <;> simp
theorem pw_O1 (W : Word) : pw 1 (O1 W) = W := by
  funext t
  cases t with
  | zero => simp [pw, xr, sh, O1, par]
  | succ t => simp only [pw, xr, sh, O1, par, Nat.add_sub_cancel]; cases par W t <;> cases W t <;> cases W (t + 1) <;> simp

/-- The tie between the word `W` at the top and the word `W'` some levels further on. -/
def Rel (a b m : Nat) (C W W' : Word) : Prop := sh a (pw m W') = xr (sh b W) C

theorem Rel.O0 {a b m C W V} (h : Rel a b m C W V) :
    Rel a (b + 1) (m + 1) (xr (sh 1 C) (sh a (pw m one))) W (O0 V) := by
  unfold Rel at *
  rw [pw_add, pw_O0, pw_xr, sh_xr, pw_sh, sh_sh, Nat.add_comm a 1, ← sh_sh, h, sh_xr, sh_sh, Nat.add_comm 1 b,
    xr_comm, xr_assoc]
theorem Rel.O1 {a b m C W V} (h : Rel a b m C W V) : Rel a b (m + 1) C W (O1 V) := by
  unfold Rel at *
  rw [pw_add, pw_O1, h]
/-- Dropping `e^i a`. -/
theorem Rel.drop {a b m C W V} (h : Rel a b m C W V) {i : Nat} (h0 : ∀ t, t < i → V t = false) (h1 : V i = true) :
    Rel (a + (i + 1)) b m (xr C (sh i (sh a (pw m one)))) W (fun t => V (t + (i + 1))) := by
  unfold Rel at *
  have e : sh (i + 1) (fun t => V (t + (i + 1))) = xr V (sh i one) := by
    funext t; simp only [sh, xr, one]
    by_cases h : t < i
    · simp [h, h0 t h, show t < i + 1 by omega]
    · by_cases h' : t = i
      · subst h'; simp [h1]
      · have : (t - i == 0) = false := by simp; omega
        simp [h, this, show ¬ t < i + 1 by omega, show t - (i + 1) + (i + 1) = t by omega]
  rw [← sh_sh, ← pw_sh, e, pw_xr, sh_xr, h, pw_sh, sh_sh, sh_sh, Nat.add_comm a i, xr_assoc]
theorem Rel.start (W : Word) : Rel 0 0 0 (fun _ => false) W W := by
  funext t; simp [pw, sh, xr]
theorem Rel.cancel {a b m C W W'} (h : Rel (a + b) b m (sh b C) W W') : Rel a 0 m C W W' := by
  unfold Rel at *
  rw [Nat.add_comm a b, ← sh_sh, ← sh_xr] at h
  rw [sh_zero]
  funext t
  have := congrFun h (t + b)
  simpa [sh, show ¬ t + b < b by omega] using this
theorem Rel.comp {d1 m1 C1 d2 m2 C2 W W1 W2} (h1 : Rel d1 0 m1 C1 W W1) (h2 : Rel d2 0 m2 C2 W1 W2) :
    Rel (d1 + d2) 0 (m1 + m2) (xr C1 (sh d1 (pw m1 C2))) W W2 := by
  unfold Rel at *
  rw [sh_zero] at *
  rw [pw_add, ← sh_sh, ← pw_sh, h2, pw_xr, sh_xr, h1, xr_assoc]

/-! ## Numbers as words -/

def nw (v : Nat) : Word := fun t => v.testBit t

theorem nw_xor (a b : Nat) : nw (a ^^^ b) = xr (nw a) (nw b) := by funext t; simp [nw, xr]
theorem nw_shl (a k : Nat) : nw (a <<< k) = sh k (nw a) := by
  funext t; simp only [nw, sh, Nat.testBit_shiftLeft]
  by_cases h : t < k
  · simp [h, show ¬ k ≤ t by omega]
  · simp [h, show k ≤ t by omega]
theorem nw_shr (a k : Nat) : nw (a >>> k) = fun t => nw a (t + k) := by
  funext t; simp [nw, Nat.testBit_shiftRight, Nat.add_comm]
theorem nw_one : nw 1 = one := by
  funext t; cases t <;> simp [nw, one, Nat.testBit_succ]
theorem nw_zero : nw 0 = fun _ => false := by funext t; simp [nw]

/-- `v (1+x)^(M s)` for `s` a power of two, with one shift for each binary digit of `M`. -/
def mulp (M s v : Nat) : Nat :=
  if _h : M = 0 then v else mulp (M / 2) (2 * s) (if M % 2 = 1 then v ^^^ (v <<< s) else v)
termination_by M
decreasing_by omega

theorem nw_mulp (M j v : Nat) : nw (mulp M (2 ^ j) v) = pw (M * 2 ^ j) (nw v) := by
  induction M using Nat.strongRecOn generalizing j v with
  | ind M ih =>
    unfold mulp
    split
    · next h => subst h; simp [pw]
    · next h =>
      rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega, ih (M / 2) (by omega)]
      have e : M / 2 * 2 ^ (j + 1) = 2 * (M / 2) * 2 ^ j := by rw [Nat.pow_succ]; ac_rfl
      split
      · next h' =>
        rw [nw_xor, nw_shl, ← pw_two, ← pw_add, e]
        congr 1
        have : M = 2 * (M / 2) + 1 := by omega
        conv => rhs; rw [this, Nat.add_mul, Nat.one_mul]
      · next h' =>
        rw [e]; congr 2; omega

/-- The first letters of the word after a tie, computed from the first letters before it. -/
theorem step_word {n k d m C w : Nat} {W W' : Word} (hK : n ≤ 2 ^ k) (hm : m ≤ 2 ^ k)
    (hW : Agr n W (nw w)) (h : Rel d 0 m (nw C) W W') :
    Agr (n - d) W' (nw (mulp (2 ^ k - m) 1 (w ^^^ C) >>> d)) := by
  unfold Rel at h
  rw [sh_zero] at h
  intro t ht
  have e1 : nw (mulp (2 ^ k - m) 1 (w ^^^ C)) = pw (2 ^ k - m) (xr (nw w) (nw C)) := by
    have := nw_mulp (2 ^ k - m) 0 (w ^^^ C)
    simpa [nw_xor] using this
  rw [nw_shr, e1]
  have h2 : Agr n (pw (2 ^ k - m) (xr W (nw C))) (pw (2 ^ k - m) (xr (nw w) (nw C))) :=
    (hW.xr (fun _ _ => rfl)).pw _
  have e2 : pw (2 ^ k - m) (xr W (nw C)) = sh d (pw (2 ^ k) W') := by
    rw [← h, pw_sh, ← pw_add]; congr 2; omega
  show _ = pw (2 ^ k - m) (xr (nw w) (nw C)) (t + d)
  rw [← h2 (t + d) (by omega), e2, pw_two]
  simp [sh, xr, show ¬ t + d < d by omega, show t < 2 ^ k by omega]

end H143478
