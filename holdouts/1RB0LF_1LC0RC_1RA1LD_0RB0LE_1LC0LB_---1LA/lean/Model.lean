import Counter

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: one sweep as a function on digits

The digits are listed from the right end of the tape to the left.  Runs are counted in pairs of words: `w0 c` has `2c + 1`
words to its left, every other digit has `2c`.  `U` is the digit an overflow leaves (one word of the run to its right belongs to
it), `T` is a `U` that has received a carry, and `S` is what is left of a `T` when the digit to its right has run out.  The
leftmost digit is a `Top`: a W0, W1, W2 or W3 with any number `n` of words between it and the blank tape, or the word 10, or one
of two ends `v` and `u` that an `S` without a run leaves for a moment. -/

namespace H153488

open TM

inductive Dig where
  | w0 (c : Nat) | w1 (c : Nat) | w2 (c : Nat) | w3 (c : Nat) | U (c : Nat) | T (c : Nat) | S (c : Nat)
  deriving DecidableEq, Repr

inductive Top where
  | t0 (n : Nat) | t1 (n : Nat) | t2 (n : Nat) | t3 (n : Nat) | s | v | u
  deriving DecidableEq, Repr

open Dig Top

/-- What happens when a carry arrives. -/
inductive Res where
  /-- the new digits; `d` says that the run to the right loses two words -/
  | ok (l : List Dig) (t : Top) (d : Bool)
  /-- the top digit disappears and leaves `m` words -/
  | ab (m : Nat)
  /-- overflow; the run to the right has `2p` words -/
  | ov (p : Nat) (l : List Dig) (t : Top)
  /-- the model does not say -/
  | stuck
  deriving DecidableEq, Repr

open Res

/-- A W3 with run `2c` passes the carry on. -/
def pass3 (c : Nat) : Res → Res
  | ok l t false => ok (w0 (c + 1) :: l) t true
  | ok l t true => ok (w0 c :: l) t true
  | ab m => ok [] (t0 (2 * c + m + 2)) true
  | ov p l t => ov c (U p :: l) t
  | stuck => stuck

/-- A T with run `2c` passes the carry on. -/
def passT (c : Nat) : Res → Res
  | ok l t false => ok (w1 c :: l) t false
  | ab m => if 2 * c + m = 0 then stuck else ok [] (t1 (2 * c + m - 1)) false
  | _ => stuck

/-- An S with run `2c`, behind a W1 without a run, passes the carry on. -/
def passS (c : Nat) : Res → Res
  | ok l t false => ok (w2 c :: l) t true
  | ab m => if 2 * c + m = 0 then stuck else ok [] (t2 (2 * c + m - 1)) true
  | _ => stuck

def carryTop : Top → Res
  | t0 0 => ab 1
  | t0 (n + 1) => ok [] (t1 n) false
  | t1 0 => ok [w0 0] s true
  | t1 1 => ok [] (t0 1) true
  | t1 (n + 2) => ok [] (t2 n) true
  | t2 n => ok [] (t3 n) false
  | t3 n => if n % 2 = 0 then ov (n / 2 + 1) [] s else ok [w0 (n / 2 + 1)] s true
  | s => ab 0
  | v => ab 3
  | u => stuck

/-- One carry into the digits `l` and the top digit `t`. -/
def carry : List Dig → Top → Res
  | [], t => carryTop t
  | w0 c :: l, t => ok (w1 c :: l) t false
  | w1 (c + 1) :: l, t => ok (w2 c :: l) t true
  | w2 c :: l, t => ok (w3 c :: l) t false
  | w3 c :: l, t => pass3 c (carry l t)
  | U c :: l, t => ok (T c :: l) t false
  | T c :: l, t => passT c (carry l t)
  | [S 0], t0 0 => ok [] v true
  | S _ :: _, _ => stuck
  | [w1 0], s => ov 0 [] (t0 0)
  | [w1 0], v => ok [w0 0] u true
  | [w1 0], u => ok [] (t0 3) true
  | [w1 0], t0 n => ok [] (t0 (n + 2)) true
  | [w1 0], t1 n => carryTop (t3 n)
  | [w1 0], t2 n => ok [w0 1] (t1 n) true
  | [w1 0], t3 n => pass3 0 (carryTop (t1 n))
  | w1 0 :: w0 c :: l, t => ok (w0 (c + 1) :: l) t true
  | w1 0 :: w1 c :: l, t => pass3 c (carry l t)
  | w1 0 :: w2 c :: l, t => ok (w0 1 :: w1 c :: l) t true
  | w1 0 :: w3 c :: l, t => pass3 0 (carry (w1 c :: l) t)
  | w1 0 :: T c :: l, t => ok (w0 0 :: S c :: l) t true
  | w1 0 :: S c :: l, t => passS c (carry l t)
  | w1 0 :: U _ :: _, _ => stuck
termination_by l => l.length

/-! ## The tape of a list of digits -/

/-- `n` words of the sea. -/
abbrev W (n : Nat) (X : Tape) : Tape := rep n [false, true, true] X

def dig : Dig → Tape → Tape
  | w0 c, X => app [false, true, true, true, true, false, true, true] (rep c P X)
  | w1 c, X => app [false, false, true, true] (rep c P X)
  | w2 c, X => app [false, true, true, true, true, false, true, true, false, false, true, true] (rep c P X)
  | w3 c, X => app [false, false, true, true, false, false, true, true] (rep c P X)
  | U c, X => app [false, true, true, false, false, false, true, true] (rep c P X)
  | T c, X => app [false, true, true, true] (rep c P X)
  | S c, X => app [false, true] (rep c P X)

def topTape : Top → Tape
  | t0 n => app [false, true, true, true, true] (W n blank)
  | t1 n => app [false, false, true, true] (W n blank)
  | t2 n => app [false, true, true, true, true, false, true, true, false, false, true, true] (W n blank)
  | t3 n => app [false, false, true, true, false, false, true, true] (W n blank)
  | s => app [false, true] blank
  | v => app [false, true, true, false, false, true, true, true, true] blank
  | u => app [false, false, false, true, true, true, true] blank

def enc : List Dig → Top → Tape
  | [], t => topTape t
  | d :: l, t => dig d (enc l t)

theorem dig0 (d : Dig) (X : Tape) : dig d X 0 = false := by cases d <;> rfl
theorem enc0 (l : List Dig) (t : Top) : enc l t 0 = false := by
  cases l with
  | nil => cases t <;> rfl
  | cons d l => exact dig0 d _

/-- `c` does what the answer `r` says. -/
def Does (r : Res) (R : Tape) (c : Config) : Prop :=
  match r with
  | ok l t false => Runs c (Up (app [false, true, true] (enc l t)) R)
  | ok l t true => ∃ Z, enc l t = app [false, true, true] Z ∧ Runs c (Up Z R)
  | ab m => Runs c (Up (rep m [false, true, true] blank) R)
  | ov p l t => Runs c (Ov (app [false, true, true] (rep p P (enc l t))) R)
  | stuck => True

theorem Does.pre {r : Res} {R : Tape} {c d : Config} (h : Runs c d) (g : Does r R d) : Does r R c := by
  match r, g with
  | ok _ _ false, g => exact h.trans g
  | ok _ _ true, ⟨Z, e, g⟩ => exact ⟨Z, e, h.trans g⟩
  | ab _, g => exact h.trans g
  | ov _ _ _, g => exact h.trans g
  | stuck, _ => trivial

/-! ## Moving words -/

theorem rep_P (c : Nat) (X : Tape) : rep c P X = W (2 * c) X := by
  induction c with
  | zero => rfl
  | succ c ih => rw [show 2 * (c + 1) = 2 * c + 1 + 1 by omega, rep_succ, ih]; rfl

theorem W_in (n : Nat) (X : Tape) : W n (app [false, true, true] X) = app [false, true, true] (W n X) := rep_app_comm n _ X
theorem W_W (n m : Nat) (X : Tape) : W n (W m X) = W (n + m) X := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [show n + 1 + m = n + m + 1 by omega]; exact congrArg _ ih
theorem W_out (n : Nat) (X : Tape) : W (n + 1) X = app [false, true, true] (W n X) := rfl

theorem pass3_does (c : Nat) (r : Res) (X R : Tape) (h0 : X 0 = false) (h : ∀ R, Does r R (Dn X R)) :
    Does (pass3 c r) R (Dn (dig (w3 c) X) R) := by
  have pre : Runs (Dn (dig (w3 c) X) R) (Dn X (rep c P' (app K R))) :=
    (dn_w3 _ _ (rep_P0 c h0)).trans (dn_rep c X _ h0)
  have h := h (rep c P' (app K R))
  have up : ∀ Y, Runs (Up Y (rep c P' (app K R))) (Up (app [true, true, false, true, true, false, true, true] (rep c P Y)) R) :=
    fun Y => (up_rep c Y _).trans (up_w3 _ R)
  refine Does.pre pre ?_
  match r, h with
  | ok l t false, h =>
    refine ⟨_, ?_, h.trans (up _)⟩
    simp only [enc, dig, rep_P, W_in, show 2 * (c + 1) = 2 * c + 1 + 1 by omega, W_out]; rfl
  | ok l t true, ⟨Z, e, h⟩ =>
    refine ⟨_, ?_, h.trans (up _)⟩
    simp only [enc, dig, rep_P, e, W_in]; rfl
  | ab m, h =>
    refine ⟨_, ?_, h.trans (up _)⟩
    simp only [enc, topTape, rep_P, W_W, W_out]; rfl
  | ov p l t, h =>
    refine Runs.trans h (Runs.trans (ov_w3 c _ R) ?_)
    exact Runs.refl _
  | stuck, _ => trivial

theorem passT_does (c : Nat) (r : Res) (X R : Tape) (h0 : X 0 = false) (h : ∀ R, Does r R (Dn X R)) :
    Does (passT c r) R (Dn (dig (T c) X) R) := by
  have pre : Runs (Dn (dig (T c) X) R) (Dn X (rep c P' (app [false, true, true, false] R))) :=
    (dn_T _ _ (rep_P0 c h0)).trans (dn_rep c X _ h0)
  have h := h (rep c P' (app [false, true, true, false] R))
  have up : ∀ Y, Runs (Up Y (rep c P' (app [false, true, true, false] R))) (Up (app [false, true, true, false] (rep c P Y)) R) :=
    fun Y => (up_rep c Y _).trans (up_T _ R)
  match r, h with
  | ok l t false, h =>
    have g := (pre.trans h).trans (up _)
    simp only [dig, rep_P, W_in] at g
    simp only [passT, Does, enc, dig, rep_P]; exact g
  | ok l t true, _ => trivial
  | ab m, h =>
    by_cases e : 2 * c + m = 0
    · simp only [passT, e, ite_true]; trivial
    · obtain ⟨k, hk⟩ : ∃ k, 2 * c + m = k + 1 := ⟨2 * c + m - 1, by omega⟩
      have g := (pre.trans h).trans (up _)
      simp only [rep_P, W_W, hk, W_out] at g
      simp only [passT, hk, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, Does, enc, topTape]
      exact g
  | ov p l t, _ => trivial
  | stuck, _ => trivial

theorem passS_does (c : Nat) (r : Res) (X R : Tape) (h0 : X 0 = false) (h : ∀ R, Does r R (Dn X R)) :
    Does (passS c r) R (Dn (dig (w1 0) (dig (S c) X)) R) := by
  have pre : Runs (Dn (dig (w1 0) (dig (S c) X)) R) (Dn X (rep c P' (app [false, true, true, false, true, true] R))) :=
    (dn_S _ _ (rep_P0 c h0)).trans (dn_rep c X _ h0)
  have h := h (rep c P' (app [false, true, true, false, true, true] R))
  have up : ∀ Y, Runs (Up Y (rep c P' (app [false, true, true, false, true, true] R)))
      (Up (app [true, true, false, true, true, false] (rep c P Y)) R) :=
    fun Y => (up_rep c Y _).trans (up_S _ R)
  refine Does.pre pre ?_
  match r, h with
  | ok l t false, h =>
    refine ⟨_, ?_, h.trans (up _)⟩
    simp only [enc, dig, rep_P, W_in]; rfl
  | ok l t true, _ => trivial
  | ab m, h =>
    by_cases e : 2 * c + m = 0
    · simp only [passS, e, ite_true]; trivial
    · obtain ⟨k, hk⟩ : ∃ k, 2 * c + m = k + 1 := ⟨2 * c + m - 1, by omega⟩
      simp only [passS, hk, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      refine ⟨_, ?_, h.trans (up _)⟩
      simp only [enc, topTape, rep_P, W_W, hk, W_out]; rfl
  | ov p l t, _ => trivial
  | stuck, _ => trivial

theorem carryTop_does (t : Top) (R : Tape) : Does (carryTop t) R (Dn (topTape t) R) := by
  match t with
  | t0 0 =>
    have h := turn_w0 blank R
    have e : app [false, true, true, false] blank = app [false, true, true] blank := by
      simp only [app_cons, app_nil, cons_false_blank]
    rw [e] at h; exact h
  | t0 (n + 1) => exact turn_w0 _ R
  | t1 0 => exact ⟨_, rfl, top_w1 R⟩
  | t1 1 => exact ⟨_, rfl, top_w1_1 R⟩
  | t1 (n + 2) => exact ⟨_, rfl, turn_w1 _ R⟩
  | t2 n => exact turn_w2 _ R
  | s => exact top_s R
  | v => exact top_v R
  | u => trivial
  | t3 n =>
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      simp only [carryTop, e, ite_true, show 2 * k / 2 = k by omega]
      have pre : Runs (Dn (dig (w3 k) blank) R) (Dn blank (rep k P' (app K R))) :=
        (dn_w3 _ _ (rep_P0 k rfl)).trans (dn_rep k blank _ rfl)
      have g := (pre.trans (top_blank _)).trans ((b_rep k (app [true, false, true] blank) _).trans (b_K _ R))
      have h := rep_rotate k [false, true, true, false, true, true, false, true] [true, false, true, true, false, true] P (by rfl)
        (app [true, false, true] blank)
      rw [h] at g
      simp only [Does, enc, topTape, dig] at g ⊢
      rw [rep_P] at g
      rw [rep_P, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, W_out, W_out]
      have e2 : W (2 * k) (app [false, true, true, false, true, true, false, true] (app [true, false, true] blank)) =
          app [false, true, true] (app [false, true, true] (app [false, true, true] (W (2 * k) (app [false, true] blank)))) := by
        rw [show app [false, true, true, false, true, true, false, true] (app [true, false, true] blank) =
          app [false, true, true] (app [false, true, true] (app [false, true, true] (app [false, true] blank))) from rfl]
        simp only [W_in]
      have e3 : rep k P (app [false, true, true, false, true, true, false, true] (app [true, false, true] blank)) =
        W (2 * k) (app [false, true, true, false, true, true, false, true] (app [true, false, true] blank)) := rep_P _ _
      rw [e3, e2] at g
      exact g
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      simp only [carryTop, e, ite_eq_right (by decide : ¬ (1 = 0)), show (2 * k + 1) / 2 = k by omega]
      have pre : Runs (Dn (dig (w3 k) (app [false, true, true] blank)) R) (Dn (app [false, true, true] blank) (rep k P' (app K R))) :=
        (dn_w3 _ _ (rep_P0 k rfl)).trans (dn_rep k _ _ rfl)
      have g := (pre.trans (top_word _)).trans ((up_rep k _ _).trans (up_w3 _ R))
      simp only [dig, rep_P, W_in] at g
      refine ⟨_, ?_, g⟩
      simp only [enc, dig, topTape, rep_P, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, W_out]
      rw [show app [false, true, true, false, true] blank = app [false, true, true] (app [false, true] blank) from rfl, W_in]; rfl

/-- One carry on the tape is what `carry` says. -/
theorem carry_does (l : List Dig) (t : Top) (R : Tape) : Does (carry l t) R (Dn (enc l t) R) := by
  fun_induction carry l t generalizing R with
  | case1 t => exact carryTop_does t R
  | case2 t c l => exact turn_w0 _ R
  | case3 t c l => exact ⟨_, rfl, turn_w1 _ R⟩
  | case4 t c l => exact turn_w2 _ R
  | case5 c l t ih => exact pass3_does c _ _ R (enc0 l t) ih
  | case6 t c l => exact turn_U _ R
  | case7 c l t ih => exact passT_does c _ _ R (enc0 l t) ih
  | case8 => exact ⟨_, rfl, top_S R⟩
  | case9 => trivial
  | case10 => exact top_w1_s R
  | case11 => exact ⟨_, rfl, top_w1_v R⟩
  | case12 => exact ⟨_, rfl, top_w1_u R⟩
  | case13 n => exact ⟨_, rfl, turn_w1_w0 _ R⟩
  | case14 n => exact carryTop_does (t3 n) R
  | case15 n => exact ⟨_, rfl, turn_w1_w2 _ R⟩
  | case16 n => exact pass3_does 0 _ _ R (enc0 [] (t1 n)) (carryTop_does (t1 n))
  | case17 t c l => exact ⟨_, rfl, turn_w1_w0 _ R⟩
  | case18 c l t ih => exact pass3_does c _ _ R (enc0 l t) ih
  | case19 t c l => exact ⟨_, rfl, turn_w1_w2 _ R⟩
  | case20 c l t ih => exact pass3_does 0 _ _ R (enc0 (w1 c :: l) t) ih
  | case21 t c l => exact ⟨_, rfl, turn_w1_T _ R⟩
  | case22 c l t ih => exact passS_does c _ _ R (enc0 l t) ih
  | case23 => trivial

end H153488
