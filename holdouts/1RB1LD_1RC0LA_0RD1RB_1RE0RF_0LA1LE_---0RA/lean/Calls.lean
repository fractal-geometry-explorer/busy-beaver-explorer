import Levels
import Macro

/-!
# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: runs of words, calls and returns

Hand-written from the base rules of `Macro.lean`, following Section 2 of busycoq PR 82
(`M_1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RAHHH.v`): a rule for one word becomes a rule for a run of equal words, a
*call* is a round trip from `cfgR l r` to `cfgL l s` that leaves `l` alone, and a run of `PL` words is returned as the
next level's blocks at the price of a fixed number of calls each.

Orientation: `l` is the tape on the head's right, towards the top end, and `r` the tape on its left, towards the
reservoir (PR 82 has them the other way round, since its table is this one mirrored).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace H164391

open TM

/-- The block `D n`: `1 (11)^n 0 0`, nearest cell first.  A level-`j` block `1^(6j+1) 00` is `D (3j)`. -/
def Dt (n : Nat) (T : Tape) : Tape := rep n [true, true] (cons true (cons false (cons false T)))
/-- The word `S n`: `1 (01)^(n+1)`, what `D n` becomes when the sweep passes it. -/
def Swt (n : Nat) (T : Tape) : Tape := rep (n + 1) [true, false] (cons true T)
/-- The word `PL n`: `(10)^(n+4) (11)^n 101101`, a pair of blocks `D (n+2)` after the sweep. -/
def PLt (n : Nat) (T : Tape) : Tape :=
  rep (n + 4) [true, false] (rep n [true, true] (cons true (cons false (cons true (cons true (cons false (cons true T)))))))
/-- The word `110`, a reservoir block after `E` has passed it. -/
def Zt (T : Tape) : Tape := cons true (cons true (cons false T))

def cfgR (l r : Tape) : Config := ⟨cons false (cons true (cons false (cons false r))), cons true l, .E⟩
def cfgL (l r : Tape) : Config := ⟨cons true (cons true r), l, .B⟩
def cfgJ (l r : Tape) : Config := ⟨cons true (cons true (cons false (cons false r))), l, .C⟩

/-- A word function applied `k` times. -/
def pw (f : Tape → Tape) : Nat → Tape → Tape
  | 0, T => T
  | k + 1, T => f (pw f k T)

theorem pw_comm (f : Tape → Tape) (k : Nat) (T : Tape) : pw f k (f T) = f (pw f k T) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pw, ih]

theorem pw_add (f : Tape → Tape) (a b : Nat) (T : Tape) : pw f (a + b) T = pw f a (pw f b T) := by
  induction a with
  | zero => simp [pw]
  | succ a ih =>
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e]; simp only [pw, ih]

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.of {t : Nat} {c c' d d' : Config} (h : steps t c = some c') (hc : c = d) (hd : c' = d') : Reach d d' := by
  subst hc hd; exact ⟨t, h⟩

/-! ## Re-bracketing: single cells move inside the repeats -/

theorem rot11 (n : Nat) (T : Tape) : cons true (rep n [true, true] T) = rep n [true, true] (cons true T) :=
  rep_rotate n [true] [true, true] [true, true] rfl T
theorem rot10 (n : Nat) (T : Tape) : cons true (rep n [false, true] T) = rep n [true, false] (cons true T) :=
  rep_rotate n [true] [false, true] [true, false] rfl T
theorem rot01 (n : Nat) (T : Tape) : cons false (rep n [true, false] T) = rep n [false, true] (cons false T) :=
  rep_rotate n [false] [true, false] [false, true] rfl T

/-! ## The base rules in terms of the words -/

theorem right1 (n : Nat) (l r : Tape) : Reach (cfgR l (Dt n r)) (cfgR (Swt n l) r) := by
  cases n with
  | zero => exact ⟨_, r_right0 r l⟩
  | succ n =>
    exact Reach.of (r_right n r l) (by simp [cfgR, Dt, Swt, rot11, rot10, rot01]) (by simp [cfgR, Dt, Swt, rot11, rot10, rot01])

theorem left1 (n : Nat) (l r : Tape) : Reach (cfgL (Swt n l) r) (cfgL l (Dt n r)) := by
  exact Reach.of (r_left n r l) (by simp [cfgL, Dt, Swt, rot11, rot10, rot01]) (by simp [cfgL, Dt, Swt, rot11, rot10, rot01])

theorem pair1 (n : Nat) (l r : Tape) :
    Reach (cfgR l (cons true (cons false (Dt (n + 2) (Dt (n + 2) r))))) (cfgR (PLt n l) (cons true (cons false r))) := by
  exact Reach.of (r_pair n r l) (by simp [cfgR, Dt, PLt, rot11, rot10, rot01]) (by simp [cfgR, Dt, PLt, rot11, rot10, rot01])

theorem restart (b : Nat) (l r : Tape) :
    Reach (cfgL (rep (b + 1) [true, false] (cons true (cons true (cons true l)))) r) (cfgR (rep (b + 1) [true, false] l) r) := by
  exact Reach.of (r_restart b r l) (by simp [cfgL, cfgR, rot11, rot10, rot01]) (by simp [cfgL, cfgR, rot11, rot10, rot01])

theorem turnJ (b : Nat) (l r : Tape) :
    Reach (cfgJ (rep b [true, false] (cons true (cons true (cons true l)))) r) (cfgR (rep (b + 1) [true, false] l) r) := by
  exact Reach.of (r_turnJ b r l) (by simp [cfgJ, cfgR, rot11, rot10, rot01]) (by simp [cfgJ, cfgR, rot11, rot10, rot01])

theorem finishP (b : Nat) (l r : Tape) :
    Reach (cfgL (rep (b + 1) [true, false] (cons false (cons true (cons true (cons false (cons true l)))))) r)
      (cfgJ l (Dt (b + 1) r)) := by
  exact Reach.of (r_finishP b r l) (by simp [cfgL, cfgJ, Dt, rot11, rot10, rot01]) (by simp [cfgL, cfgJ, Dt, rot11, rot10, rot01])

theorem collide (l r : Tape) :
    Reach (cfgR l (cons true (cons false (Dt 0 (Dt 0 r))))) (cfgJ l (Dt 2 (cons true (cons false r)))) :=
  ⟨_, r_collide r l⟩

theorem leftJ (n : Nat) (l r : Tape) : Reach (cfgJ (Swt n l) r) (cfgL l (Dt (n + 1) r)) := by
  exact Reach.of (r_leftJ n r l) (by simp [cfgL, cfgJ, Dt, Swt, rot11, rot10, rot01]) (by simp [cfgL, cfgJ, Dt, Swt, rot11, rot10, rot01])

theorem rep10_end (n : Nat) (T : Tape) :
    rep n [true, false] (cons true (cons false T)) = rep (n + 1) [true, false] T :=
  rep_app_comm n [true, false] T

/-- A left sweep that meets `11` turns on the `D` word behind it. -/
theorem turnB (n : Nat) (l r : Tape) :
    Reach (cfgL (cons true (cons true l)) (Dt n r)) (cfgR (rep (n + 1) [true, false] l) r) := by
  cases n with
  | zero => exact ⟨_, r_turnB0 r l⟩
  | succ n =>
    exact Reach.of (r_turnB n r l) (by simp [cfgL, Dt, rot11])
      (by rw [rep10_end]; simp [cfgR])

/-- The same turn when one more `1` stands in front of the `D` word. -/
theorem evenB (n : Nat) (l r : Tape) :
    Reach (cfgL (cons true (cons true l)) (cons true (Dt n r)))
      (cfgL (rep (n + 2) [true, false] l) (cons true (cons false r))) := by
  cases n with
  | zero => exact ⟨_, r_evenB0 r l⟩
  | succ n =>
    exact Reach.of (r_evenB n r l) (by simp [cfgL, Dt, rot11])
      (by rw [rep10_end]; simp [cfgL])

/-! The defect rules of PR 82 (a `10` in front of two blocks that do not pair), and three more of its rules. -/

theorem defect0 (m : Nat) (l r : Tape) :
    Reach (cfgR l (cons true (cons false (Dt 0 (Dt m r))))) (cfgJ l (Dt (m + 2) (cons true (cons false r)))) := by
  exact Reach.of (r_defect0 m r l) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01]) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01])

theorem defect1 (m : Nat) (l r : Tape) :
    Reach (cfgR l (cons true (cons false (Dt 1 (Dt m r)))))
      (cfgL l (Dt 0 (Dt 0 (Dt (m + 1) (cons true (cons false r)))))) := by
  exact Reach.of (r_defect1 m r l) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01]) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01])

theorem defect2 (n m : Nat) (l r : Tape) :
    Reach (cfgR l (cons true (cons false (Dt (n + 2) (Dt m r)))))
      (cfgR (rep (m + 2) [true, false] (rep n [true, true]
        (cons true (cons false (cons true (cons true (cons false (cons true l))))))))
        (cons true (cons false r))) := by
  exact Reach.of (r_defect2 m n r l) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01])
    (by rw [rep10_end]; simp [cfgR, rot11])

theorem paired (n : Nat) (l r : Tape) :
    Reach (cfgR l (cons true (cons false (cons true (cons false (Dt n r))))))
      (cfgR (rep n [true, false] (cons true (cons true (cons false (cons true
        (cons true (cons false (cons true l)))))))) r) := by
  cases n with
  | zero => exact ⟨_, r_paired0 r l⟩
  | succ n => exact Reach.of (r_paired n r l) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01]) (by simp [cfgR])

theorem even1 (n : Nat) (l r : Tape) :
    Reach (cfgR l (cons true (Dt n r))) (cfgL l (Dt (n + 1) (cons true (cons false r)))) := by
  exact Reach.of (r_even n r l) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01]) (by simp [cfgR, cfgL, cfgJ, Dt, rot11, rot10, rot01])

theorem collB (l r : Tape) :
    Reach (cfgL (cons false (cons false (cons true (cons true (cons false (cons true l)))))) r)
      (cfgJ l (cons true (cons true (cons true (cons true r))))) :=
  ⟨_, r_collB r l⟩

/-- State B walks over `(01)^k` and leaves `(11)^k`. -/
theorem scanB (k : Nat) : ∀ L R : Tape,
    Reach ⟨L, rep k [false, true] R, .B⟩ ⟨rep k [true, true] L, R, .B⟩ := by
  induction k with
  | zero => intro L R; exact Reach.refl _
  | succ k ih =>
    intro L R
    have h1 : Reach ⟨L, rep (k + 1) [false, true] R, .B⟩ ⟨cons true (cons true L), rep k [false, true] R, .B⟩ :=
      ⟨2, rfl⟩
    have h2 := ih (cons true (cons true L)) R
    rw [show rep k [true, true] (cons true (cons true L)) = rep (k + 1) [true, true] L from
      rep_app_comm k [true, true] L] at h2
    exact Reach.trans' h1 h2

theorem end1 (l r : Tape) :
    Reach (cfgR l (cons true (cons false (cons false (cons false r))))) (cfgL l (Dt 0 (Dt 0 (cons true r)))) :=
  ⟨_, r_end r l⟩

theorem z1 (X Y : Tape) : Reach ⟨Dt 0 Y, cons false X, .E⟩ ⟨Y, cons false (Zt X), .E⟩ := ⟨_, r_Z Y X⟩

theorem zj1 (l r : Tape) : Reach (cfgJ (Zt l) r) (cfgJ l (Dt 0 r)) := ⟨_, r_ZJ r l⟩

/-! ## Runs of equal words -/

theorem right_pow (n k : Nat) : ∀ l r : Tape, Reach (cfgR l (pw (Dt n) k r)) (cfgR (pw (Swt n) k l) r) := by
  induction k with
  | zero => intro l r; exact Reach.refl _
  | succ k ih =>
    intro l r
    have h := (right1 n l (pw (Dt n) k r)).trans' (ih (Swt n l) r)
    rw [pw_comm] at h
    exact h

theorem left_pow (n k : Nat) : ∀ l r : Tape, Reach (cfgL (pw (Swt n) k l) r) (cfgL l (pw (Dt n) k r)) := by
  induction k with
  | zero => intro l r; exact Reach.refl _
  | succ k ih =>
    intro l r
    have h := (left1 n (pw (Swt n) k l) r).trans' (ih l (Dt n r))
    rw [pw_comm] at h
    exact h

theorem pairs (n k : Nat) : ∀ l r : Tape,
    Reach (cfgR l (cons true (cons false (pw (Dt (n + 2)) (2 * k) r)))) (cfgR (pw (PLt n) k l) (cons true (cons false r))) := by
  induction k with
  | zero => intro l r; exact Reach.refl _
  | succ k ih =>
    intro l r
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [e]
    have h := (pair1 n l (pw (Dt (n + 2)) (2 * k) r)).trans' (ih (PLt n l) r)
    rw [pw_comm] at h
    exact h

theorem z_pow (k : Nat) : ∀ X Y : Tape, Reach ⟨pw (Dt 0) k Y, cons false X, .E⟩ ⟨Y, cons false (pw Zt k X), .E⟩ := by
  induction k with
  | zero => intro X Y; exact Reach.refl _
  | succ k ih =>
    intro X Y
    have h := (z1 X (pw (Dt 0) k Y)).trans' (ih (Zt X) Y)
    rw [pw_comm] at h
    exact h

theorem zj_pow (k : Nat) : ∀ l r : Tape, Reach (cfgJ (pw Zt k l) r) (cfgJ l (pw (Dt 0) k r)) := by
  induction k with
  | zero => intro l r; exact Reach.refl _
  | succ k ih =>
    intro l r
    have h := (zj1 (pw Zt k l) r).trans' (ih l (Dt 0 r))
    rw [pw_comm] at h
    exact h

/-! ## Calls -/

/-- A call: a round trip into `r` that comes back with `s` in its place. -/
def call (r s : Tape) : Prop := ∀ l, Reach (cfgR l r) (cfgL l s)

/-- `k` calls in a row. -/
inductive calls : Nat → Tape → Tape → Prop
  | zero (r : Tape) : calls 0 r r
  | succ {n : Nat} {r s t : Tape} : call r s → calls n s t → calls (n + 1) r t

theorem call_D_pow (n k : Nat) {r s : Tape} (H : call r s) : call (pw (Dt n) k r) (pw (Dt n) k s) := fun l =>
  ((right_pow n k l r).trans' (H _)).trans' (left_pow n k l s)

theorem calls_D_pow (n m : Nat) {k : Nat} {r s : Tape} (H : calls k r s) :
    calls k (pw (Dt n) m r) (pw (Dt n) m s) := by
  induction H with
  | zero r => exact calls.zero _
  | succ h _ ih => exact calls.succ (call_D_pow n m h) ih

theorem calls_D (n : Nat) {k : Nat} {r s : Tape} (H : calls k r s) : calls k (Dt n r) (Dt n s) :=
  calls_D_pow n 1 H

/-- A call at the `1` that ends the tape adds two reservoir blocks. -/
theorem call_end : call (cons true blank) (Dt 0 (Dt 0 (cons true blank))) := by
  intro l
  have h := end1 l blank
  rw [cons_false_blank, cons_false_blank, cons_false_blank] at h
  exact h

theorem calls_end (k : Nat) : calls k (cons true blank) (pw (Dt 0) (2 * k) (cons true blank)) := by
  induction k with
  | zero => exact calls.zero _
  | succ k ih =>
    have e : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [e, pw_add]
    exact calls.succ call_end (calls_D_pow 0 2 ih)

theorem call_collision0 (j : Nat) (r : Tape) :
    call (Dt j (cons true (cons false (Dt 0 (Dt 0 r))))) (Dt (j + 1) (Dt 2 (cons true (cons false r)))) := fun l =>
  ((right1 j l _).trans' (collide _ r)).trans' (leftJ j l _)

/-- `k + 1` calls turn `2 (k + 1)` reservoir blocks into `k` blocks `D 3` and one `D 2`, and add one to the word in front. -/
theorem calls_collision (k : Nat) : ∀ (j : Nat) (r : Tape),
    calls (k + 1) (Dt j (cons true (cons false (pw (Dt 0) (2 * (k + 1)) r))))
      (Dt (j + 1) (pw (Dt 3) k (Dt 2 (cons true (cons false r))))) := by
  induction k with
  | zero => intro j r; exact calls.succ (call_collision0 j r) (calls.zero _)
  | succ k ih =>
    intro j r
    have e : 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 := by omega
    rw [e]
    exact calls.succ (call_collision0 j _) (calls_D (j + 1) (ih 2 r))

theorem calls_split (a : Nat) : ∀ {b : Nat} {r s : Tape}, calls (a + b) r s → ∃ t, calls a r t ∧ calls b t s := by
  induction a with
  | zero => intro b r s H; exact ⟨r, calls.zero _, by simpa using H⟩
  | succ a ih =>
    intro b r s H
    have e : a + 1 + b = (a + b) + 1 := by omega
    rw [e] at H
    cases H with
    | succ hc ht =>
      obtain ⟨t, h1, h2⟩ := ih ht
      exact ⟨t, calls.succ hc h1, h2⟩

/-! ## Returning `PL` words -/

theorem loopL {k : Nat} {r s : Tape} (H : calls k r s) : ∀ (l : Tape) (b : Nat),
    Reach (cfgL (rep (b + 1) [true, false] (rep k [true, true, true] l)) r) (cfgL (rep (b + 1) [true, false] l) s) := by
  induction H with
  | zero r => intro l b; exact Reach.refl _
  | succ hc _ ih =>
    intro l b
    exact ((restart b _ _).trans' (hc _)).trans' (ih l b)

theorem rep3 (n : Nat) (T : Tape) :
    rep (3 * n + 1) [true, true] (cons true T) = rep (2 * n + 1) [true, true, true] T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 : 3 * (n + 1) + 1 = 3 + (3 * n + 1) := by omega
    have e2 : 2 * (n + 1) + 1 = 2 + (2 * n + 1) := by omega
    rw [e1, e2, rep_add 3 (3 * n + 1), rep_add 2 (2 * n + 1), ih]
    rfl

theorem pl_decomp (n : Nat) (l : Tape) :
    PLt (3 * n + 1) l = rep (3 * n + 5) [true, false]
      (rep (2 * n + 1) [true, true, true] (cons false (cons true (cons true (cons false (cons true l)))))) := by
  unfold PLt
  rw [rep3]

theorem returnP_L {n : Nat} {r s : Tape} (H : calls (2 * n + 1) r s) (l : Tape) :
    Reach (cfgL (PLt (3 * n + 1) l) r) (cfgJ l (Dt (3 * n + 5) s)) := by
  rw [pl_decomp]
  exact (loopL H _ (3 * n + 4)).trans' (finishP (3 * n + 4) l s)

theorem loopJ {k : Nat} {r s : Tape} (H : calls (k + 1) r s) (l : Tape) (b : Nat) :
    Reach (cfgJ (rep b [true, false] (rep (k + 1) [true, true, true] l)) r) (cfgL (rep (b + 1) [true, false] l) s) := by
  cases H with
  | succ hc ht => exact ((turnJ b _ _).trans' (hc _)).trans' (loopL ht l b)

theorem returnP_J {n : Nat} {r s : Tape} (H : calls (2 * n + 1) r s) (l : Tape) :
    Reach (cfgJ (PLt (3 * n + 1) l) r) (cfgJ l (Dt (3 * n + 6) s)) := by
  rw [pl_decomp]
  exact (loopJ H _ (3 * n + 5)).trans' (finishP (3 * n + 5) l s)

/-- A run of `k` words `PL (3n+1)` comes back as `k` blocks `D (3n+6)`, for `2n+1` calls each. -/
theorem returnsP_J (k n : Nat) : ∀ {r s : Tape}, calls (k * (2 * n + 1)) r s → ∀ l : Tape,
    Reach (cfgJ (pw (PLt (3 * n + 1)) k l) r) (cfgJ l (pw (Dt (3 * n + 6)) k s)) := by
  induction k with
  | zero =>
    intro r s H l
    rw [Nat.zero_mul] at H
    cases H
    exact Reach.refl _
  | succ k ih =>
    intro r s H l
    have e : (k + 1) * (2 * n + 1) = (2 * n + 1) + k * (2 * n + 1) := by rw [Nat.succ_mul, Nat.add_comm]
    rw [e] at H
    obtain ⟨u, hu, hv⟩ := calls_split _ H
    have h := (returnP_J hu (pw (PLt (3 * n + 1)) k l)).trans' (ih (calls_D (3 * n + 6) hv) l)
    rw [pw_comm] at h
    exact h

/-- The same from `cfgL`: the first block comes back one shorter, as the header `D (3n+5)`. -/
theorem returnsP_L (k n : Nat) {r s : Tape} (H : calls ((k + 1) * (2 * n + 1)) r s) (l : Tape) :
    Reach (cfgL (pw (PLt (3 * n + 1)) (k + 1) l) r) (cfgJ l (pw (Dt (3 * n + 6)) k (Dt (3 * n + 5) s))) := by
  have e : (k + 1) * (2 * n + 1) = (2 * n + 1) + k * (2 * n + 1) := by rw [Nat.succ_mul, Nat.add_comm]
  rw [e] at H
  obtain ⟨u, hu, hv⟩ := calls_split _ H
  exact (returnP_L hu (pw (PLt (3 * n + 1)) k l)).trans' (returnsP_J k n (calls_D (3 * n + 5) hv) l)

end H164391
