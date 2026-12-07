import Dense

/-!
# The block of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC: A-sends and E-sends for every digit row

Right of the window the tape is a row of 4-cell words, read left to right: `0110` = digit 0, `0010` = 1,
`1110` = 2, `0000` = the half digit h.  A *send* starts with the head on the first cell of the first word in state A
(*A-send*) or E (*E-send*), with any tape `L` to the left; it ends when the head steps back off the first word onto
`L`, in state B or D (`onL`, from `Dense.lean`).  For a number `v` written with `n` digits, lowest first (`num`):

* `asend`: an A-send adds 1 (if `v + 1 < 3^n`);
* `ezeros`: an E-send crosses zero digits (each becomes `1101`) and the way back restores them (`zback`);
* `esend_one`, `esend_half`, `esend_two`: at the lowest nonzero digit, 1 becomes h, h becomes 0, and 2 becomes 0
  while the number above it gains 4 (four A-sends, counted on the digit's own cells `0001 0101 1001 1101`);
* `esend`: the three together behind any number of zero digits.

So the clean-up after a transient (`Cleanup.lean`) is arithmetic on the block's number.  Kernel only.
-/

namespace H154101

open TM

/-- The word of a digit 0, 1, 2 (anything above 2 counts as 2). -/
def wd : Nat → List Bool
  | 0 => [false, true, true, false]
  | 1 => [false, false, true, false]
  | _ => [true, true, true, false]

/-- The zero digit and the half digit. -/
abbrev zw : List Bool := [false, true, true, false]
abbrev hw : List Bool := [false, false, false, false]

/-- A row of digits (lowest first) in front of `R`. -/
def blk : List Nat → Tape → Tape
  | [], R => R
  | d :: ds, R => app (wd d) (blk ds R)

@[simp] theorem blk_nil (R : Tape) : blk [] R = R := rfl
@[simp] theorem blk_cons (d : Nat) (ds : List Nat) (R : Tape) : blk (d :: ds) R = app (wd d) (blk ds R) := rfl

/-- `v` in base 3 with `n` digits, lowest first. -/
def num : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 3 :: num n (v / 3)

theorem num_succ (n v : Nat) : num (n + 1) v = v % 3 :: num n (v / 3) := rfl

/-- The way back over a word `1101` (a crossed zero digit, or a 2 crossed by a carry): it becomes `0110` again. -/
theorem ret_mark (L T : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    steps 4 (onL (app [true, false, true, true] L) T q) = some (onL L (app zw T) .B) := by
  rcases hq with rfl | rfl <;> rfl

/-- **A-send**: the number gains 1. -/
theorem asend (n : Nat) : ∀ (v : Nat) (L R : Tape), v + 1 < 3 ^ n →
    ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, blk (num n v) R, .A⟩ = some (onL L (blk (num n (v + 1)) R) q) := by
  induction n with
  | zero => intro v L R h; simp at h
  | succ n ih =>
    intro v L R h
    rw [num_succ, num_succ]
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h0 | h0 | h0
    · have e1 : (v + 1) % 3 = 1 := by omega
      have e2 : (v + 1) / 3 = v / 3 := by omega
      rw [h0, e1, e2]
      exact ⟨3, .B, Or.inl rfl, rfl⟩
    · have e1 : (v + 1) % 3 = 2 := by omega
      have e2 : (v + 1) / 3 = v / 3 := by omega
      rw [h0, e1, e2]
      exact ⟨3, .D, Or.inr rfl, rfl⟩
    · have e1 : (v + 1) % 3 = 0 := by omega
      have e2 : (v + 1) / 3 = v / 3 + 1 := by omega
      rw [h0, e1, e2]
      have hv : v / 3 + 1 < 3 ^ n := by omega
      obtain ⟨k, q, hq, hk⟩ := ih (v / 3) (app [true, false, true, true] L) R hv
      have h1 : steps 6 ⟨L, blk (2 :: num n (v / 3)) R, .A⟩ =
          some ⟨app [true, false, true, true] L, blk (num n (v / 3)) R, .A⟩ := rfl
      have h3 := ret_mark L (blk (num n (v / 3 + 1)) R) q hq
      exact ⟨6 + (k + 4), .B, Or.inl rfl, steps_seq trans h1 (steps_seq trans hk h3)⟩

/-- An E-send crosses `a` zero digits, marking each as `1101`. -/
theorem ezeros (a : Nat) (L R : Tape) :
    steps (a * 4) ⟨L, rep a zw R, .E⟩ = some ⟨rep a [true, false, true, true] L, R, .E⟩ := by
  have c : ∀ L R : Tape, steps 4 ⟨app [] L, app zw R, .E⟩ = some ⟨app [] (app [true, false, true, true] L), R, .E⟩ :=
    fun _ _ => rfl
  exact cross_r trans c a L R

/-- The way back over `a` marked zero digits restores them (and leaves in B or D). -/
theorem zback (a : Nat) : ∀ (L T : Tape) (q : St), (q = St.B ∨ q = St.D) →
    ∃ q', (q' = St.B ∨ q' = St.D) ∧ steps (a * 4) (onL (rep a [true, false, true, true] L) T q) = some (onL L (rep a zw T) q') := by
  induction a with
  | zero => intro L T q hq; exact ⟨q, hq, rfl⟩
  | succ a ih =>
    intro L T q hq
    have h1 := ret_mark (rep a [true, false, true, true] L) T q hq
    obtain ⟨q', hq', h2⟩ := ih L (app zw T) .B (Or.inl rfl)
    have e : rep a zw (app zw T) = rep (a + 1) zw T := rep_app_comm a zw T
    rw [e] at h2
    exact ⟨q', hq', steps_congr trans (by omega) (steps_seq trans h1 h2)⟩

/-- E-send at a digit 1: it becomes h. -/
theorem esend_one (L T : Tape) : steps 5 ⟨L, app (wd 1) T, .E⟩ = some (onL L (app hw T) .B) := rfl

/-- E-send at a half digit h: it becomes 0. -/
theorem esend_half (L T : Tape) : steps 5 ⟨L, app hw T, .E⟩ = some (onL L (app zw T) .B) := rfl

/-- The digit's own cells count the four A-sends: after each one the head comes back onto the digit in B or D and
is sent on again in state A. -/
theorem tally1 (L T : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    steps 5 (onL (app [true, false, false, false] L) T q) = some ⟨app [true, false, true, false] L, T, .A⟩ := by
  rcases hq with rfl | rfl <;> rfl
theorem tally2 (L T : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    steps 7 (onL (app [true, false, true, false] L) T q) = some ⟨app [true, false, false, true] L, T, .A⟩ := by
  rcases hq with rfl | rfl <;> rfl
theorem tally3 (L T : Tape) (q : St) (hq : q = .B ∨ q = .D) :
    steps 5 (onL (app [true, false, false, true] L) T q) = some ⟨app [true, false, true, true] L, T, .A⟩ := by
  rcases hq with rfl | rfl <;> rfl

/-- **E-send at a digit 2**: it becomes 0 and the number above it gains 4. -/
theorem esend_two (n v : Nat) (L R : Tape) (h : v + 4 < 3 ^ n) :
    ∃ k, steps k ⟨L, app (wd 2) (blk (num n v) R), .E⟩ = some (onL L (app zw (blk (num n (v + 4)) R)) .B) := by
  have h0 : steps 4 ⟨L, app (wd 2) (blk (num n v) R), .E⟩ =
      some ⟨app [true, false, false, false] L, blk (num n v) R, .A⟩ := rfl
  obtain ⟨k1, q1, hq1, h1⟩ := asend n v (app [true, false, false, false] L) R (by omega)
  have t1 := tally1 L (blk (num n (v + 1)) R) q1 hq1
  obtain ⟨k2, q2, hq2, h2⟩ := asend n (v + 1) (app [true, false, true, false] L) R (by omega)
  have t2 := tally2 L (blk (num n (v + 1 + 1)) R) q2 hq2
  obtain ⟨k3, q3, hq3, h3⟩ := asend n (v + 1 + 1) (app [true, false, false, true] L) R (by omega)
  have t3 := tally3 L (blk (num n (v + 1 + 1 + 1)) R) q3 hq3
  obtain ⟨k4, q4, hq4, h4⟩ := asend n (v + 1 + 1 + 1) (app [true, false, true, true] L) R (by omega)
  have t4 := ret_mark L (blk (num n (v + 1 + 1 + 1 + 1)) R) q4 hq4
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans t1 (steps_seq trans h2 (steps_seq trans t2
    (steps_seq trans h3 (steps_seq trans t3 (steps_seq trans h4 t4)))))))⟩

/-- The front of the block at an E-send: the lowest nonzero digit (1, h or 2) and the number above it. -/
inductive Lo where
  | one | half | two
  deriving DecidableEq

def low : Lo → List Bool
  | .one => wd 1
  | .half => hw
  | .two => wd 2

/-- What an E-send leaves at the front: 1 → h, h → 0, 2 → 0 (and the number above gains 4). -/
def lowAfter : Lo → List Bool
  | .one => hw
  | .half => zw
  | .two => zw

def gain : Lo → Nat
  | .two => 4
  | _ => 0

/-- **One E-send**, behind `a` zero digits: the head comes back to `L` in state B or D. -/
theorem esend (a n v : Nat) (x : Lo) (L R : Tape) (h : v + 4 < 3 ^ n) :
    ∃ k q, (q = St.B ∨ q = St.D) ∧ steps k ⟨L, rep a zw (app (low x) (blk (num n v) R)), .E⟩ =
      some (onL L (rep a zw (app (lowAfter x) (blk (num n (v + gain x)) R))) q) := by
  have h1 := ezeros a L (app (low x) (blk (num n v) R))
  have h2 : ∃ k, steps k ⟨rep a [true, false, true, true] L, app (low x) (blk (num n v) R), .E⟩ =
      some (onL (rep a [true, false, true, true] L) (app (lowAfter x) (blk (num n (v + gain x)) R)) .B) := by
    cases x with
    | one => exact ⟨5, esend_one _ _⟩
    | half => exact ⟨5, esend_half _ _⟩
    | two => exact esend_two n v _ R h
  obtain ⟨k2, h2⟩ := h2
  obtain ⟨q, hq, h3⟩ := zback a L (app (lowAfter x) (blk (num n (v + gain x)) R)) .B (Or.inl rfl)
  exact ⟨_, q, hq, steps_seq trans h1 (steps_seq trans h2 h3)⟩

end H154101
