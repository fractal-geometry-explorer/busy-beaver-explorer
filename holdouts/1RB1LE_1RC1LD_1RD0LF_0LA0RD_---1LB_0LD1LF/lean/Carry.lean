import Machine

/-!
# 1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF: the carry into the left counter moves whole blocks

Each count ends with F walking left over a run of 1s: the cells next to the engine and then the trailing 111 digits
of the left counter L (digits 000 and 111, most significant at the far left).  `carry` is the whole carry for any
length of that run: F crosses the 1s, turns at the first 0, which is the last cell of the 000 digit there, writes that
digit as 111, and D walks back right over the run, writing 0s, in 2n+7 steps.  `carry_blocks` restates it with the
run split into `c` cells next to the engine and `k` digits 111: the result has k digits 000, the 000 digit has become
111, and nothing left of that digit is read or written.  So an increment of L reads and writes only whole 3-cell
digits, and the one 0 that F reads during it has 0, 0 to its left, never the halting pattern 0, 1, 0
(`lean/Halt.lean`).
-/

namespace H51101

open TM

/-- F crosses one 1 to the left. -/
theorem f_cross1 (L R : Tape) :
    steps 1 ⟨app [true] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [true] R), .F⟩ := rfl

/-- D crosses one 1 to the right, writing 0. -/
theorem d_cross1 (L R : Tape) :
    steps 1 ⟨app [] L, app [true] R, .D⟩ = some ⟨app [] (app [false] L), R, .D⟩ := rfl

/-- The turn at the 000 digit: 6 steps. -/
theorem turn (L R : Tape) :
    steps 6 ⟨app [false, false, false] L, app [true] R, .F⟩ = some ⟨app [true, true, true] L, app [true] R, .D⟩ := rfl

/-- The carry: F on the last of n+1 ones, with a 000 digit beyond them, ends with D just past the run. -/
theorem carry (n : Nat) (L R : Tape) :
    steps (2 * n + 7) ⟨rep n [true] (app [false, false, false] L), app [true] R, .F⟩ =
      some ⟨rep (n + 1) [false] (app [true, true, true] L), R, .D⟩ := by
  have h1 := cross_l trans (s := 1) (u := [true]) (w := [true]) (v := [true]) (fun L R => f_cross1 L R) n
    (app [false, false, false] L) R
  have h2 := turn L (rep n [true] R)
  have h3 := cross_r trans (s := 1) (u := []) (w := [true]) (v := [false]) (fun L R => d_cross1 L R) (n + 1)
    (app [true, true, true] L) R
  simp only [Nat.mul_one, app_nil] at h1 h3
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  exact steps_congr trans (by omega) h123

theorem rep_three (b : Bool) (k : Nat) (s : Tape) : rep (3 * k) [b] s = rep k [b, b, b] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 + 3 * k from by omega, rep_add, ih]
    rfl

/-- The carry in digits: `c` cells of 1 next to the engine and `k` trailing digits 111 of L, then a digit 000 and the
rest `P` of L.  Afterwards the run is all 0s (`c` cells, then `k` digits 000), the 000 digit is 111, and `P` is as
before. -/
theorem carry_blocks (c k : Nat) (P R : Tape) :
    steps (2 * (c + 3 * k) + 7)
        ⟨rep c [true] (rep k [true, true, true] (app [false, false, false] P)), app [true] R, .F⟩ =
      some ⟨rep (c + 1) [false] (rep k [false, false, false] (app [true, true, true] P)), R, .D⟩ := by
  have h := carry (c + 3 * k) P R
  rw [rep_add, rep_three] at h
  rw [show c + 3 * k + 1 = (c + 1) + 3 * k from by omega, rep_add, rep_three] at h
  exact h


/-! ## The right counter: a carry through contiguous base-4 words

Z's words, left to right: `1011` = 0, `1101` = 1, `1010` = 2, `1100` = 3.  D arrives from the left at the first
word with a 1 just left of it.  It crosses the words equal to 3, leaving `0111` in each (6 steps a word), turns at the
first word below 3 and adds 1 to it (7 steps, or 15 for the digit 1), and F walks back left over the `0111` words,
writing each as `1011` = 0 (10 steps a word), ending in F on the 1 left of Z.  `zcarry` states it for any number
`j` of words equal to 3.  The only F-reads-0 in it have a 1 next to them on the left, so they are not the halting
pattern either. -/

/-- The four words of Z. -/
def zw : Nat → List Bool
  | 0 => [true, false, true, true]
  | 1 => [true, true, false, true]
  | 2 => [true, false, true, false]
  | _ => [true, true, false, false]

theorem d_cross3 (L R : Tape) :
    steps 6 ⟨app [] L, app (zw 3) R, .D⟩ = some ⟨app [] (app [true, true, true, false] L), R, .D⟩ := rfl

theorem f_back (L R : Tape) :
    steps 10 ⟨app [true, true, false, true] L, app [true] R, .F⟩ =
      some ⟨L, app [true] (app [true, false, true, true] R), .F⟩ := rfl

theorem zturn0 (L R : Tape) : steps 7 ⟨app [true] L, app (zw 0) R, .D⟩ = some ⟨L, app [true] (app (zw 1) R), .F⟩ := rfl
theorem zturn1 (L R : Tape) : steps 15 ⟨app [true] L, app (zw 1) R, .D⟩ = some ⟨L, app [true] (app (zw 2) R), .F⟩ := rfl
theorem zturn2 (L R : Tape) : steps 7 ⟨app [true] L, app (zw 2) R, .D⟩ = some ⟨L, app [true] (app (zw 3) R), .F⟩ := rfl

/-- Steps of the turn at a word with value v < 3. -/
def tz : Nat → Nat
  | 1 => 15
  | _ => 7

theorem zturn (v : Nat) (hv : v < 3) (L R : Tape) :
    steps (tz v) ⟨app [true] L, app (zw v) R, .D⟩ = some ⟨L, app [true] (app (zw (v + 1)) R), .F⟩ := by
  match v, hv with
  | 0, _ => exact zturn0 L R
  | 1, _ => exact zturn1 L R
  | 2, _ => exact zturn2 L R

/-- A count's carry through Z: `j` words equal to 3, then a word with value `v < 3`, with a 1 just left of Z. -/
theorem zcarry (j v : Nat) (hv : v < 3) (L R : Tape) :
    steps (16 * j + tz v) ⟨app [true] L, rep j (zw 3) (app (zw v) R), .D⟩ =
      some ⟨L, app [true] (rep j (zw 0) (app (zw (v + 1)) R)), .F⟩ := by
  have h1 := cross_r trans (s := 6) (u := []) (w := zw 3) (v := [true, true, true, false])
    (fun L R => d_cross3 L R) j (app [true] L) (app (zw v) R)
  simp only [app_nil] at h1
  have e : rep j [true, true, true, false] (app [true] L) = app [true] (rep j [true, true, false, true] L) :=
    (rep_rotate j [true] [true, true, false, true] [true, true, true, false] rfl L).symm
  rw [e] at h1
  have h2 := zturn v hv (rep j [true, true, false, true] L) R
  have h3 := cross_l trans (s := 10) (u := [true]) (w := [true, true, false, true]) (v := [true, false, true, true])
    (fun L R => f_back L R) j L (app (zw (v + 1)) R)
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  exact steps_congr trans (by omega) h123


/-! ## The extension: the carry out of the top word

At the right end of the tape Z ends with its words and one more cell holding 1, then blank tape.  When every word is
3, the carry runs off the top word: `zext_end` is the 43 steps at the end (with the last word left as `0111` by D),
which turn the end `1` into `0 1011` and finish the last word, and `zext` is the whole carry for any number `j + 1`
of words: all words become 0, the end becomes `0 1011`, in 16 j + 49 steps.  So the extension is a rule with Z's
length as a variable; in it F reads 0 only with a 1 next to it on the left. -/

theorem zext_end' (L : Tape) :
    steps 43 ⟨app [true, true, true, false] (app [true] L), app [true] blank, .D⟩ =
      some ⟨L, app [true] (app (zw 0) (app [false, true, false, true, true, false] blank)), .F⟩ := rfl

theorem zext_end (L : Tape) :
    steps 43 ⟨app [true, true, true, false] (app [true] L), app [true] blank, .D⟩ =
      some ⟨L, app [true] (app (zw 0) (app [false, true, false, true, true] blank)), .F⟩ := by
  have e : app [false, true, false, true, true, false] blank = app [false, true, false, true, true] blank := by
    rw [show [false, true, false, true, true, false] = [false, true, false, true, true] ++ [false] from rfl,
      ← app_app]
    congr 1
    exact cons_false_blank
  rw [← e]; exact zext_end' L

theorem zext (j : Nat) (L : Tape) :
    steps (16 * j + 49) ⟨app [true] L, rep (j + 1) (zw 3) (app [true] blank), .D⟩ =
      some ⟨L, app [true] (rep (j + 1) (zw 0) (app [false, true, false, true, true] blank)), .F⟩ := by
  have h1 := cross_r trans (s := 6) (u := []) (w := zw 3) (v := [true, true, true, false])
    (fun L R => d_cross3 L R) (j + 1) (app [true] L) (app [true] blank)
  simp only [app_nil] at h1
  have e : rep (j + 1) [true, true, true, false] (app [true] L) =
      app [true, true, true, false] (app [true] (rep j [true, true, false, true] L)) := by
    rw [rep_succ, (rep_rotate j [true] [true, true, false, true] [true, true, true, false] rfl L).symm]
  rw [e] at h1
  have h2 := zext_end (rep j [true, true, false, true] L)
  have h3 := cross_l trans (s := 10) (u := [true]) (w := [true, true, false, true]) (v := [true, false, true, true])
    (fun L R => f_back L R) j L (app (zw 0) (app [false, true, false, true, true] blank))
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  have e2 : rep j [true, false, true, true] (app (zw 0) (app [false, true, false, true, true] blank)) =
      rep (j + 1) (zw 0) (app [false, true, false, true, true] blank) := rep_app_comm j _ _
  rw [e2] at h123
  exact steps_congr trans (by omega) h123

/-- D walking left over a group `0111` (D on the 0s): four steps, nothing written. E reads the middle 1. -/
theorem d_walk (L R : Tape) :
    steps 4 ⟨app [true, true, true, false] L, app [false] R, .D⟩ =
      some ⟨L, app [false] (app [true, true, true, false] R), .D⟩ := rfl

/-- Overflow with nothing after the top word: a carry through `(1100)^k` meets blank, turns, and walks back
in D over the words it left, `(0111)^k`, ending on the 0 of the lowest one. It then keeps walking left over any
further `0111` groups. -/
theorem zwrap (k : Nat) (L : Tape) :
    steps (10 * k) ⟨L, rep k (zw 3) blank, .D⟩ =
      some ⟨L, app [false] (rep k [true, true, true, false] blank), .D⟩ := by
  have h1 := cross_r trans (s := 6) (u := []) (w := zw 3) (v := [true, true, true, false])
    (fun L R => d_cross3 L R) k L (app [false] blank)
  simp only [app_nil] at h1
  have h2 := cross_l trans (s := 4) (u := [false]) (w := [true, true, true, false]) (v := [true, true, true, false])
    (fun L R => d_walk L R) k L blank
  have h12 := steps_seq trans h1 h2
  have eb : app [false] blank = blank := cons_false_blank
  rw [eb] at h12
  exact steps_congr trans (by omega) h12

/-- A single 0 between runs of 1s, met by F walking left, moves one cell right: `1 0 1 → 1 1 0`, six steps. -/
theorem shift6 (L R : Tape) :
    steps 6 ⟨app [true] L, app [false] (app [true] R), .F⟩ = some ⟨app [true] L, app [true] (app [false] R), .F⟩ := rfl

theorem f_onto0 (L R : Tape) : steps 1 ⟨app [false] L, app [true] R, .F⟩ = some ⟨L, app [false] (app [true] R), .F⟩ := rfl

/-- F at a separator 0 with a run of `a + 1` ones to its left (then another 0): the separator moves right by one
and F walks on to the next separator, `a + 8` steps. -/
theorem sep (a : Nat) (L R : Tape) :
    steps (a + 8) ⟨rep (a + 1) [true] (app [false] L), app [false] (app [true] R), .F⟩ =
      some ⟨L, app [false] (app [true] (rep (a + 1) [true] (app [false] R))), .F⟩ := by
  have h1 := shift6 (rep a [true] (app [false] L)) R
  have h2 := cross_l trans (s := 1) (u := [true]) (w := [true]) (v := [true])
    (fun L R => f_cross1 L R) (a + 1) (app [false] L) (app [false] R)
  simp only [Nat.mul_one] at h2
  have h3 := f_onto0 L (rep (a + 1) [true] (app [false] R))
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  exact steps_congr trans (by omega) h123

/-- Runs of ones, nearest first, each followed by a separator 0: `runs [a₁, a₂, …] L` is `1^(a₁+1) 0 1^(a₂+1) 0 … L`
read leftward. -/
def runs : List Nat → Tape → Tape
  | [], L => L
  | a :: as, L => rep (a + 1) [true] (app [false] (runs as L))

/-- What the separators leave on the right after the pass. -/
def rr : List Nat → Tape → Tape
  | [], R => R
  | a :: as, R => rr as (rep (a + 1) [true] (app [false] R))

def passCost : List Nat → Nat
  | [] => 0
  | a :: as => a + 8 + passCost as

/-- The shift pass: F walking left from a separator moves every separator of the runs it crosses one cell
right, for any number of runs of any lengths. -/
theorem shift_pass (as : List Nat) (L R : Tape) :
    steps (passCost as) ⟨runs as L, app [false] (app [true] R), .F⟩ =
      some ⟨L, app [false] (app [true] (rr as R)), .F⟩ := by
  induction as generalizing R with
  | nil => rfl
  | cons a as ih =>
    have h1 := sep a (runs as L) R
    have h2 := ih (rep (a + 1) [true] (app [false] R))
    exact steps_seq trans h1 h2

/-- After `zwrap`, the walk stops in one of two ways (every wrap boundary to 1.69e34 is one of them).
A-stop: D on a 0 whose left neighbour is 0 (`0 0 [0] 1`): six steps, then F stands on a separator ready for
`shift_pass`. -/
theorem astop (L R : Tape) :
    steps 6 ⟨app [false, false] L, app [false] (app [true] R), .D⟩ =
      some ⟨L, app [false] (app [true, true, false] R), .F⟩ := rfl

/-- D-stop: the walk's D lands on a 1 of `1111 0 11`; 23 steps later F stands on a separator ready for
`shift_pass`. -/
theorem dstop (L R : Tape) :
    steps 23 ⟨L, app [true, true, true, true, false, true, true] R, .D⟩ =
      some ⟨app [true, true, true] L, app [false, true, true, false] R, .F⟩ := rfl

/-- The gap `111101` and the bit after it (`0` = 1, `1` = 0) form one binary digit of the right counter.
A carry arriving in D crosses a gap whose bit is 1 in 21 steps and goes on in D (the gap is left shifted;
the return pass, `shift_pass`, puts it back). -/
theorem gcross (L R : Tape) :
    steps 21 ⟨L, app [true, true, true, true, false, true, false] R, .D⟩ =
      some ⟨app [true, true, true, false, true, true, true] L, R, .D⟩ := rfl

/-- A carry arriving at a gap whose bit is 0 sets the bit to 1 and turns: 29 steps later F walks left. -/
theorem ginc (L R : Tape) :
    steps 29 ⟨L, app [true, true, true, true, false, true, true] R, .D⟩ =
      some ⟨app [true, true, true] L, app [true, false, true, false] R, .F⟩ := rfl

theorem tbeat (X Y : Tape) :
    steps 4 ⟨app [false] X, app [false] (app [false] Y), .D⟩ = some ⟨app [true, true, true] X, Y, .D⟩ := rfl

theorem cfix (Y W : Tape) :
    steps 8 ⟨app [false, false] Y, app (zw 0) W, .D⟩ = some ⟨Y, app [false, false] (app (zw 1) W), .D⟩ := rfl

/-- One whole count of the late regime, for any run of ones `r` at the left counter's low end and any number
`j + 1` of right-counter words at their maximum: the left counter gains 1 (its low ones become zeros and the
000 digit above them becomes 111) and the right counter gains 2 (the words read `1, 0, …, 0, v + 1` afterwards). -/
theorem count2 (r j v : Nat) (hv : v < 3) (P R : Tape) :
    steps (2 * r + 16 * (j + 1) + 23 + tz v)
      ⟨app [false] (rep r [true] (app [false, false, false] P)),
        app [false] (app [false] (rep (j + 1) (zw 3) (app (zw v) R))), .D⟩ =
      some ⟨rep (r + 1) [false] (app [true, true, true] P),
        app [false] (app [false] (app (zw 1) (rep j (zw 0) (app (zw (v + 1)) R)))), .D⟩ := by
  have h1 := tbeat (rep r [true] (app [false, false, false] P)) (rep (j + 1) (zw 3) (app (zw v) R))
  have h2 := zcarry (j + 1) v hv (app [true, true] (rep r [true] (app [false, false, false] P))) R
  have h3 := carry (r + 2) P (rep (j + 1) (zw 0) (app (zw (v + 1)) R))
  have h4 := cfix (rep (r + 1) [false] (app [true, true, true] P)) (rep j (zw 0) (app (zw (v + 1)) R))
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  have h1234 := steps_seq trans h123 h4
  exact steps_congr trans (by omega) h1234

theorem cfix2 (Y W : Tape) :
    steps 8 ⟨app [false, false] Y, app (zw 2) W, .D⟩ = some ⟨Y, app [false, false] (app (zw 3) W), .D⟩ := rfl

/-- The other late-regime count: lowest right-counter word 1 becomes 3 (right counter +2), left counter +1.
A count adds 2 to the right counter, so its lowest word is always 1 or 3 here, and `count2` and `count1`
between them cover every count of the late regime that does not overflow the right counter. -/
theorem count1 (r : Nat) (P R : Tape) :
    steps (2 * r + 38)
      ⟨app [false] (rep r [true] (app [false, false, false] P)), app [false] (app [false] (app (zw 1) R)), .D⟩ =
      some ⟨rep (r + 1) [false] (app [true, true, true] P), app [false] (app [false] (app (zw 3) R)), .D⟩ := by
  have h1 := tbeat (rep r [true] (app [false, false, false] P)) (app (zw 1) R)
  have h2 := zturn 1 (by omega) (app [true, true] (rep r [true] (app [false, false, false] P))) R
  have h3 := carry (r + 2) P (app (zw 2) R)
  have h4 := cfix2 (rep (r + 1) [false] (app [true, true, true] P)) R
  have h12 := steps_seq trans h1 h2
  have h123 := steps_seq trans h12 h3
  have h1234 := steps_seq trans h123 h4
  exact steps_congr trans (by simp [tz]; omega) h1234

end H51101
