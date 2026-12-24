import Machine

/-!
# The right side as a binary counter, and one turn of the conveyor on a word of fives

Between two rebuilds of the right side, a run of five 1s followed by its separating 0 is a binary digit: the six
cells `1 1 1 1 1 0` are the digit 0 and `1 1 1 1 1 1` the digit 1 (the separator filled in).  The head comes to a
digit from the left in state D and

* sets a clear digit and goes back left in state C (`tick_zero`);
* runs through a set digit, leaving `0 1 1 0 1 1`, and goes on to the next digit in state D (`pass_one`);
* coming back from the right in state C, turns `0 1 1 0 1 1` into the clear digit and goes on left in C (`back_one`).

So `k` digits in a row count in binary (`tick`: for every value `v` with `v + 1 < 2 ^ k`, every tape on the left and
every tape on the right), and when all are set the head runs through them (`overflow`).

With the top run of six 1s and blank tape after the digits, the first overflow is a visit to the blank end that ends
in D: the top becomes a run of eight, every digit is cleared and the head goes back left in C (`first_visit`).  The
second overflow is a visit that ends in B: the head comes back in state A and rewrites the digits on its way left
(`second_visit`).  What it leaves is the cells `1 1 0`, then the same `k` clear digits and the top run of six: the
word it started from, three cells further right.  No step of this halts.  This is the conveyor rule "top 6 on a 5"
of the README for a word of fives of any length, with nothing assumed about the tape on the left.

Every theorem is for all left tapes `L`; the proofs are six bounded runs on a window (`MR.lrun`, evaluated in the kernel)
and inductions on the number of digits.
-/

namespace H148028

open TM


/-- The digit 0: five 1s and their separator. -/
def dig0 : List Bool := [true, true, true, true, true, false]
/-- The digit 1: the separator filled in. -/
def dig1 : List Bool := [true, true, true, true, true, true]
/-- A set digit after the head has run through it in D, as it lies on the left of the head (nearest cell first):
on the tape it reads `0 1 1 0 1 1`. -/
def ovfRev : List Bool := [true, true, false, true, true, false]
/-- What the returning head in state A makes of `0 1 1 0 1 1`. -/
def shifted : List Bool := [true, true, false, true, true, true]
/-- The top after the first visit: a run of eight. -/
def top8 : List Bool := [true, true, true, true, true, true, true, true]

theorem pass_one (L R : Tape) : MR.Reach trans ⟨L, app dig1 R, .D⟩ ⟨app ovfRev L, R, .D⟩ :=
  ⟨6, (MR.lrun_sound trans 100 0 [] dig1 .D (.exR 6 ovfRev .D) rfl) L R⟩

theorem tick_zero (L R : Tape) : MR.Reach trans ⟨L, app dig0 R, .D⟩ (lcfg L (app dig1 R) .C) :=
  ⟨13, (MR.lrun_sound trans 100 0 [] dig0 .D (.exL 13 dig1 .C) rfl) L R⟩

theorem back_one (L R : Tape) : MR.Reach trans (lcfg (app ovfRev L) R .C) (lcfg L (app dig0 R) .C) :=
  ⟨8, (MR.lrun_sound trans 100 0 [true, false, true, true, false] [true] .C (.exL 8 dig0 .C) rfl) L R⟩

theorem reset_one (L R : Tape) : MR.Reach trans (lcfg (app ovfRev L) R .A) (lcfg L (app shifted R) .A) :=
  ⟨8, (MR.lrun_sound trans 100 0 [true, false, true, true, false] [true] .A (.exL 8 shifted .A) rfl) L R⟩

/-- The head runs through `k` set digits. -/
theorem pass (k : Nat) : ∀ L R : Tape, MR.Reach trans ⟨L, rep k dig1 R, .D⟩ ⟨rep k ovfRev L, R, .D⟩ := by
  induction k with
  | zero => intro L R; exact MR.Reach.refl trans _
  | succ k ih =>
    intro L R
    have h := MR.Reach.trans trans (pass_one L (rep k dig1 R)) (ih (app ovfRev L) R)
    rwa [rep_app_comm] at h

/-- The head, coming back in C, clears `k` digits it ran through. -/
theorem back (k : Nat) : ∀ L R : Tape,
    MR.Reach trans (lcfg (rep k ovfRev L) R .C) (lcfg L (rep k dig0 R) .C) := by
  induction k with
  | zero => intro L R; exact MR.Reach.refl trans _
  | succ k ih =>
    intro L R
    have h := MR.Reach.trans trans (back_one (rep k ovfRev L) R) (ih L (app dig0 R))
    rwa [rep_app_comm] at h

/-- The head, coming back in A after a visit that ended in B, rewrites `k` digits it ran through. -/
theorem reset (k : Nat) : ∀ L R : Tape,
    MR.Reach trans (lcfg (rep k ovfRev L) R .A) (lcfg L (rep k shifted R) .A) := by
  induction k with
  | zero => intro L R; exact MR.Reach.refl trans _
  | succ k ih =>
    intro L R
    have h := MR.Reach.trans trans (reset_one (rep k ovfRev L) R) (ih L (app shifted R))
    rwa [rep_app_comm] at h

/-- `k` digits holding the number `v` in binary, lowest digit first (on the left). -/
def enc : Nat → Nat → Tape → Tape
  | 0, _, R => R
  | k + 1, v, R => app (if v % 2 = 1 then dig1 else dig0) (enc k (v / 2) R)

theorem enc_zero (k : Nat) (R : Tape) : enc k 0 R = rep k dig0 R := by
  induction k with
  | zero => rfl
  | succ k ih => simp [enc, ih]

theorem enc_full (k : Nat) (R : Tape) : enc k (2 ^ k - 1) R = rep k dig1 R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 : (2 ^ (k + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    have h2 : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by rw [Nat.pow_succ]; omega
    simp [enc, h1, h2, ih]

/-- **The digits count in binary.**  One arrival of the head in state D adds 1 and sends the head back in C. -/
theorem tick (k : Nat) : ∀ (v : Nat) (L R : Tape), v + 1 < 2 ^ k →
    MR.Reach trans ⟨L, enc k v R, .D⟩ (lcfg L (enc k (v + 1) R) .C) := by
  induction k with
  | zero => intro v L R h; simp at h
  | succ k ih =>
    intro v L R h
    rw [Nat.pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · have e1 : (v + 1) % 2 = 1 := by omega
      have e2 : (v + 1) / 2 = v / 2 := by omega
      have := tick_zero L (enc k (v / 2) R)
      simpa [enc, h0, e1, e2] using this
    · have e1 : (v + 1) % 2 = 0 := by omega
      have e2 : (v + 1) / 2 = v / 2 + 1 := by omega
      have hv : v / 2 + 1 < 2 ^ k := by omega
      have h := MR.Reach.trans trans (MR.Reach.trans trans (pass_one L (enc k (v / 2) R)) (ih (v / 2) (app ovfRev L) R hv))
        (back_one L (enc k (v / 2 + 1) R))
      simpa [enc, h1, e1, e2] using h

/-- When every digit is set the head runs through all of them. -/
theorem overflow (k : Nat) (L R : Tape) : MR.Reach trans ⟨L, enc k (2 ^ k - 1) R, .D⟩ ⟨rep k ovfRev L, R, .D⟩ := by
  rw [enc_full]; exact pass k L R

theorem top6_blank : app (dig1 ++ [false, false, false]) blank = app dig1 blank := by
  rw [← app_app]; exact congrArg _ (MR.app_replicate_false_blank 3)

theorem top8_blank : app (top8 ++ [false]) blank = app top8 blank := by
  rw [← app_app]; exact congrArg _ (MR.app_replicate_false_blank 1)

/-- The top run of six, reached in D: a visit to the blank end that ends in D, and the top is a run of eight. -/
theorem top_D (L : Tape) : MR.Reach trans ⟨L, app dig1 blank, .D⟩ (lcfg L (app top8 blank) .C) := by
  have h := (MR.lrun_sound trans 100 0 [] (dig1 ++ [false, false, false]) .D (.exL 19 (top8 ++ [false]) .C)
    rfl) L blank
  rw [top6_blank, top8_blank] at h
  exact ⟨19, h⟩

theorem top9_blank : app ([true, true, false] ++ dig1 ++ [false, false]) blank = app [true, true, false] (app dig1 blank) := by
  rw [← app_app, ← app_app]; exact congrArg _ (congrArg _ (MR.app_replicate_false_blank 2))

theorem top8_blank3 : app (top8 ++ [false, false, false]) blank = app top8 blank := by
  rw [← app_app]; exact congrArg _ (MR.app_replicate_false_blank 3)

/-- The top run of eight, reached in D: a visit to the blank end that ends in B; the head comes back in A and the
top reads `1 1 0` and a run of six. -/
theorem top_B (L : Tape) :
    MR.Reach trans ⟨L, app top8 blank, .D⟩ (lcfg L (app [true, true, false] (app dig1 blank)) .A) := by
  have h := (MR.lrun_sound trans 100 0 [] (top8 ++ [false, false, false]) .D
    (.exL 19 ([true, true, false] ++ dig1 ++ [false, false]) .A) rfl) L blank
  rw [top8_blank3, top9_blank] at h
  exact ⟨19, h⟩

/-- **First overflow.**  All `k` digits set, top 6: the head visits the blank end (ending in D), the top becomes a
run of eight, all digits are cleared and the head leaves on the left in C. -/
theorem first_visit (k : Nat) (L : Tape) :
    MR.Reach trans ⟨L, rep k dig1 (app dig1 blank), .D⟩ (lcfg L (rep k dig0 (app top8 blank)) .C) :=
  MR.Reach.trans trans (MR.Reach.trans trans (pass k L _) (top_D _)) (back k L _)

/-- `(1 1 0 1 1 1)^k 1 1 0 = 1 1 0 (1 1 1 1 1 0)^k`. -/
theorem shifted_rotate (k : Nat) (R : Tape) :
    rep k shifted (app [true, true, false] R) = app [true, true, false] (rep k dig0 R) :=
  (rep_rotate k [true, true, false] dig0 shifted (by decide) R).symm

/-- **Second overflow: one turn of the conveyor.**  All `k` digits set, top 8: the head visits the blank end
(ending in B) and comes back in A.  It leaves `1 1 0`, the `k` digits cleared and the top run of six: the word of
fives with top 6 again, three cells to the right, and the head leaves on the left in A. -/
theorem second_visit (k : Nat) (L : Tape) :
    MR.Reach trans ⟨L, rep k dig1 (app top8 blank), .D⟩
      (lcfg L (app [true, true, false] (rep k dig0 (app dig1 blank))) .A) := by
  have h := MR.Reach.trans trans (MR.Reach.trans trans (pass k L _) (top_B _)) (reset k L _)
  rwa [shifted_rotate] at h

end H148028
