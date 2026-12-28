import Machine

/-!
# Two counters around the head

The tape is two binary counters around `1 0 B>`.  The file follows the one of 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---, whose table differs only
where state A reads a 1 and state F a 0.

* `Lw len k`: the left counter, `len` digits, lowest digit next to the head; read from the head outwards a digit 1 is
  `0 1` and a digit 0 is `1 1`; beyond the digits one more `1`, then blank tape.  It counts down.
* `Dg w m T`: `w` digits, lowest first, each with two 0s in front of it, then `T`.  `Ew w c T`: the digit `c % 2` and `w` more digits.
* `BC len k r`: the head in state B between the two, `r` the right side.

`Cross R N r`: the head runs over `R` and leaves `N` ones, up to a 0 with `r` behind it.  Whatever the block looks like, the effect is one count
(`swing`): the left counter loses 1, the block becomes 0s and the 0 behind it a 1.  If the left counter is 0 it is refilled (`turn`).
`Hits R N r`: the head runs up to `1 1`.  Then the block goes over to the left counter (`push`).

What is new here is the top digit of the right counter (`Top`, `E`): it can stand in its place, or one cell too low, or two.  `top_z`, `top_p1`, `top_p0`
say what happens when the count reaches it, `climb` how it moves up a place, and `trip` that a push over it ends in one long count.
-/

namespace H65140

namespace RoundMap

open TM

/-- `a` reaches `b` in at least `n` steps. -/
def ReachN (n : Nat) (a b : Config) : Prop := ∃ t, n ≤ t ∧ steps t a = some b

theorem ReachN.trans' {m n : Nat} {a b c : Config} (h1 : ReachN m a b) (h2 : ReachN n b c) : ReachN (m + n) a c := by
  obtain ⟨t1, l1, h1⟩ := h1
  obtain ⟨t2, l2, h2⟩ := h2
  exact ⟨t1 + t2, by omega, TM.steps_seq trans h1 h2⟩

theorem ReachN.mono {m n : Nat} {a b : Config} (h : ReachN m a b) (hn : n ≤ m) : ReachN n a b := by
  obtain ⟨t, l, h⟩ := h
  exact ⟨t, by omega, h⟩

theorem reachN_of {t n : Nat} {a b : Config} (h : steps t a = some b) (hn : n ≤ t) : ReachN n a b := ⟨t, hn, h⟩

theorem pow_succ' (w : Nat) : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Moves of the head through a block -/

theorem rep_three (b : Bool) (n : Nat) (s : Tape) : rep n [b, b, b] s = rep (3 * n) [b] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega]; rfl

theorem rep_two (b : Bool) (n : Nat) (s : Tape) : rep n [b, b] s = rep (2 * n) [b] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; rfl

theorem rep_one_cons (b : Bool) (n : Nat) (s : Tape) : rep n [b] (cons b s) = cons b (rep n [b] s) :=
  rep_app_comm n [b] s

/-- Two 0s. -/
def z2 (T : Tape) : Tape := cons false (cons false T)

/-- One cell of a block to the left: `D` on a 1 with a 0 behind it. -/
theorem D_left (R : Tape) : ∀ (n : Nat) (L : Tape),
    steps (3 * n) ⟨rep n [true] L, cons true (cons false R), .D⟩ = some ⟨L, cons true (cons false (rep n [true] R)), .D⟩
  | 0, _ => rfl
  | n + 1, L => by
    refine TM.steps_congr trans (a := 3 * n + 3) (by omega) ?_
    rw [show rep (n + 1) [true] L = rep n [true] (cons true L) from (rep_one_cons _ _ _).symm]
    refine TM.steps_seq trans (D_left R n (cons true L)) ?_
    rfl

/-- `D` turns at the 0 left of the block: a `1 1 0` stays behind, the head goes right. -/
theorem D_turn (L R : Tape) :
    steps 6 ⟨cons false L, cons true (cons false R), .D⟩ = some ⟨cons false (cons true (cons true L)), R, .B⟩ := rfl

theorem C_left (n : Nat) (L R : Tape) :
    steps n ⟨rep n [true] L, cons true R, .C⟩ = some ⟨L, cons true (rep n [false] R), .C⟩ :=
  TM.steps_congr trans (Nat.mul_one n)
    (cross_l trans (u := [true]) (w := [true]) (v := [false]) (s := 1) (fun _ _ => rfl) n L R)

theorem B_pairs (n : Nat) (L R : Tape) :
    steps (n * 2) ⟨L, rep (2 * n) [true] R, .B⟩ = some ⟨rep n [false, true] L, R, .B⟩ := by
  rw [← rep_two]
  exact cross_r trans (u := []) (w := [true, true]) (v := [false, true]) (s := 2) (fun _ _ => rfl) n L R

theorem B_ones (n : Nat) (L R : Tape) :
    steps (n * 3) ⟨L, rep n [true, false, false] R, .B⟩ = some ⟨rep (3 * n) [true] L, R, .B⟩ := by
  rw [← rep_three]
  exact cross_r trans (u := []) (w := [true, false, false]) (v := [true, true, true]) (s := 3) (fun _ _ => rfl) n L R

/-- `s` pairs behind a `0 1`. -/
theorem pairs (n : Nat) (L R : Tape) :
    steps (n * 2) ⟨cons false (cons true L), rep (2 * n) [true] R, .B⟩
      = some ⟨cons false (cons true (rep n [false, true] L)), R, .B⟩ := by
  have h := B_pairs n (cons false (cons true L)) R
  rw [show rep n [false, true] (cons false (cons true L)) = cons false (cons true (rep n [false, true] L)) from
    rep_app_comm n [false, true] L] at h
  exact h

/-- `D` crosses `n` cells of a block, turns at the 0 left of it, and `B` comes back over `2 s` cells. -/
theorem back (n s : Nat) (L R R' : Tape) (h : rep n [true] R = rep (2 * s) [true] R') :
    steps (3 * n + 6 + s * 2) ⟨rep n [true] (cons false L), cons true (cons false R), .D⟩
      = some ⟨cons false (cons true (rep s [false, true] (cons true L))), R', .B⟩ := by
  refine TM.steps_seq trans (TM.steps_seq trans (D_left R n _) (D_turn _ _)) ?_
  rw [h]
  exact pairs s _ _

/-- `B` runs over `R`, writes `N` ones and stands before a 0 with `r` behind it. -/
def Cross (R : Tape) (N : Nat) (r : Tape) : Prop := ∀ L : Tape, steps N ⟨L, R, .B⟩ = some ⟨rep N [true] L, cons false r, .B⟩

/-- `B` runs over `R`, writes `N` ones and stands before `1 1 0 0 r`. -/
def Hits (R : Tape) (N : Nat) (r : Tape) : Prop :=
  ∀ L : Tape, steps N ⟨L, R, .B⟩ = some ⟨rep N [true] L, cons true (cons true (z2 r)), .B⟩

/-- What `B` does on a block of 1s with gaps, in front of anything. -/
theorem run_more {X R : Tape} {a N : Nat} {r : Tape} {q : St} (h : ∀ L : Tape, steps a ⟨L, X, .B⟩ = some ⟨rep a [true] L, R, .B⟩)
    (h2 : ∀ L : Tape, steps N ⟨L, R, .B⟩ = some ⟨rep N [true] L, r, q⟩) (L : Tape) :
    steps (a + N) ⟨L, X, .B⟩ = some ⟨rep (a + N) [true] L, r, q⟩ := by
  refine TM.steps_seq trans (h L) ((h2 _).trans ?_)
  rw [Nat.add_comm a N, TM.rep_add]

theorem ones_run (t : Nat) (R L : Tape) : steps (3 * t) ⟨L, rep t [true, false, false] R, .B⟩ = some ⟨rep (3 * t) [true] L, R, .B⟩ :=
  TM.steps_congr trans (Nat.mul_comm t 3) (B_ones t L R)

theorem gap_run (R L : Tape) : steps 5 ⟨L, cons true (cons false (cons true (z2 R))), .B⟩ = some ⟨rep 5 [true] L, R, .B⟩ := rfl

theorem gap2_run (R L : Tape) :
    steps 7 ⟨L, cons true (cons false (cons true (cons false (cons true (z2 R))))), .B⟩ = some ⟨rep 7 [true] L, R, .B⟩ := rfl

theorem Cross.zero (r : Tape) : Cross (cons false r) 0 r := fun _ => rfl

theorem Cross.ones {R r : Tape} {N : Nat} (t : Nat) (h : Cross R N r) : Cross (rep t [true, false, false] R) (3 * t + N) r :=
  run_more (ones_run t R) h

theorem Cross.gap {R r : Tape} {N : Nat} (h : Cross R N r) : Cross (cons true (cons false (cons true (z2 R)))) (5 + N) r :=
  run_more (gap_run R) h

theorem Cross.gap2 {R r : Tape} {N : Nat} (h : Cross R N r) :
    Cross (cons true (cons false (cons true (cons false (cons true (z2 R)))))) (7 + N) r :=
  run_more (gap2_run R) h

theorem Hits.zero (r : Tape) : Hits (cons true (cons true (z2 r))) 0 r := fun _ => rfl

theorem Hits.ones {R r : Tape} {N : Nat} (t : Nat) (h : Hits R N r) : Hits (rep t [true, false, false] R) (3 * t + N) r :=
  run_more (ones_run t R) h

theorem Hits.gap {R r : Tape} {N : Nat} (h : Hits R N r) : Hits (cons true (cons false (cons true (z2 R)))) (5 + N) r :=
  run_more (gap_run R) h

/-- Over a block, and back to the `1` left of the head's `0`. -/
theorem into {R r : Tape} {N : Nat} (h : Cross R N r) (Y : Tape) :
    steps (2 * N + 2) ⟨cons false (cons true Y), R, .B⟩ = some ⟨Y, cons true (cons false (rep N [false] (cons true r))), .D⟩ := by
  refine TM.steps_congr trans (a := N + (N + 2)) (by omega) (TM.steps_seq trans (h _) ?_)
  cases N with
  | zero => rfl
  | succ n =>
    refine TM.steps_congr trans (a := 1 + (n + 2)) (by omega)
      (TM.steps_seq trans (c' := ⟨rep n [true] (cons false (cons true Y)), cons true (cons true r), .C⟩) rfl ?_)
    refine TM.steps_seq trans (C_left n _ _) ?_
    rfl

/-- One count: the left counter loses 1, the block becomes 0s and the 0 behind it a 1. -/
theorem cyc {R r : Tape} {N : Nat} (h : Cross R N r) (a : Nat) (l : Tape) :
    steps (8 * a + 2 * N + 8) ⟨cons false (cons true (rep a [true, true] (cons false (cons true l)))), R, .B⟩
      = some ⟨cons false (cons true (rep a [false, true] (cons true (cons true l)))), rep N [false] (cons true r), .B⟩ := by
  refine TM.steps_congr trans (a := (2 * N + 2) + (3 * (2 * a) + 6 + a * 2)) (by omega) (TM.steps_seq trans (into h _) ?_)
  rw [rep_two]
  exact back (2 * a) a _ _ _ rfl

/-- The left counter is 0: it is refilled, and the right one, plus one, gets a digit 1 in front. -/
theorem turn {R r : Tape} {N : Nat} (h : Cross R N r) (L : Nat) :
    steps (8 * L + 2 * N + 11) ⟨cons false (cons true (rep L [true, true] (cons true blank))), R, .B⟩
      = some ⟨cons false (cons true (rep L [false, true] (cons true blank))), cons true (rep N [false] (cons true r)), .B⟩ := by
  refine TM.steps_congr trans (a := (2 * N + 2) + (3 * (2 * L + 1) + 6 + L * 2)) (by omega) (TM.steps_seq trans (into h _) ?_)
  rw [rep_two, show rep (2 * L) [true] (cons true blank) = rep (2 * L + 1) [true] (cons false blank) by
    rw [cons_false_blank]; exact rep_one_cons _ _ _]
  exact back (2 * L + 1) L _ _ _ (rep_one_cons _ _ _).symm

/-- A block in front of `1 1` goes over to the left counter. -/
theorem push {R r : Tape} {N : Nat} (H : Hits R N r) (s : Nat) (l R' : Tape)
    (e : rep N [true] (cons true (cons false r)) = rep (2 * s) [true] R') :
    steps (4 * N + 10 + s * 2) ⟨cons false (cons true l), R, .B⟩
      = some ⟨cons false (cons true (rep s [false, true] (cons true (cons true l)))), R', .B⟩ := by
  refine TM.steps_congr trans (a := N + (4 + (3 * N + 6 + s * 2))) (by omega) (TM.steps_seq trans (H _) ?_)
  refine TM.steps_seq trans (c' := ⟨rep N [true] (cons false (cons true l)),
    cons true (cons false (cons true (cons false r))), .D⟩) rfl ?_
  exact back N s _ _ _ e

/-! ## The counters as numbers -/

def Lw : Nat → Nat → Tape
  | 0, _ => cons true blank
  | n + 1, k => cons (k % 2 == 0) (cons true (Lw n (k / 2)))

def Ew : Nat → Nat → Tape → Tape
  | 0, c, T => cons (c % 2 == 1) T
  | w + 1, c, T => cons (c % 2 == 1) (z2 (Ew w (c / 2) T))

def rc (m : Nat) : Tape := Ew m m blank

def BC (len k : Nat) (r : Tape) : Config := ⟨cons false (cons true (Lw len k)), r, .B⟩

/-- The left counter at 0, `v` on the right. -/
def Z (L v : Nat) : Config := BC L 0 (rc v)

theorem Lw_dec : ∀ (len k : Nat), k + 1 < 2 ^ len → ∃ a l,
    Lw len (k + 1) = rep a [true, true] (cons false (cons true l)) ∧
      Lw len k = rep a [false, true] (cons true (cons true l))
  | 0, k, h => by simp at h
  | len + 1, k, h => by
    rw [pow_succ'] at h
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · refine ⟨0, Lw len (k / 2), ?_, ?_⟩
      · simp [Lw, show (k + 1) % 2 = 1 by omega, show (k + 1) / 2 = k / 2 by omega]
      · simp [Lw, hk]
    · obtain ⟨a, l, h1, h2⟩ := Lw_dec len (k / 2) (by omega)
      refine ⟨a + 1, l, ?_, ?_⟩
      · simp only [Lw, show (k + 1) % 2 = 0 by omega, show (k + 1) / 2 = k / 2 + 1 by omega, h1]; rfl
      · simp only [Lw, hk, h2]; rfl

theorem Lw_zero : ∀ len : Nat, Lw len 0 = rep len [true, true] (cons true blank)
  | 0 => rfl
  | len + 1 => by simp only [Lw, Nat.zero_div, Lw_zero len]; rfl

/-- `s` digits 1 below the digits of `k`. -/
theorem Lw_ones (len k : Nat) : ∀ s : Nat, Lw (len + s) ((k + 1) * 2 ^ s - 1) = rep s [false, true] (Lw len k)
  | 0 => by simp
  | s + 1 => by
    have hp : 0 < (k + 1) * 2 ^ s := Nat.mul_pos (by omega) (Nat.two_pow_pos s)
    have e : (k + 1) * 2 ^ (s + 1) = 2 * ((k + 1) * 2 ^ s) := by rw [pow_succ', Nat.mul_left_comm]
    rw [show len + (s + 1) = (len + s) + 1 by omega, e]
    simp only [Lw, show (2 * ((k + 1) * 2 ^ s) - 1) % 2 = 1 by omega,
      show (2 * ((k + 1) * 2 ^ s) - 1) / 2 = (k + 1) * 2 ^ s - 1 by omega, Lw_ones len k s]
    rfl

theorem Lw_full (len : Nat) : Lw len (2 ^ len - 1) = rep len [false, true] (cons true blank) := by
  have := Lw_ones 0 0 len
  rwa [Nat.zero_add, Nat.zero_add, Nat.one_mul] at this

theorem le_push {len D : Nat} (s : Nat) (h : D < 2 ^ len) : (2 * D + 1) * 2 ^ s + 2 ^ s ≤ 2 ^ (len + 1 + s) := by
  have := Nat.mul_le_mul_right (2 ^ s) (show 2 * D + 1 + 1 ≤ 2 ^ (len + 1) by rw [pow_succ']; omega)
  rwa [← Nat.pow_add, Nat.add_mul _ 1, Nat.one_mul] at this

/-- `s` digits 1, a digit 0, the digits of `2^len - 1 - D`. -/
theorem Lw_push (len D s : Nat) (h : D < 2 ^ len) :
    Lw (len + 1 + s) (2 ^ (len + 1 + s) - 1 - (2 * D + 1) * 2 ^ s)
      = rep s [false, true] (cons true (cons true (Lw len (2 ^ len - 1 - D)))) := by
  have e : 2 ^ (len + 1 + s) - 1 - (2 * D + 1) * 2 ^ s = (2 * (2 ^ len - 1 - D) + 1) * 2 ^ s - 1 := by
    rw [show 2 * (2 ^ len - 1 - D) + 1 = 2 ^ (len + 1) - (2 * D + 1) by rw [pow_succ']; omega, Nat.sub_mul, ← Nat.pow_add]
    omega
  rw [e, Lw_ones]
  simp only [Lw, show 2 * (2 ^ len - 1 - D) % 2 = 0 by omega, show 2 * (2 ^ len - 1 - D) / 2 = 2 ^ len - 1 - D by omega]
  rfl

theorem Lw_zeros (len k : Nat) : ∀ s : Nat, Lw (len + s) (k * 2 ^ s) = rep s [true, true] (Lw len k)
  | 0 => by simp
  | s + 1 => by
    rw [← Nat.add_assoc, pow_succ', Nat.mul_left_comm]
    simp only [Lw, Nat.mul_mod_right, Nat.mul_div_right _ (show 0 < 2 by omega), Lw_zeros len k s]
    rfl

/-- `s` digits 0, a digit 1, the digits of `2^len - 1 - D`. -/
theorem Lw_pushz (len D s : Nat) (h : D < 2 ^ len) :
    Lw (len + 1 + s) (2 ^ (len + 1 + s) - (2 * D + 1) * 2 ^ s)
      = rep s [true, true] (cons false (cons true (Lw len (2 ^ len - 1 - D)))) := by
  have e : 2 ^ (len + 1 + s) - (2 * D + 1) * 2 ^ s = (2 * (2 ^ len - 1 - D) + 1) * 2 ^ s := by
    rw [show 2 * (2 ^ len - 1 - D) + 1 = 2 ^ (len + 1) - (2 * D + 1) by rw [pow_succ']; omega, Nat.sub_mul, ← Nat.pow_add]
  rw [e, Lw_zeros]
  simp only [Lw, show (2 * (2 ^ len - 1 - D) + 1) % 2 = 1 by omega,
    show (2 * (2 ^ len - 1 - D) + 1) / 2 = 2 ^ len - 1 - D by omega]
  rfl

theorem Ew_inc : ∀ (w c : Nat) (T : Tape), c + 1 < 2 ^ (w + 1) → ∃ t z,
    Ew w c T = rep t [true, false, false] (cons false z) ∧
      Ew w (c + 1) T = rep t [false, false, false] (cons true z)
  | 0, c, T, h => by
    obtain rfl : c = 0 := by simp at h; omega
    exact ⟨0, T, rfl, rfl⟩
  | w + 1, c, T, h => by
    rw [pow_succ'] at h
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · refine ⟨0, z2 (Ew w (c / 2) T), ?_, ?_⟩
      · simp [Ew, hc]
      · simp [Ew, show (c + 1) % 2 = 1 by omega, show (c + 1) / 2 = c / 2 by omega]
    · obtain ⟨t, z, h1, h2⟩ := Ew_inc w (c / 2) T (by omega)
      refine ⟨t + 1, z, ?_, ?_⟩
      · simp only [Ew, hc, h1]; rfl
      · simp only [Ew, show (c + 1) % 2 = 0 by omega, show (c + 1) / 2 = c / 2 + 1 by omega, h2]; rfl

theorem Ew_full (T : Tape) : ∀ w : Nat,
    Ew w (2 ^ (w + 1) - 1) T = rep w [true, false, false] (cons true T)
  | 0 => rfl
  | w + 1 => by
    have h := pow_succ' (w + 1)
    have h2 := Nat.two_pow_pos (w + 1)
    simp only [Ew, show (2 ^ (w + 1 + 1) - 1) % 2 = 1 by omega,
      show (2 ^ (w + 1 + 1) - 1) / 2 = 2 ^ (w + 1) - 1 by omega, Ew_full T w]
    rfl

theorem z2_blank : z2 blank = blank := by unfold z2; simp only [cons_false_blank]

theorem rep_false_blank : ∀ n : Nat, rep n [false] blank = blank
  | 0 => rfl
  | n + 1 => by rw [rep_succ, rep_false_blank n]; exact cons_false_blank

theorem Ew_zero (T : Tape) : ∀ i : Nat, Ew i 0 T = cons false (rep i [false, false, false] T)
  | 0 => rfl
  | i + 1 => by simp only [Ew, Nat.zero_div, Ew_zero T i]; rfl

theorem Ew_one (T : Tape) : ∀ i : Nat, Ew i 1 T = cons true (rep i [false, false, false] T)
  | 0 => rfl
  | i + 1 => by simp only [Ew, show 1 / 2 = 0 from rfl, Ew_zero]; rfl

theorem rot0 (i : Nat) (T : Tape) : cons false (rep i [false, false, false] T) = rep i [false, false, false] (cons false T) :=
  rep_rotate i [false] [false, false, false] [false, false, false] rfl T

theorem zeros1 (a : Nat) (X : Tape) : rep (3 * a + 1) [false] X = Ew a 0 X := by
  rw [Ew_zero, rep_three]; rfl

theorem zeros2 (a : Nat) (X : Tape) : rep (3 * a + 2) [false] X = Ew a 0 (cons false X) := by
  rw [Ew_zero, rep_three, rep_one_cons]; rfl

/-- `w` digits of `m`, lowest first, each with two 0s in front of it, then `T`. -/
def Dg : Nat → Nat → Tape → Tape
  | 0, _, T => T
  | w + 1, m, T => z2 (Ew w m T)

theorem Ew_eq : ∀ (w c : Nat) (T : Tape), Ew w c T = cons (c % 2 == 1) (Dg w (c / 2) T)
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem Ew_low (T : Tape) (m : Nat) : ∀ (i W : Nat), Ew (i + W) ((2 * m + 1) * 2 ^ i) T = rep i [false, false, false] (cons true (Dg W m T))
  | 0, W => by
    rw [Nat.pow_zero, Nat.mul_one, Nat.zero_add, Ew_eq, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]; rfl
  | i + 1, W => by
    rw [pow_succ', Nat.mul_left_comm, show i + 1 + W = (i + W) + 1 by omega, Ew, Nat.mul_mod_right,
      Nat.mul_div_right _ (by omega), Ew_low T m i W]; rfl

/-- The digits of a number with a digit 0: ones, the 0, the rest. -/
theorem Dg_split (T : Tape) : ∀ (W m : Nat), m < 2 ^ W → m = 2 ^ W - 1 ∨ ∃ t m2 W2, W = t + 1 + W2 ∧ m2 < 2 ^ W2 ∧
    m + 1 = (2 * m2 + 1) * 2 ^ t ∧ cons true (Dg W m T) = rep (t + 1) [true, false, false] (cons false (Dg W2 m2 T))
  | 0, m, h => by left; simpa using h
  | W + 1, m, h => by
    rw [pow_succ'] at h ⊢
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · right
      refine ⟨0, m / 2, W, by omega, by omega, by omega, ?_⟩
      rw [Dg, Ew_eq, hm]; rfl
    · rcases Dg_split T W (m / 2) (by omega) with h1 | ⟨t, m2, W2, h1, h2, h3, h4⟩
      · left; omega
      · right
        refine ⟨t + 1, m2, W2, by omega, h2, by rw [pow_succ', Nat.mul_left_comm, ← h3]; omega, ?_⟩
        rw [Dg, Ew_eq, hm, show ((1 : Nat) == 1) = true from rfl, h4]; rfl

theorem Dg_ones (T : Tape) : ∀ W : Nat, cons true (Dg W (2 ^ W - 1) T) = rep W [true, false, false] (cons true T)
  | 0 => rfl
  | W + 1 => by
    have h := pow_succ' W
    have := Nat.two_pow_pos W
    rw [Dg, Ew_eq, show (2 ^ (W + 1) - 1) % 2 = 1 by omega, show (2 ^ (W + 1) - 1) / 2 = 2 ^ W - 1 by omega,
      show ((1 : Nat) == 1) = true from rfl, Dg_ones T W]; rfl

/-! ## Runs of counts -/

theorem one_count {R r : Tape} {N : Nat} (h : Cross R N r) (len k : Nat) (hk : k < 2 ^ len) (h1 : 1 ≤ k) :
    ReachN 1 (BC len k R) (BC len (k - 1) (rep N [false] (cons true r))) := by
  obtain ⟨a, l, e1, e2⟩ := Lw_dec len (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at e1
  unfold BC
  rw [e1, e2]
  exact reachN_of (cyc h a l) (by omega)

theorem count1 (len k w c : Nat) (T : Tape) (hk : k + 1 < 2 ^ len) (hc : c + 1 < 2 ^ (w + 1)) :
    ReachN 1 (BC len (k + 1) (Ew w c T)) (BC len k (Ew w (c + 1) T)) := by
  obtain ⟨t, z, h3, h4⟩ := Ew_inc w c T hc
  rw [h3, h4, rep_three]
  have := one_count ((Cross.zero z).ones t) len (k + 1) hk (by omega)
  exact this

theorem counts (len k w c : Nat) (T : Tape) : ∀ n : Nat, k + n < 2 ^ len → c + n < 2 ^ (w + 1) →
    ReachN n (BC len (k + n) (Ew w c T)) (BC len k (Ew w (c + n) T))
  | 0, _, _ => ⟨0, by omega, rfl⟩
  | n + 1, hk, hc => by
    have h1 := counts len (k + 1) w c T n (by omega) (by omega)
    have h2 := count1 len k w (c + n) T (by omega) (by omega)
    rw [show k + 1 + n = k + (n + 1) by omega] at h1
    exact h1.trans' h2

/-- Counts until the `w + 1` digits are all 1. -/
theorem fill (len k w c : Nat) (T : Tape) (hk : k < 2 ^ len) (hc : c < 2 ^ (w + 1)) (h : 2 ^ (w + 1) - 1 - c ≤ k) :
    ReachN 0 (BC len k (Ew w c T)) (BC len (k - (2 ^ (w + 1) - 1 - c)) (rep w [true, false, false] (cons true T))) := by
  have h1 := counts len (k - (2 ^ (w + 1) - 1 - c)) w c T (2 ^ (w + 1) - 1 - c) (by omega) (by omega)
  rw [show k - (2 ^ (w + 1) - 1 - c) + (2 ^ (w + 1) - 1 - c) = k by omega,
    show c + (2 ^ (w + 1) - 1 - c) = 2 ^ (w + 1) - 1 by omega, Ew_full] at h1
  exact h1.mono (Nat.zero_le _)

/-- Counts until the left counter is 0. -/
theorem drain (len k w c : Nat) (T : Tape) (hk : k < 2 ^ len) (h : c + k < 2 ^ (w + 1)) :
    ReachN k (BC len k (Ew w c T)) (BC len 0 (Ew w (c + k) T)) := by
  have h1 := counts len 0 w c T k (by omega) h
  rwa [Nat.zero_add] at h1

/-! ## The gap goes up -/

/-- `h + 1` digits 1, a gap one 0 shorter than usual, a digit 1, and `W` digits of `m`. -/
def GF (h W m : Nat) (T : Tape) : Tape := rep h [true, false, false] (cons true (cons false (cons true (Dg W m T))))

/-- **All passes over the gap at once**, until everything below `T` is 1.  The gap is then somewhere among these digits. -/
theorem chain (T : Tape) (W : Nat) : ∀ (h m len k : Nat), m < 2 ^ W → k < 2 ^ len → 2 ^ (h + W + 2) ≤ k + 2 ^ (h + 2) * (m + 1) →
    ∃ H J k', H + J = h + W ∧ (1 ≤ W → 2 ^ (W - 1) ≤ m → 1 ≤ J) ∧ k' + 2 ^ (h + W + 2) = k + 2 ^ (h + 2) * (m + 1) ∧
      ReachN 0 (BC len k (GF h W m T)) (BC len k' (GF H J (2 ^ J - 1) T)) := by
  induction W using Nat.strongRecOn with
  | ind W ih =>
    intro h m len k hm hk hn
    rcases Dg_split T W m hm with rfl | ⟨t, m2, W2, rfl, h2, h3, h4⟩
    · refine ⟨h, W, k, rfl, fun a _ => a, ?_, ⟨0, by omega, rfl⟩⟩
      have := Nat.two_pow_pos W
      rw [show 2 ^ W - 1 + 1 = 2 ^ W by omega, ← Nat.pow_add, show h + 2 + W = h + W + 2 by omega]
    · have E1 : 2 ^ (h + 2) * (m + 1) = 2 * (2 ^ (h + t + 2) * m2) + 2 ^ (h + t + 2) := by
        rw [h3, show h + t + 2 = (h + 2) + t by omega, Nat.pow_add 2 (h + 2) t]; grind
      have E2 : 2 ^ (h + (t + 1 + W2) + 2) = 2 * (2 ^ (h + t + 2) * 2 ^ W2) := by
        rw [← Nat.pow_add, ← pow_succ']; congr 1; omega
      have E3 : 2 ^ (h + t + 2) * (m2 + 1) ≤ 2 ^ (h + t + 2) * 2 ^ W2 := Nat.mul_le_mul_left _ h2
      rw [Nat.mul_succ] at E3
      have hp := Nat.two_pow_pos (h + t + 2)
      have hx : GF h (t + 1 + W2) m T = rep h [true, false, false]
          (cons true (cons false (cons true (z2 (rep t [true, false, false] (cons false (Dg W2 m2 T))))))) := by
        unfold GF; rw [h4]; rfl
      have c1 := one_count (((Cross.zero (Dg W2 m2 T)).ones t).gap.ones h) len k hk (by omega)
      rw [← hx, show 3 * h + (5 + (3 * t + 0)) = 3 * (h + t + 1) + 2 by omega, zeros2] at c1
      have c2 := fill len (k - 1) (h + t + 1) 0 (cons false (cons true (Dg W2 m2 T))) (by omega) (Nat.two_pow_pos _)
        (by rw [show h + t + 1 + 1 = h + t + 2 by omega]; omega)
      rw [show h + t + 1 + 1 = h + t + 2 by omega] at c2
      have E4 : 2 ^ (h + t + 1 + 2) * (m2 + 1) = 2 * (2 ^ (h + t + 2) * m2) + 2 * 2 ^ (h + t + 2) := by
        rw [show h + t + 1 + 2 = (h + t + 2) + 1 by omega, pow_succ' (h + t + 2)]; grind
      have E5 : 2 ^ (h + t + 1 + W2 + 2) = 2 * (2 ^ (h + t + 2) * 2 ^ W2) := by
        rw [← E2]; congr 1; omega
      obtain ⟨H, J, k', a1, a2, a3, a4⟩ := ih W2 (by omega) (h + t + 1) m2 len (k - 1 - (2 ^ (h + t + 2) - 1 - 0)) h2 (by omega) (by omega)
      refine ⟨H, J, k', by omega, ?_, by omega, ((c1.trans' c2).trans' a4).mono (Nat.zero_le _)⟩
      intro _ hb
      rw [show t + 1 + W2 - 1 = t + W2 by omega, Nat.pow_add] at hb
      have hb2 : 2 ^ t * 2 ^ W2 < 2 ^ t * (2 * m2 + 1) := by rw [Nat.mul_comm (2 ^ t) (2 * m2 + 1), ← h3]; omega
      have hb3 := Nat.lt_of_mul_lt_mul_left hb2
      cases W2 with
      | zero => simp at hb3 h2; omega
      | succ W2 =>
        rw [pow_succ'] at hb3
        exact a2 (by omega) (by rw [show W2 + 1 - 1 = W2 by omega]; omega)

/-! ## The top digit -/

/-- What is above the lower digits: a digit 1 in its place, or one place too low, or two. -/
inductive Top where
  | z | p1 | p0
  deriving DecidableEq, Repr

def E : Top → Tape
  | .z => z2 (cons true blank)
  | .p1 => cons false (cons true blank)
  | .p0 => cons true blank

theorem blank3 : blank = z2 (cons false blank) := by unfold z2; simp only [cons_false_blank]

theorem top_z (H J len k : Nat) (hk : k < 2 ^ len) (h1 : 1 ≤ k) :
    ReachN 1 (BC len k (GF H J (2 ^ J - 1) (E .z))) (BC len (k - 1) (Ew (H + J + 2) 0 (E .p1))) := by
  have hx : GF H J (2 ^ J - 1) (E .z) = rep H [true, false, false] (cons true (cons false (cons true (z2
      (rep (J + 1) [true, false, false] (cons false blank)))))) := by
    unfold GF
    rw [Dg_ones]
    have e : cons true (E .z) = rep 2 [true, false, false] (cons false blank) := by
      show cons true (z2 (cons true blank)) = cons true (z2 (cons true (z2 (cons false blank))))
      rw [← blank3]
    rw [e, ← TM.rep_add]; rfl
  have c1 := one_count (((Cross.zero blank).ones (J + 1)).gap.ones H) len k hk h1
  rwa [← hx, show 3 * H + (5 + (3 * (J + 1) + 0)) = 3 * (H + J + 2) + 2 by omega, zeros2] at c1

theorem top_p1 (H J len k : Nat) (hk : k < 2 ^ len) (h1 : 1 ≤ k) :
    ReachN 1 (BC len k (GF H J (2 ^ J - 1) (E .p1))) (BC len (k - 1) (Ew (H + J + 2) 0 (E .p0))) := by
  have e : cons true (E .p1) = cons true (cons false (cons true (z2 (cons false blank)))) := by
    rw [← blank3]; rfl
  unfold GF
  rw [Dg_ones, e]
  cases J with
  | zero =>
    have c1 := one_count ((Cross.zero blank).gap2.ones H) len k hk h1
    rwa [show 3 * H + (7 + 0) = 3 * (H + 0 + 2) + 1 by omega, zeros1] at c1
  | succ J =>
    have c1 := one_count (((Cross.zero blank).gap.ones J).gap.ones H) len k hk h1
    rwa [show 3 * H + (5 + (3 * J + (5 + 0))) = 3 * (H + (J + 1) + 2) + 1 by omega, zeros1] at c1

theorem top_p0 (H J : Nat) (h : 1 ≤ J) : Hits (GF H J (2 ^ J - 1) (E .p0)) (3 * (H + J) + 2) blank := by
  unfold GF
  rw [Dg_ones]
  obtain ⟨J, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  have e : cons true (E .p0) = cons true (cons true (z2 blank)) := by rw [z2_blank]; rfl
  rw [e, show 3 * (H + (J + 1)) + 2 = 3 * H + (5 + (3 * J + 0)) by omega]
  exact ((Hits.zero blank).ones J).gap.ones H

theorem full_p0 (n : Nat) : Hits (rep n [true, false, false] (cons true (E .p0))) (3 * n) blank := by
  have e : cons true (E .p0) = cons true (cons true (z2 blank)) := by rw [z2_blank]; rfl
  rw [e]
  exact (Hits.zero blank).ones n

/-- The left counter after a push, as a number. -/
theorem push_num {R r : Tape} {N : Nat} (H : Hits R N r) (len k : Nat) (hk : k < 2 ^ len) :
    ReachN 1 (BC len k R) (BC (len + 1 + (N + 1) / 2) ((2 * k + 1) * 2 ^ ((N + 1) / 2) - 1)
      (bif N % 2 == 0 then cons true (cons false r) else cons false r)) := by
  have e := Lw_push len (2 ^ len - 1 - k) ((N + 1) / 2) (by omega)
  have hp := le_push ((N + 1) / 2) (show 2 ^ len - 1 - k < 2 ^ len by omega)
  have e2 : 2 ^ (len + 1 + (N + 1) / 2) - 1 - (2 * (2 ^ len - 1 - k) + 1) * 2 ^ ((N + 1) / 2)
      = (2 * k + 1) * 2 ^ ((N + 1) / 2) - 1 := by
    have : (2 * (2 ^ len - 1 - k) + 1) * 2 ^ ((N + 1) / 2) + (2 * k + 1) * 2 ^ ((N + 1) / 2) = 2 ^ (len + 1 + (N + 1) / 2) := by
      rw [← Nat.add_mul, Nat.pow_add 2 (len + 1), pow_succ']; congr 1; omega
    omega
  rw [e2, show 2 ^ len - 1 - (2 ^ len - 1 - k) = k by omega] at e
  unfold BC
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one N with hN | hN
  · rw [hN, BEq.rfl, Bool.cond_true]
    exact reachN_of (push H ((N + 1) / 2) _ _ (by rw [show 2 * ((N + 1) / 2) = N by omega])) (by omega)
  · rw [hN, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false]
    refine reachN_of (push H ((N + 1) / 2) _ _ ?_) (by omega)
    rw [show 2 * ((N + 1) / 2) = N + 1 by omega, rep_one_cons]; rfl

/-! ## The states of the round map -/

/-- The left counter at 0, `n + 1` digits of `v` on the right, and the top digit. -/
def St3 (t : Top) (L n v : Nat) : Config := BC L 0 (Ew n v (E t))

theorem pow_uniq {a b u v : Nat} (h : u + 2 ^ a = v + 2 ^ b) (hu : u < 2 ^ a) (hv : v < 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · have := Nat.pow_le_pow_right (n := 2) (by omega) h1
    rw [Nat.succ_eq_add_one, pow_succ'] at this; omega
  · exact h1
  · have := Nat.pow_le_pow_right (n := 2) (by omega) h1
    rw [Nat.succ_eq_add_one, pow_succ'] at this; omega

/-- Counting on with the top digit one place too low: when all is full, that digit goes one place up. -/
theorem climb (len n' v : Nat) (hv : v < 2 ^ (n' + 1)) : ∀ (k n : Nat), k < 2 ^ len → v + 2 ^ (n' + 1) = k + 2 ^ (n + 1) →
    ReachN 0 (BC len k (Ew n 0 (E .p1))) (St3 .p1 len n' v) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hk he
    have hp := Nat.two_pow_pos (n + 1)
    rcases Nat.lt_or_ge k (2 ^ (n + 1)) with h | h
    · have := pow_uniq he hv h
      obtain rfl : n' = n := by omega
      obtain rfl : v = k := by omega
      have := drain len v n' 0 (E .p1) hk (by omega)
      rw [Nat.zero_add] at this
      exact this.mono (Nat.zero_le _)
    · have c1 := fill len k n 0 (E .p1) hk hp (by omega)
      have e : cons true (E .p1) = cons true (cons false (cons true (z2 (cons false blank)))) := by rw [← blank3]; rfl
      rw [e] at c1
      have c2 := one_count ((Cross.zero blank).gap.ones n) len (k - (2 ^ (n + 1) - 1 - 0)) (by omega) (by omega)
      rw [show 3 * n + (5 + 0) = 3 * (n + 1) + 2 by omega, zeros2] at c2
      have c3 := ih (k - (2 ^ (n + 1) - 1 - 0) - 1) (by omega) (n + 1) (by omega) (by rw [pow_succ' (n + 1)]; omega)
      exact ((c1.trans' c2).trans' c3).mono (Nat.zero_le _)

theorem Ew_top : ∀ (n v : Nat), v < 2 ^ (n + 1) → Ew (n + 1) (v + 2 ^ (n + 1)) blank = Ew n v (E .z)
  | 0, v, h => by
    have : v = 0 ∨ v = 1 := by simp at h; omega
    rcases this with rfl | rfl <;> rfl
  | n + 1, v, h => by
    rw [pow_succ'] at h ⊢
    rw [Ew, show (v + 2 * 2 ^ (n + 1)) % 2 = v % 2 by omega, show (v + 2 * 2 ^ (n + 1)) / 2 = v / 2 + 2 ^ (n + 1) by omega,
      Ew_top n (v / 2) (by omega)]; rfl

/-- A push with nothing behind it ends with one long count from 0 or 1. -/
theorem trip {R : Tape} {N : Nat} (H : Hits R N blank) (len k n' v : Nat) (hk : k < 2 ^ len) (hv : v < 2 ^ (n' + 1))
    (he : v + 2 ^ (n' + 1) + (if N % 2 = 0 then 0 else 1) = (2 * k + 1) * 2 ^ ((N + 1) / 2)) :
    ReachN (v + 2 ^ (n' + 1) - 1) (BC len k R) (St3 .z (len + 1 + (N + 1) / 2) n' v) := by
  have h1 := push_num H len k hk
  have hp := le_push ((N + 1) / 2) hk
  have hpp := Nat.two_pow_pos ((N + 1) / 2)
  generalize hK : (2 * k + 1) * 2 ^ ((N + 1) / 2) = K at *
  unfold St3
  rw [← Ew_top n' v hv]
  have hlt : v + 2 ^ (n' + 1) < 2 ^ (n' + 1 + 1) := by rw [pow_succ' (n' + 1)]; omega
  have b0 : blank = Ew (n' + 1) 0 blank := by
    rw [Ew_zero, rep_three, show 3 * (n' + 1) = 3 * (n' + 1) by rfl, rep_false_blank, cons_false_blank]
  have b1 : cons true blank = Ew (n' + 1) 1 blank := by rw [Ew_one, rep_three, rep_false_blank]
  split at he
  · rename_i hN
    rw [hN, BEq.rfl, Bool.cond_true, cons_false_blank, b1] at h1
    have h2 := drain (len + 1 + (N + 1) / 2) (K - 1) (n' + 1) 1 blank (by omega) (by omega)
    rw [show 1 + (K - 1) = v + 2 ^ (n' + 1) by omega] at h2
    exact (h1.trans' h2).mono (by omega)
  · rename_i hN
    rw [show N % 2 = 1 by omega, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false, cons_false_blank, b0] at h1
    have h2 := drain (len + 1 + (N + 1) / 2) (K - 1) (n' + 1) 0 blank (by omega) (by omega)
    rw [show 0 + (K - 1) = v + 2 ^ (n' + 1) by omega] at h2
    exact (h1.trans' h2).mono (by omega)

/-! ## A round -/

/-- The left counter is 0. -/
theorem round_start (t : Top) (L i W m : Nat) (hW : m < 2 ^ W) :
    ReachN 1 (St3 t L (i + W) ((2 * m + 1) * 2 ^ i - 1)) (BC L (2 ^ L - 1) (Ew i 1 (cons true (Dg W m (E t))))) := by
  have hp := Nat.two_pow_pos i
  have h1 := le_push i hW
  have hx := Nat.mul_pos (show 0 < 2 * m + 1 by omega) hp
  obtain ⟨tt, z, e1, e2⟩ := Ew_inc (i + W) ((2 * m + 1) * 2 ^ i - 1) (E t) (by
    rw [show i + W + 1 = W + 1 + i by omega]; omega)
  rw [show (2 * m + 1) * 2 ^ i - 1 + 1 = (2 * m + 1) * 2 ^ i by omega, Ew_low] at e2
  unfold St3 BC
  rw [e1, Lw_zero, Lw_full, Ew_one, e2, rep_three]
  exact reachN_of (turn ((Cross.zero z).ones tt) L) (by omega)

/-- A block of `i + 1` digits with a digit 1 right behind it goes over to the left counter. -/
theorem block (T : Tape) (len k i c W m : Nat) (hk : k < 2 ^ len) (hc : c < 2 ^ (i + 1)) (h : 2 ^ (i + 1) - 1 - c ≤ k) :
    ReachN 0 (BC len k (Ew i c (cons true (Dg (W + 1) m T))))
      (BC (len + 1 + (3 * i + 1) / 2) ((2 * (k - (2 ^ (i + 1) - 1 - c)) + 1) * 2 ^ ((3 * i + 1) / 2) - 1)
        (bif i % 2 == 0 then cons true (cons false (Ew W m T)) else cons false (Ew W m T))) := by
  have h1 := fill len k i c (cons true (Dg (W + 1) m T)) hk hc h
  have h2 := push_num ((Hits.zero (Ew W m T)).ones i) len (k - (2 ^ (i + 1) - 1 - c)) (by omega)
  rw [show (3 * i + 0) % 2 = i % 2 by omega, Nat.add_zero] at h2
  exact (h1.trans' h2).mono (Nat.zero_le _)

theorem block_odd (T : Tape) (j W m : Nat) :
    cons false (Ew (j + W) ((2 * m + 1) * 2 ^ j) T) = Ew j 0 (cons true (Dg W m T)) := by
  rw [Ew_low, Ew_zero]

/-- From a digit 1 and a new gap to the point where everything below the top digit is 1. -/
theorem gap_round (T : Tape) (len k j W m : Nat) (hk : k < 2 ^ len) (hm : m < 2 ^ W)
    (h : 2 ^ (j + W + 2) ≤ k + 2 * ((2 * m + 1) * 2 ^ j) + 2) :
    ∃ H J k', H + J = j + W ∧ (1 ≤ W → 2 ^ (W - 1) ≤ m → 1 ≤ J) ∧ k' + 2 ^ (j + W + 2) = k + 2 * ((2 * m + 1) * 2 ^ j) + 2 ∧
      ReachN 0 (BC len k (cons true (cons false (Ew (j + W) ((2 * m + 1) * 2 ^ j) T)))) (BC len k' (GF H J (2 ^ J - 1) T)) := by
  have hp := Nat.two_pow_pos j
  have e0 := pow_succ' j
  have E1 : 2 * ((2 * m + 1) * 2 ^ j) = 2 ^ (j + 2) * m + 2 ^ (j + 1) := by simp only [Nat.pow_succ]; grind
  have E2 : 2 ^ (j + 2) * (m + 1) = 2 ^ (j + 2) * m + 2 * 2 ^ (j + 1) := by rw [Nat.mul_succ, pow_succ' (j + 1)]
  have E3 : 2 ^ (j + 2) * (m + 1) ≤ 2 ^ (j + W + 2) := by
    rw [show j + W + 2 = j + 2 + W by omega, Nat.pow_add 2 (j + 2) W]; exact Nat.mul_le_mul_left _ hm
  rw [E1] at h ⊢
  rw [Ew_low, rot0, show cons true (rep j [false, false, false] (cons false (cons true (Dg W m T))))
    = Ew j 1 (cons false (cons true (Dg W m T))) from (Ew_one _ j).symm]
  have c1 := fill len k j 1 (cons false (cons true (Dg W m T))) hk (by omega) (by omega)
  obtain ⟨H, J, k', a1, a2, a3, a4⟩ := chain T W j m len (k - (2 ^ (j + 1) - 1 - 1)) hm (by omega) (by omega)
  exact ⟨H, J, k', a1, a2, by omega, c1.trans' a4⟩

end RoundMap

end H65140
