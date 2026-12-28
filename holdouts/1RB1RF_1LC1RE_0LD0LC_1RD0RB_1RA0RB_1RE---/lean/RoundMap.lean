import Machine

/-!
# The round map, from the table of the machine

The tape is two binary counters around `1 0 B>`.

* `Lw len k`: the left counter, `len` digits, lowest digit next to the head; read from the head outwards a digit 1 is
  `0 1` and a digit 0 is `1 1`; beyond the digits one more `1`, then blank tape.  It counts down.  The map below keeps
  its deficit `D = 2^len - 1 - k` instead of `k`, a much smaller number.
* `Ew w c T`: `w + 1` digits, lowest first, each digit in one cell and two 0s between two digits, then `T`.
  It counts up.  `rc m` is the counter `m` on blank tape.
* `gp p c i m`: a counter of `i + 1` digits in front of a gap (one 0 longer if `p`), a digit 1 and the counter `m`.
* `BC len k r`: the head in state B between the two, `r` the right side.

`cyc` is one count (left minus one, right plus one), `turn` what happens when the left counter is 0, and `r1` and
`r2` what happens when a right counter in front of a gap is full.  `Z L v` is the configuration with the left counter at 0
and `v` on the right; `rnd` computes the next such configuration, and `rnd_spec` proves it, with a bound on the number
of steps.

The file follows the one of 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---, whose table differs only where state A reads a 1 and state F a 0.  That happens
only when the head passes a gap.  Here the gap then stays, a few places further up, and the head passes it again and again until the right counter has no
more digits (`pass`, `chain`).  All these passes together have a simple effect, `tail_round`: the digits `m` behind the gap become `2 m + 1`.
-/

namespace H98225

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

/-- B crosses `t` digits 1, turns at a 0 and comes back to the `1` left of the head's `0`. -/
theorem into (t : Nat) (Y r : Tape) :
    steps (6 * t + 2) ⟨cons false (cons true Y), rep t [true, false, false] (cons false r), .B⟩
      = some ⟨Y, cons true (cons false (rep (3 * t) [false] (cons true r))), .D⟩ := by
  refine TM.steps_congr trans (a := t * 3 + (3 * t + 2)) (by omega) (TM.steps_seq trans (B_ones t _ _) ?_)
  cases t with
  | zero => rfl
  | succ t =>
    rw [show 3 * (t + 1) = 3 * t + 2 + 1 by omega]
    refine TM.steps_congr trans (a := 1 + ((3 * t + 2) + 2)) (by omega)
      (TM.steps_seq trans (c' := ⟨rep (3 * t + 2) [true] (cons false (cons true Y)), cons true (cons true r), .C⟩) rfl ?_)
    refine TM.steps_seq trans (C_left (3 * t + 2) _ _) ?_
    rfl

/-- One count: the left counter loses 1, the right one gains 1. -/
theorem cyc (a t : Nat) (l r : Tape) :
    steps (8 * a + 6 * t + 8)
      ⟨cons false (cons true (rep a [true, true] (cons false (cons true l)))),
        rep t [true, false, false] (cons false r), .B⟩
      = some ⟨cons false (cons true (rep a [false, true] (cons true (cons true l)))),
        rep t [false, false, false] (cons true r), .B⟩ := by
  refine TM.steps_congr trans (a := (6 * t + 2) + (3 * (2 * a) + 6 + a * 2)) (by omega)
    (TM.steps_seq trans (into t _ _) ?_)
  rw [rep_two, rep_three]
  exact back (2 * a) a _ _ _ rfl

/-- The left counter is 0: it is refilled, and the right counter, plus one, gets a digit 1 in front. -/
theorem turn (L t : Nat) (r : Tape) :
    steps (8 * L + 6 * t + 11) ⟨cons false (cons true (rep L [true, true] (cons true blank))),
        rep t [true, false, false] (cons false r), .B⟩
      = some ⟨cons false (cons true (rep L [false, true] (cons true blank))),
        cons true (rep t [false, false, false] (cons true r)), .B⟩ := by
  refine TM.steps_congr trans (a := (6 * t + 2) + (3 * (2 * L + 1) + 6 + L * 2)) (by omega)
    (TM.steps_seq trans (into t _ _) ?_)
  rw [rep_two, rep_three, show rep (2 * L) [true] (cons true blank) = rep (2 * L + 1) [true] (cons false blank) by
    rw [cons_false_blank]; exact rep_one_cons _ _ _]
  exact back (2 * L + 1) L _ _ _ (rep_one_cons _ _ _).symm

/-- A full right counter in front of a gap of two 0s. -/
theorem ov (h s : Nat) (l r R' : Tape) (e : rep (3 * h) [true] (cons true (cons false r)) = rep (2 * s) [true] R') :
    steps (12 * h + 10 + s * 2) ⟨cons false (cons true l), rep h [true, false, false] (cons true (cons true (z2 r))), .B⟩
      = some ⟨cons false (cons true (rep s [false, true] (cons true (cons true l)))), R', .B⟩ := by
  refine TM.steps_congr trans (a := h * 3 + (4 + (3 * (3 * h) + 6 + s * 2))) (by omega) (TM.steps_seq trans (B_ones h _ _) ?_)
  refine TM.steps_seq trans (c' := ⟨rep (3 * h) [true] (cons false (cons true l)),
    cons true (cons false (cons true (cons false r))), .D⟩) rfl ?_
  exact back (3 * h) s _ _ _ e

theorem r1 (a : Nat) (l r : Tape) :
    steps (30 * a + 10) ⟨cons false (cons true l), rep (2 * a) [true, false, false] (cons true (cons true (z2 r))), .B⟩
      = some ⟨cons false (cons true (rep (3 * a) [false, true] (cons true (cons true l)))), cons true (cons false r), .B⟩ :=
  TM.steps_congr trans (by omega) (ov (2 * a) (3 * a) l r _ (by rw [show 3 * (2 * a) = 2 * (3 * a) by omega]))

theorem r2 (a : Nat) (l r : Tape) :
    steps (30 * a + 26) ⟨cons false (cons true l), rep (2 * a + 1) [true, false, false] (cons true (cons true (z2 r))), .B⟩
      = some ⟨cons false (cons true (rep (3 * a + 2) [false, true] (cons true (cons true l)))), cons false r, .B⟩ :=
  TM.steps_congr trans (by omega) (ov (2 * a + 1) (3 * a + 2) l r _
    (by rw [rep_one_cons, show 2 * (3 * a + 2) = 3 * (2 * a + 1) + 1 by omega]; rfl))

/-- `B`, `E`, `A` over the block behind the gap: `E` on 0, `A` and `F` on `1 0`. -/
theorem F_ones (n : Nat) (L R : Tape) :
    steps (n * 3) ⟨L, rep n [true, false, false] R, .A⟩ = some ⟨rep (3 * n) [true] L, R, .A⟩ := by
  rw [← rep_three]
  exact cross_r trans (u := []) (w := [true, false, false]) (v := [true, true, true]) (s := 3) (fun _ _ => rfl) n L R

/-- A full right counter in front of a gap of three 0s: the head passes the gap and the `t` digits 1 behind it, and comes
back to the left counter, erasing. -/
theorem past (h t : Nat) (l r : Tape) :
    steps (6 * h + 6 * t + 16) ⟨cons false (cons true l), rep h [true, false, false] (cons true (cons false (cons true
        (z2 (rep t [true, false, false] (cons false (z2 r))))))), .B⟩
      = some ⟨l, cons false (cons true (cons false (rep (3 * (h + t) + 5) [false] (cons true (cons false r))))), .C⟩ := by
  refine TM.steps_congr trans (a := h * 3 + (5 + (t * 3 + (2 + ((3 * h + 3 * t + 5) + 4))))) (by omega) (TM.steps_seq trans (B_ones h _ _) ?_)
  refine TM.steps_seq trans (c' := ⟨rep (3 * h + 5) [true] (cons false (cons true l)),
    rep t [true, false, false] (cons false (z2 r)), .A⟩) rfl ?_
  refine TM.steps_seq trans (F_ones t _ _) ?_
  refine TM.steps_seq trans (c' := ⟨rep (3 * h + 3 * t + 5) [true] (cons false (cons true l)), cons true (cons true (cons false r)), .C⟩) ?_ ?_
  · rw [show 3 * h + 3 * t + 5 = 3 * t + (3 * h + 5) by omega, TM.rep_add (3 * t)]
    rfl
  refine TM.steps_seq trans (C_left _ _ _) ?_
  rw [show 3 * h + 3 * t + 5 = 3 * (h + t) + 5 by omega]
  rfl

/-- The lowest digit of the left counter is 1: it becomes 0. -/
theorem low1 (l R : Tape) : steps 4 ⟨cons false (cons true l), cons false (cons true (cons false R)), .C⟩
    = some ⟨cons false (cons true (cons true (cons true l))), cons false R, .B⟩ := rfl

/-- The lowest digit of the left counter is 0: it goes over to the right. -/
theorem low0' (l R : Tape) : steps 2 ⟨cons true (cons true l), cons false (cons true (cons false R)), .C⟩
    = some ⟨cons false (cons true l), cons false (cons true (cons false R)), .B⟩ := rfl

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

theorem Ew_pad1 : ∀ (w m : Nat), m < 2 ^ (w + 1) → Ew (w + 1) m blank = Ew w m blank
  | 0, m, h => by
    have : m / 2 = 0 := by simp at h; omega
    simp only [Ew, this]
    show cons _ (z2 (cons false blank)) = _
    rw [cons_false_blank, z2_blank]
  | w + 1, m, h => by
    rw [pow_succ'] at h
    rw [Ew, Ew_pad1 w (m / 2) (by omega)]; rfl

theorem Ew_pad (w m : Nat) (h : m < 2 ^ (w + 1)) : ∀ j : Nat, Ew (w + j) m blank = Ew w m blank
  | 0 => rfl
  | j + 1 => by
    have : 2 ^ (w + 1) ≤ 2 ^ (w + j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Nat.add_assoc, Ew_pad1 _ _ (by omega), Ew_pad w m h j]

theorem lt_two_pow_succ (m : Nat) : m < 2 ^ (m + 1) :=
  Nat.lt_trans Nat.lt_two_pow_self (by rw [pow_succ']; have := Nat.two_pow_pos m; omega)

/-- `rc m` in any width that holds `m`. -/
theorem rc_eq (w m : Nat) (h : m < 2 ^ (w + 1)) : rc m = Ew w m blank := by
  unfold rc
  rcases Nat.le_total w m with hw | hw
  · have := Ew_pad w m h (m - w); rwa [show w + (m - w) = m by omega] at this
  · have := Ew_pad m m (lt_two_pow_succ m) (w - m); rw [show m + (w - m) = w by omega] at this; exact this.symm

theorem rc_step (m : Nat) : rc m = cons (m % 2 == 1) (z2 (rc (m / 2))) := by
  have h := lt_two_pow_succ m
  rw [rc_eq (m + 1) m (by rw [pow_succ']; omega), rc_eq m (m / 2) (by omega)]; rfl

/-- A counter of `i + 1` digits, a gap (one 0 longer if `p`), a digit 1, the counter `m`. -/
def gp (p : Bool) (c i m : Nat) : Tape :=
  Ew i c (bif p then cons false (cons true (z2 (rc m))) else cons true (z2 (rc m)))

theorem rot0 (i : Nat) (T : Tape) : cons false (rep i [false, false, false] T) = rep i [false, false, false] (cons false T) :=
  rep_rotate i [false] [false, false, false] [false, false, false] rfl T

theorem Ew_zero (T : Tape) : ∀ i : Nat, Ew i 0 T = cons false (rep i [false, false, false] T)
  | 0 => rfl
  | i + 1 => by simp only [Ew, Nat.zero_div, Ew_zero T i]; rfl

theorem Ew_one (T : Tape) : ∀ i : Nat, Ew i 1 T = cons true (rep i [false, false, false] T)
  | 0 => rfl
  | i + 1 => by simp only [Ew, show 1 / 2 = 0 from rfl, Ew_zero]; rfl

theorem rc_even (m : Nat) : ∀ i : Nat, rc ((2 * m + 1) * 2 ^ i) = rep i [false, false, false] (cons true (z2 (rc m)))
  | 0 => by
    rw [Nat.pow_zero, Nat.mul_one, rc_step, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]; rfl
  | i + 1 => by
    rw [pow_succ', Nat.mul_left_comm, rc_step, Nat.mul_mod_right, Nat.mul_div_right _ (by omega), rc_even m i]; rfl

theorem rc_ones (m : Nat) : ∀ i : Nat, rc ((2 * m + 1) * 2 ^ i - 1) = rep i [true, false, false] (cons false (z2 (rc m)))
  | 0 => by
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_sub_cancel, rc_step, Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]; rfl
  | i + 1 => by
    have hp : 0 < (2 * m + 1) * 2 ^ i := Nat.mul_pos (by omega) (Nat.two_pow_pos i)
    rw [pow_succ', Nat.mul_left_comm, rc_step, show (2 * ((2 * m + 1) * 2 ^ i) - 1) % 2 = 1 by omega,
      show (2 * ((2 * m + 1) * 2 ^ i) - 1) / 2 = (2 * m + 1) * 2 ^ i - 1 by omega, rc_ones m i]; rfl

theorem gp0_one (i m : Nat) : cons true (rc ((2 * m + 1) * 2 ^ i)) = gp false 1 i m := by
  rw [rc_even]; exact (Ew_one _ i).symm

theorem gp0_zero (i m : Nat) : cons false (rc ((2 * m + 1) * 2 ^ i)) = gp false 0 i m := by
  rw [rc_even]; exact (Ew_zero _ i).symm

theorem gp1_one (i m : Nat) : cons true (cons false (rc ((2 * m + 1) * 2 ^ i))) = gp true 1 i m := by
  rw [rc_even, rot0]; exact (Ew_one _ i).symm

/-! ## Runs of counts -/

theorem count1 (len k w c : Nat) (T : Tape) (hk : k + 1 < 2 ^ len) (hc : c + 1 < 2 ^ (w + 1)) :
    ReachN 1 (BC len (k + 1) (Ew w c T)) (BC len k (Ew w (c + 1) T)) := by
  obtain ⟨a, l, h1, h2⟩ := Lw_dec len k hk
  obtain ⟨t, z, h3, h4⟩ := Ew_inc w c T hc
  unfold BC
  rw [h1, h2, h3, h4]
  exact reachN_of (cyc a t l z) (by omega)

theorem counts (len k w c : Nat) (T : Tape) : ∀ n : Nat, k + n < 2 ^ len → c + n < 2 ^ (w + 1) →
    ReachN n (BC len (k + n) (Ew w c T)) (BC len k (Ew w (c + n) T))
  | 0, _, _ => ⟨0, by omega, rfl⟩
  | n + 1, hk, hc => by
    have h1 := counts len (k + 1) w c T n (by omega) (by omega)
    have h2 := count1 len k w (c + n) T (by omega) (by omega)
    rw [show k + 1 + n = k + (n + 1) by omega] at h1
    exact h1.trans' h2

theorem fill (len D i m : Nat) (p : Bool) (c : Nat) (hc : c ≤ 1) (h : D + (2 ^ (i + 1) - 1 - c) < 2 ^ len) :
    ReachN 0 (BC len (2 ^ len - 1 - D) (gp p c i m)) (BC len (2 ^ len - 1 - (D + (2 ^ (i + 1) - 1 - c)))
      (rep i [true, false, false] (cons true
        (bif p then cons false (cons true (z2 (rc m))) else cons true (z2 (rc m)))))) := by
  have hp := pow_succ' i
  have hp2 := Nat.two_pow_pos i
  have h1 := counts len (2 ^ len - 1 - (D + (2 ^ (i + 1) - 1 - c))) i c
    (bif p then cons false (cons true (z2 (rc m))) else cons true (z2 (rc m))) (2 ^ (i + 1) - 1 - c) (by omega) (by omega)
  rw [show 2 ^ len - 1 - (D + (2 ^ (i + 1) - 1 - c)) + (2 ^ (i + 1) - 1 - c) = 2 ^ len - 1 - D by omega,
    show c + (2 ^ (i + 1) - 1 - c) = 2 ^ (i + 1) - 1 by omega, Ew_full] at h1
  exact h1.mono (Nat.zero_le _)

/-- With a counter on blank tape at the right, the left counter goes down to 0. -/
theorem toZ (len k v : Nat) (h : k < 2 ^ len) : ReachN k (BC len k (rc v)) (Z len (v + k)) := by
  have hv := lt_two_pow_succ (v + k)
  have := counts len 0 (v + k) v blank k (by omega) hv
  rw [Nat.zero_add, ← rc_eq (v + k) v (by omega)] at this
  exact this

/-! ## The gap passes: the counter behind it moves up two places -/

theorem Ew_shift (w c : Nat) (T : Tape) : ∀ u : Nat, Ew (w + u) (2 ^ u * c) T = rep u [false, false, false] (Ew w c T)
  | 0 => by simp
  | u + 1 => by
    rw [← Nat.add_assoc, pow_succ', Nat.mul_assoc]
    simp only [Ew, Nat.mul_mod_right, Nat.mul_div_right _ (show 0 < 2 by omega), Ew_shift w c T u]
    rfl

/-- A digit `b`, `u` digits 0, then the digits of `c`. -/
theorem Ew_low (w c b u : Nat) (hb : b ≤ 1) (T : Tape) :
    Ew (w + (u + 1)) (b + 2 ^ (u + 1) * c) T = cons (b == 1) (rep (3 * u + 2) [false] (Ew w c T)) := by
  rw [← Nat.add_assoc, pow_succ', Nat.mul_assoc]
  simp only [Ew, show (b + 2 * (2 ^ u * c)) % 2 = b by omega, show (b + 2 * (2 ^ u * c)) / 2 = 2 ^ u * c by omega, Ew_shift w c T u]
  rw [rep_three, show 3 * u + 2 = 3 * u + 1 + 1 by omega]
  rfl

theorem odd_part (n : Nat) : 0 < n → ∃ i m, n = (2 * m + 1) * 2 ^ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · obtain ⟨i, m, e⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨i + 1, m, by rw [pow_succ', Nat.mul_left_comm, ← e]; omega⟩
    · exact ⟨0, n / 2, by omega⟩

/-- The right side after the head has passed the gap: a digit `b`, `u` digits 0, a digit 1, a gap one 0 longer, `m`. -/
def beh (b u m : Nat) : Tape := cons (b == 1) (rep (3 * u + 2) [false] (cons true (cons false (rc m))))

/-- The head passes a gap: the left counter loses 1, and 2 if it was even. -/
theorem pass (len k h t m : Nat) (hk : k < 2 ^ len) (h2 : 2 ≤ k) :
    ∃ b, b ≤ 1 ∧ ReachN (1 + b) (BC len k (rep h [true, false, false] (cons true (cons false (cons true
        (z2 (rep t [true, false, false] (cons false (z2 (rc m))))))))))
      (BC len (k - 1 - b) (beh b (h + t + 1) m)) := by
  cases len with
  | zero => simp at hk; omega
  | succ len =>
    have h1 := past h t (Lw (len + 1) k) (rc m)
    rw [pow_succ'] at hk
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · refine ⟨1, by omega, ?_⟩
      obtain ⟨a, l, e1, e2⟩ := Lw_dec len (k / 2 - 1) (by omega)
      rw [show k / 2 - 1 + 1 = k / 2 by omega] at e1
      have e3 : Lw (len + 1) k = cons true (cons true (Lw len (k / 2))) := by simp [Lw, hm]
      have e4 : Lw (len + 1) (k - 1 - 1) = cons true (cons true (Lw len (k / 2 - 1))) := by
        simp [Lw, show (k - 1 - 1) % 2 = 0 by omega, show (k - 1 - 1) / 2 = k / 2 - 1 by omega]
      rw [e3] at h1
      have h3 := TM.steps_seq trans h1 (low0' _ _)
      rw [e1] at h3
      have h4 := TM.steps_seq trans h3 (cyc a 0 l _)
      have h5 := TM.steps_seq trans h4 (r1 0 (rep a [false, true] (cons true (cons true l)))
        (rep (3 * (h + t) + 4) [false] (cons true (cons false (rc m)))))
      rw [← e2] at h5
      unfold BC
      rw [e3, e4, e1]
      refine reachN_of (t := _) (h5.trans ?_) (by omega)
      unfold beh
      rw [show 3 * (h + t + 1) + 2 = 3 * (h + t) + 4 + 1 by omega]
      rfl
    · refine ⟨0, by omega, ?_⟩
      have e3 : Lw (len + 1) k = cons false (cons true (Lw len (k / 2))) := by simp [Lw, hm]
      have e4 : Lw (len + 1) (k - 1 - 0) = cons true (cons true (Lw len (k / 2))) := by
        simp [Lw, show (k - 1) % 2 = 0 by omega, show (k - 1) / 2 = k / 2 by omega]
      rw [e3] at h1
      have h3 := TM.steps_seq trans h1 (low1 _ _)
      unfold BC
      rw [e3, e4]
      refine reachN_of (t := _) (h3.trans ?_) (by omega)
      unfold beh
      rw [show 3 * (h + t + 1) + 2 = 3 * (h + t) + 5 by omega]
      rfl

theorem beh_zero (b u : Nat) (hb : b ≤ 1) : beh b u 0 = rc (b + 2 ^ (u + 1)) := by
  have e : cons true (cons false (rc 0)) = Ew 0 1 blank := by
    show cons true (cons false (cons false blank)) = cons true blank
    simp only [cons_false_blank]
  have hp := Nat.two_pow_pos (u + 1)
  have h := Ew_low 0 1 b u hb blank
  rw [Nat.mul_one, Nat.zero_add] at h
  unfold beh
  rw [e, ← h, rc_eq (u + 1) (b + 2 ^ (u + 1)) (by rw [pow_succ' (u + 1)]; rw [pow_succ'] at hp ⊢; have := Nat.two_pow_pos u; omega)]

theorem beh_succ (b u j m : Nat) (hb : b ≤ 1) :
    beh b u ((2 * m + 1) * 2 ^ j) = Ew (j + (u + 1)) (b + 2 ^ (u + 1)) (cons false (cons true (z2 (rc m)))) := by
  have h := Ew_low j 1 b u hb (cons false (cons true (z2 (rc m))))
  rw [Nat.mul_one] at h
  unfold beh
  rw [h, gp1_one]; rfl

/-- **All gaps at once.**  The head passes the gap, meets the next one two places higher, and so on, until the right
counter has no more digits.  The effect is that `m` moves up two places behind the block. -/
theorem chain (m : Nat) : ∀ (len k h : Nat), k < 2 ^ len → 2 ^ (h + 2) * m + 2 ≤ k →
    ReachN k (BC len k (rep h [true, false, false] (cons true (cons false (cons true (z2 (rc m)))))))
      (Z len (k + 2 ^ (h + 2) * (m + 1) - 1)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro len k h hk h2
    obtain ⟨t, m2, e⟩ := odd_part (m + 1) (by omega)
    have hr : rc m = rep t [true, false, false] (cons false (z2 (rc m2))) := by
      rw [← rc_ones, ← e, Nat.add_sub_cancel]
    obtain ⟨b, hb, h3⟩ := pass len k h t m2 hk (by omega)
    rw [← hr] at h3
    have E1 : 2 ^ (h + 2) * (m + 1) = 2 ^ (h + t + 1 + 1) * (2 * m2 + 1) := by
      rw [e, show h + t + 1 + 1 = (h + 2) + t by omega, Nat.pow_add 2 (h + 2) t]; grind
    have hp := Nat.two_pow_pos (h + 2)
    have hle : 2 ^ (h + 2) ≤ 2 ^ (h + t + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [E1]
    have E2 : 2 ^ (h + 2) * m + 2 ^ (h + 2) = 2 ^ (h + 2) * (m + 1) := by rw [Nat.mul_succ]
    rw [E1] at E2
    rcases Nat.eq_zero_or_pos m2 with h0 | h0
    · subst h0
      rw [beh_zero _ _ hb] at h3
      have h4 := toZ len (k - 1 - b) (b + 2 ^ (h + t + 1 + 1)) (by omega)
      rw [show b + 2 ^ (h + t + 1 + 1) + (k - 1 - b) = k + 2 ^ (h + t + 1 + 1) * (2 * 0 + 1) - 1 by omega] at h4
      exact (h3.trans' h4).mono (by omega)
    · obtain ⟨j, m3, e3⟩ := odd_part m2 h0
      have hlt : m3 < m := by
        have : 2 * m3 + 1 ≤ m2 := by rw [e3]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
        have : 2 * m2 + 1 ≤ m + 1 := by rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos t)
        omega
      rw [e3, beh_succ _ _ _ _ hb] at h3
      have hu2 : 2 ≤ 2 ^ (h + t + 1 + 1) := by rw [pow_succ']; have := Nat.two_pow_pos (h + t + 1); omega
      generalize h + t + 1 + 1 = u at *
      have hu := Nat.two_pow_pos u
      have E3 : 2 ^ u * (2 * m2 + 1) = 2 ^ (j + u + 2) * m3 + 2 ^ (j + u + 1) + 2 ^ u := by
        rw [e3, show j + u + 2 = u + j + 1 + 1 by omega, show j + u + 1 = u + j + 1 by omega]
        simp only [Nat.pow_succ, Nat.pow_add]; grind
      have E4 : 2 ^ (j + u + 2) * (m3 + 1) = 2 ^ (j + u + 2) * m3 + 2 * 2 ^ (j + u + 1) := by
        rw [Nat.mul_succ, pow_succ' (j + u + 1)]
      have hle2 : 2 ^ (u + 1) ≤ 2 ^ (j + u + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ' u] at hle2
      generalize hA : 2 ^ (j + u + 1) - 1 - (b + 2 ^ u) = A at *
      have h4 := counts len (k - 1 - b - A) (j + u) (b + 2 ^ u) (cons false (cons true (z2 (rc m3)))) A (by omega) (by omega)
      rw [show k - 1 - b - A + A = k - 1 - b by omega, show b + 2 ^ u + A = 2 ^ (j + u + 1) - 1 by omega, Ew_full] at h4
      have h5 := ih m3 hlt len (k - 1 - b - A) (j + u) (by omega) (by omega)
      rw [show k - 1 - b - A + 2 ^ (j + u + 2) * (m3 + 1) - 1 = k + 2 ^ u * (2 * m2 + 1) - 1 by omega] at h5
      exact ((h3.trans' h4).trans' h5).mono (by omega)

/-- A digit 1 and a gap one 0 longer in front of the counter `m`: the end of a round. -/
theorem tail_round (len k m : Nat) (hk : k < 2 ^ len) (h : 2 * m ≤ k) :
    ReachN k (BC len k (cons true (cons false (rc m)))) (Z len (2 * m + 1 + k)) := by
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    have e : cons true (cons false (rc 0)) = rc 1 := by
      rw [rc_step 1]
      show cons true (cons false (cons false blank)) = cons true (cons false (cons false (cons false blank)))
      simp only [cons_false_blank]
    rw [e]
    exact toZ len k 1 hk
  · obtain ⟨i, m', rfl⟩ := odd_part m h0
    rw [gp1_one]
    have hp := Nat.two_pow_pos i
    have e1 := pow_succ' i
    have E : 2 * ((2 * m' + 1) * 2 ^ i) = 2 ^ (i + 2) * m' + 2 ^ (i + 1) := by
      simp only [Nat.pow_succ]; grind
    have E2 : 2 ^ (i + 2) * (m' + 1) = 2 ^ (i + 2) * m' + 2 * 2 ^ (i + 1) := by rw [Nat.mul_succ, pow_succ' (i + 1)]
    rw [E] at h ⊢
    have h1 := counts len (k - (2 ^ (i + 1) - 2)) i 1 (cons false (cons true (z2 (rc m')))) (2 ^ (i + 1) - 2) (by omega) (by omega)
    rw [show k - (2 ^ (i + 1) - 2) + (2 ^ (i + 1) - 2) = k by omega,
      show 1 + (2 ^ (i + 1) - 2) = 2 ^ (i + 1) - 1 by omega, Ew_full] at h1
    have h2 := chain m' len (k - (2 ^ (i + 1) - 2)) i (by omega) (by omega)
    rw [show k - (2 ^ (i + 1) - 2) + 2 ^ (i + 2) * (m' + 1) - 1 = 2 ^ (i + 2) * m' + 2 ^ (i + 1) + 1 + k by omega] at h2
    exact (h1.trans' h2).mono (by omega)

/-! ## The round map on numbers -/

/-- `force x f = f x`; Lean's kernel evaluates `x` to a numeral before it goes on. -/
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- `i` plus the number of digits 0 at the end of `m > 0`, if that is below `2^j`.  (The kernel's own arithmetic has no
fast `Nat.log2`.) -/
def tz : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | j + 1, i, m => bif m % 2 ^ 2 ^ j == 0 then force (i + 2 ^ j) fun i => force (m / 2 ^ 2 ^ j) fun m => tz j i m
    else tz j i m

/-- The number of digits 0 at the end of `m > 0`.  Not proved: whoever uses it checks it. -/
def low0 (m : Nat) : Nat := (m ^^^ (m - 1)).log2

/-- The number of digits 0 at the end of `m`.  Most runs are short; the kernel does not get to the last case. -/
def tz0 (m : Nat) : Nat :=
  bif m % 2 ^ 32 == 0 then (bif m % 2 ^ 2 ^ 20 == 0 then low0 m else tz 20 0 m) else tz 5 0 m

attribute [irreducible] tz0

/-- `K i m'` for `m = (2 m' + 1) 2^i`.  The runs of equal digits are long, so they are taken off at once; the result of
`tz0` is checked here and not proved. -/
def split {α : Type} (K : Nat → Nat → Option α) (m : Nat) : Option α :=
  force m fun m => force (tz0 m) fun i => force (m / 2 ^ (i + 1)) fun m' =>
    bif (2 * m' + 1) * 2 ^ i == m then K i m' else none

theorem split_spec {α : Type} (K : Nat → Nat → Option α) {r : α} {m : Nat} (h : split K m = some r) :
    ∃ i m', K i m' = some r ∧ m = (2 * m' + 1) * 2 ^ i ∧ 2 * m' + 1 ≤ m := by
  simp only [split, force_eq] at h
  generalize tz0 m = i at h
  cases hb : (2 * (m / 2 ^ (i + 1)) + 1) * 2 ^ i == m with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    have e := eq_of_beq hb
    exact ⟨i, _, h, e.symm, Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)) (Nat.le_of_eq e)⟩

/-- The counter `gp false c i m` on the right, the left counter at `2^len - 1 - D`: the next `Z L v`, or `none` (the left
counter is too small, or the fuel is spent). -/
def go : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, len, D, c, i, m =>
    force (D + (2 ^ (i + 1) - 1 - c)) fun D =>
    bif Nat.blt D (2 ^ len) then
      bif i % 2 == 0 then
        force (len + 1 + 3 * (i / 2)) fun len => force ((2 * D + 1) * 2 ^ (3 * (i / 2))) fun D =>
          bif Nat.blt (2 * m + D) (2 ^ len) then force (2 * m + (2 ^ len - D)) fun v => some (len, v) else none
      else
        force (len + 1 + (3 * (i / 2) + 2)) fun len => force ((2 * D + 1) * 2 ^ (3 * (i / 2) + 2)) fun D =>
          bif m == 0 then force (2 ^ len - 1 - D) fun v => some (len, v)
          else split (go f len D 0) m
    else none

theorem go_spec : ∀ (f len D c i m : Nat) {L' v' : Nat}, c ≤ 1 → D < 2 ^ len →
    go f len D c i m = some (L', v') → ReachN (v' - 2 * m) (BC len (2 ^ len - 1 - D) (gp false c i m)) (Z L' v')
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | f + 1, len, D, c, i, m, L', v', hc, hD, h => by
    simp only [go, force_eq] at h
    cases hb : Nat.blt (D + (2 ^ (i + 1) - 1 - c)) (2 ^ len) with
    | false => rw [hb] at h; cases h
    | true =>
      rw [hb, Bool.cond_true] at h
      have hD' : D + (2 ^ (i + 1) - 1 - c) < 2 ^ len := Nat.le_of_ble_eq_true hb
      have h1 := fill len D i m false c hc hD'
      generalize D + (2 ^ (i + 1) - 1 - c) = D at *
      have hlt : ∀ s, (2 * D + 1) * 2 ^ s < 2 ^ (len + 1 + s) := fun s => by
        have := le_push s hD'; have := Nat.two_pow_pos s; omega
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have ei : 2 * (i / 2) = i := by omega
        rw [hi, BEq.rfl, Bool.cond_true] at h
        have h5 := r1 (i / 2) (Lw len (2 ^ len - 1 - D)) (rc m)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        have h5 := h1.trans' (reachN_of (n := 1) h5 (by omega))
        cases hb2 : Nat.blt (2 * m + (2 * D + 1) * 2 ^ (3 * (i / 2))) (2 ^ (len + 1 + 3 * (i / 2))) with
        | false => rw [hb2] at h; cases h
        | true =>
          rw [hb2] at h
          cases h
          have hb3 : 2 * m + (2 * D + 1) * 2 ^ (3 * (i / 2)) < 2 ^ (len + 1 + 3 * (i / 2)) := Nat.le_of_ble_eq_true hb2
          have h6 := tail_round (len + 1 + 3 * (i / 2)) (2 ^ (len + 1 + 3 * (i / 2)) - 1 - (2 * D + 1) * 2 ^ (3 * (i / 2))) m
            (by omega) (by omega)
          rw [show 2 * m + 1 + (2 ^ (len + 1 + 3 * (i / 2)) - 1 - (2 * D + 1) * 2 ^ (3 * (i / 2)))
            = 2 * m + (2 ^ (len + 1 + 3 * (i / 2)) - (2 * D + 1) * 2 ^ (3 * (i / 2))) by omega] at h6
          exact (h5.trans' h6).mono (by omega)
      · have ei : 2 * (i / 2) + 1 = i := by omega
        rw [hi, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false] at h
        have h5 := r2 (i / 2) (Lw len (2 ^ len - 1 - D)) (rc m)
        rw [ei, ← Lw_push _ _ _ hD'] at h5
        have h5 := h1.trans' (reachN_of (n := 1) h5 (by omega))
        have hs := hlt (3 * (i / 2) + 2)
        cases hm : m == 0 with
        | true =>
          rw [hm] at h
          cases h
          obtain rfl := eq_of_beq hm
          have e : cons false (rc 0) = rc 0 := by
            show cons false (cons false blank) = cons false blank
            simp only [cons_false_blank]
          rw [e] at h5
          have h6 := toZ (len + 1 + (3 * (i / 2) + 2)) _ 0 (show 2 ^ (len + 1 + (3 * (i / 2) + 2)) - 1
            - (2 * D + 1) * 2 ^ (3 * (i / 2) + 2) < _ by omega)
          rw [Nat.zero_add] at h6
          exact (h5.trans' h6).mono (by omega)
        | false =>
          rw [hm, Bool.cond_false] at h
          obtain ⟨i', m', h2, h3, h4⟩ := split_spec _ h
          have h6 := go_spec f _ _ 0 i' m' (by omega) hs h2
          rw [← gp0_zero, ← h3] at h6
          exact (h5.trans' h6).mono (by omega)

/-- One round: the next configuration `Z L v`. -/
def rnd (L v : Nat) : Option (Nat × Nat) := split (go 1000000 L 0 1) (v + 1)

theorem rnd_spec {L v L' v' : Nat} (h : rnd L v = some (L', v')) : ReachN (v' - v + 1) (Z L v) (Z L' v') := by
  unfold rnd at h
  obtain ⟨i, m, h1, h2, h3⟩ := split_spec _ h
  have h4 := go_spec _ _ _ _ i m (by omega) (Nat.two_pow_pos L) h1
  refine (ReachN.trans' (m := 1) ?_ h4).mono (by omega)
  refine reachN_of (t := 8 * L + 6 * i + 11) ?_ (by omega)
  have h5 := turn L i (z2 (rc m))
  rw [← rc_ones, ← h2, Nat.add_sub_cancel, ← Lw_zero, ← Lw_full, ← Ew_one] at h5
  exact h5

/-- The rounds from `Z L m`, one by one. -/
def orbit (L m : Nat) : Nat → Option (Nat × Nat)
  | 0 => some (L, m)
  | n + 1 => match orbit L m n with
    | none => none
    | some s => rnd s.1 s.2

theorem orbit_spec (L m : Nat) : ∀ (n : Nat) {s : Nat × Nat}, orbit L m n = some s → ReachN n (Z L m) (Z s.1 s.2)
  | 0, s, h => by
    obtain rfl := Option.some.inj h
    exact ⟨0, by omega, rfl⟩
  | n + 1, s, h => by
    unfold orbit at h
    split at h
    · cases h
    · rename_i s1 hs
      exact ((orbit_spec L m n hs).trans' (rnd_spec h)).mono (by omega)

/-- **If the rounds from a reached `Z L m` never stop, the machine never halts.** -/
theorem not_halts_of_orbit {L m : Nat} (h0 : ReachN 0 init (Z L m)) (h : ∀ n, orbit L m n ≠ none) :
    ¬ HaltsFromBlank := by
  rintro ⟨n, c', hn, hstep⟩
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp (h (n + 1))
  obtain ⟨t, ht, hr⟩ := h0.trans' (orbit_spec L m (n + 1) hs)
  have := TM.steps_halt trans hn hstep (t - n - 1)
  rw [show n + (t - n - 1 + 1) = t by omega, show TM.steps trans t init = _ from hr] at this
  cases this

/-- `2^j` rounds. -/
def rounds : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, s => rnd s.1 s.2
  | j + 1, s => match rounds j s with
    | none => none
    | some s' => rounds j s'

theorem rounds_spec : ∀ (j : Nat) {s s' : Nat × Nat}, rounds j s = some s' →
    ReachN (s'.2 - s.2) (Z s.1 s.2) (Z s'.1 s'.2)
  | 0, _, _, h => (rnd_spec h).mono (by omega)
  | j + 1, s, s', h => by
    unfold rounds at h
    split at h
    · cases h
    · rename_i s1 hs
      exact ((rounds_spec j hs).trans' (rounds_spec j h)).mono (by omega)

end RoundMap

end H98225