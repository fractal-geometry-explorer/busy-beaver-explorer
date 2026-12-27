import Machine

/-!
# The round map, from the table of the machine

The tape is two binary counters around `1 0 B>`.

* `Lw len k`: the left counter, `len` digits, lowest digit next to the head; read from the head outwards a digit 1 is
  `0 1` and a digit 0 is `1 1`; beyond the digits one more `1`, then blank tape.  It counts down.
* `Ew w c T`: `w + 1` digits, lowest first, each digit in one cell and four 0s between two digits, then `T`.
  It counts up.  `rc m` is the counter `m` on blank tape.
* `BC len k r`: the head in state B between the two, `r` the right side.

`cyc` is one count (left minus one, right plus one), `turn` what happens when the left counter is 0, `ov_even` and
`ov_odd` what happens when a right counter in front of a gap is full.  `Z L m` is the configuration with the left counter
at 0 and `2 m` on the right; `rnd` computes the next such configuration with a few operations on numbers, and
`rnd_spec` proves it, with a bound on the number of steps.

This is the round map F of busycoq pull request 40 (Andrew McKnight), for odd X, with X = 2 m + 1 (his model is
`SOC25Model` in busycoq's `Eqv_WordPairs.v`).  Here it is proved from the table, with step counts.
-/

namespace H150065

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

theorem rep_five (b : Bool) (n : Nat) (s : Tape) : rep n [b, b, b, b, b] s = rep (5 * n) [b] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 5 * (n + 1) = 5 * n + 1 + 1 + 1 + 1 + 1 by omega]; rfl

theorem rep_two (b : Bool) (n : Nat) (s : Tape) : rep n [b, b] s = rep (2 * n) [b] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega]; rfl

theorem rep_one_cons (b : Bool) (n : Nat) (s : Tape) : rep n [b] (cons b s) = cons b (rep n [b] s) :=
  rep_app_comm n [b] s

/-- Four 0s. -/
def z4 (T : Tape) : Tape := cons false (cons false (cons false (cons false T)))

theorem A_left (n : Nat) (L R : Tape) :
    steps n ⟨rep n [true] L, cons true R, .A⟩ = some ⟨L, cons true (rep n [true] R), .A⟩ :=
  TM.steps_congr trans (Nat.mul_one n)
    (cross_l trans (u := [true]) (w := [true]) (v := [true]) (s := 1) (fun _ _ => rfl) n L R)

theorem C_left (n : Nat) (L R : Tape) :
    steps n ⟨rep n [true] L, cons true R, .C⟩ = some ⟨L, cons true (rep n [false] R), .C⟩ :=
  TM.steps_congr trans (Nat.mul_one n)
    (cross_l trans (u := [true]) (w := [true]) (v := [false]) (s := 1) (fun _ _ => rfl) n L R)

theorem B_pairs (n : Nat) (L R : Tape) :
    steps (n * 2) ⟨L, rep (2 * n) [true] R, .B⟩ = some ⟨rep n [false, true] L, R, .B⟩ := by
  rw [← rep_two]
  exact cross_r trans (u := []) (w := [true, true]) (v := [false, true]) (s := 2) (fun _ _ => rfl) n L R

theorem B_ones (n : Nat) (L R : Tape) :
    steps (n * 5) ⟨L, rep n [true, false, false, false, false] R, .B⟩ = some ⟨rep (5 * n) [true] L, R, .B⟩ := by
  rw [← rep_five]
  exact cross_r trans (u := []) (w := [true, false, false, false, false]) (v := [true, true, true, true, true]) (s := 5)
    (fun _ _ => rfl) n L R

/-- B crosses `t` digits 1, turns at a 0 and comes back to the `1` left of the head's `0`. -/
theorem into (t : Nat) (Y r : Tape) :
    steps (10 * t + 2) ⟨cons false (cons true Y), rep t [true, false, false, false, false] (cons false r), .B⟩
      = some ⟨Y, cons true (cons true (rep (5 * t) [false] (cons true r))), .A⟩ := by
  refine TM.steps_congr trans (a := t * 5 + (5 * t + 2)) (by omega) (TM.steps_seq trans (B_ones t _ _) ?_)
  cases t with
  | zero => rfl
  | succ t =>
    rw [show 5 * (t + 1) = 5 * t + 4 + 1 by omega]
    refine TM.steps_congr trans (a := 1 + ((5 * t + 4) + 2)) (by omega)
      (TM.steps_seq trans (c' := ⟨rep (5 * t + 4) [true] (cons false (cons true Y)), cons true (cons true r), .C⟩) rfl ?_)
    refine TM.steps_seq trans (C_left (5 * t + 4) _ _) ?_
    rfl

/-- One count: the left counter loses 1, the right one gains 1. -/
theorem cyc (a t : Nat) (l r : Tape) :
    steps (4 * a + 10 * t + 6)
      ⟨cons false (cons true (rep a [true, true] (cons false (cons true l)))),
        rep t [true, false, false, false, false] (cons false r), .B⟩
      = some ⟨cons false (cons true (rep a [false, true] (cons true (cons true l)))),
        rep t [false, false, false, false, false] (cons true r), .B⟩ := by
  refine TM.steps_congr trans (a := (10 * t + 2) + (2 * a + (2 + (a + 1) * 2))) (by omega)
    (TM.steps_seq trans (into t _ _) ?_)
  rw [rep_two, rep_five]
  refine TM.steps_seq trans (A_left (2 * a) _ _) ?_
  refine TM.steps_seq trans (c' := ⟨cons true (cons true l), rep (2 * (a + 1)) [true] (rep (5 * t) [false] (cons true r)), .B⟩)
    ?_ (B_pairs (a + 1) _ _)
  rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, rep_succ, rep_succ, rep_one_cons]
  rfl

/-- The left counter is 0 and the right one ends in a digit 0: one more digit on the left, all digits 1. -/
theorem turn (L : Nat) (r : Tape) :
    steps (4 * L + 9) ⟨cons false (cons true (rep L [true, true] (cons true blank))), cons false (z4 r), .B⟩
      = some ⟨cons false (cons true (rep (L + 1) [false, true] (cons true blank))), z4 r, .B⟩ := by
  refine TM.steps_congr trans (a := 2 + ((2 * L + 1) + (2 + (L + 2) * 2))) (by omega)
    (TM.steps_seq trans (into 0 _ _) ?_)
  rw [rep_two, show rep (2 * L) [true] (cons true blank) = rep (2 * L + 1) [true] blank from rep_one_cons _ _ _]
  refine TM.steps_seq trans (A_left (2 * L + 1) _ _) ?_
  refine TM.steps_seq trans (c' := ⟨cons true blank, rep (2 * (L + 2)) [true] (z4 r), .B⟩) ?_ (B_pairs (L + 2) _ _)
  have e : rep (2 * (L + 2)) [true] (z4 r)
      = cons true (cons true (rep (2 * L) [true] (cons true (cons true (z4 r))))) := by
    rw [show 2 * (L + 2) = 2 + (2 * L + 2) by omega, rep_add, rep_add (2 * L) 2]; rfl
  rw [e]
  rfl

/-- A full right counter of `t + 1` digits in front of a gap of three 0s. -/
theorem ov (t : Nat) (l r : Tape) :
    steps (10 * t + 10) ⟨cons false (cons true l), rep t [true, false, false, false, false]
        (cons true (cons false (cons false (cons false (cons true (z4 r)))))), .B⟩
      = some ⟨cons true (cons true l), rep (5 * t + 5) [true] (z4 r), .B⟩ := by
  refine TM.steps_congr trans (a := t * 5 + (4 + ((5 * t + 4) + 2))) (by omega) (TM.steps_seq trans (B_ones t _ _) ?_)
  refine TM.steps_seq trans (c' := ⟨rep (5 * t + 4) [true] (cons false (cons true l)), cons true (z4 r), .A⟩) rfl ?_
  refine TM.steps_seq trans (A_left (5 * t + 4) _ _) ?_
  rfl

theorem ov_even (a : Nat) (l r : Tape) :
    steps (30 * a + 14) ⟨cons false (cons true l), rep (2 * a) [true, false, false, false, false]
        (cons true (cons false (cons false (cons false (cons true (z4 r)))))), .B⟩
      = some ⟨cons false (cons true (rep (5 * a + 1) [false, true] (cons true (cons true l)))), cons true (z4 r), .B⟩ := by
  refine TM.steps_congr trans (a := (10 * (2 * a) + 10) + (5 * a + 2) * 2) (by omega)
    (TM.steps_seq trans (ov (2 * a) _ _) ?_)
  rw [show 5 * (2 * a) + 5 = 2 * (5 * a + 2) + 1 by omega, rep_add]
  exact B_pairs (5 * a + 2) _ _

theorem ov_odd (a : Nat) (l r : Tape) :
    steps (30 * a + 30) ⟨cons false (cons true l), rep (2 * a + 1) [true, false, false, false, false]
        (cons true (cons false (cons false (cons false (cons true (z4 r)))))), .B⟩
      = some ⟨cons false (cons true (rep (5 * a + 4) [false, true] (cons true (cons true l)))), z4 r, .B⟩ := by
  refine TM.steps_congr trans (a := (10 * (2 * a + 1) + 10) + (5 * a + 5) * 2) (by omega)
    (TM.steps_seq trans (ov (2 * a + 1) _ _) ?_)
  rw [show 5 * (2 * a + 1) + 5 = 2 * (5 * a + 5) by omega]
  exact B_pairs (5 * a + 5) _ _

/-! ## The counters as numbers -/

def Lw : Nat → Nat → Tape
  | 0, _ => cons true blank
  | n + 1, k => cons (k % 2 == 0) (cons true (Lw n (k / 2)))

def Ew : Nat → Nat → Tape → Tape
  | 0, c, T => cons (c % 2 == 1) T
  | w + 1, c, T => cons (c % 2 == 1) (z4 (Ew w (c / 2) T))

def rc (m : Nat) : Tape := Ew m m blank

def BC (len k : Nat) (r : Tape) : Config := ⟨cons false (cons true (Lw len k)), r, .B⟩

/-- The left counter at 0, `2 m` on the right. -/
def Z (L m : Nat) : Config := BC L 0 (rc (2 * m))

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

/-- `s` digits 1, a digit 0, the digits of `k`. -/
theorem Lw_push (len k s : Nat) : Lw (len + 1 + s) ((2 * k + 1) * 2 ^ s - 1)
    = rep s [false, true] (cons true (cons true (Lw len k))) := by
  rw [Lw_ones]
  simp only [Lw, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
  rfl

theorem Ew_inc : ∀ (w c : Nat) (T : Tape), c + 1 < 2 ^ (w + 1) → ∃ t z,
    Ew w c T = rep t [true, false, false, false, false] (cons false z) ∧
      Ew w (c + 1) T = rep t [false, false, false, false, false] (cons true z)
  | 0, c, T, h => by
    obtain rfl : c = 0 := by simp at h; omega
    exact ⟨0, T, rfl, rfl⟩
  | w + 1, c, T, h => by
    rw [pow_succ'] at h
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · refine ⟨0, z4 (Ew w (c / 2) T), ?_, ?_⟩
      · simp [Ew, hc]
      · simp [Ew, show (c + 1) % 2 = 1 by omega, show (c + 1) / 2 = c / 2 by omega]
    · obtain ⟨t, z, h1, h2⟩ := Ew_inc w (c / 2) T (by omega)
      refine ⟨t + 1, z, ?_, ?_⟩
      · simp only [Ew, hc, h1]; rfl
      · simp only [Ew, show (c + 1) % 2 = 0 by omega, show (c + 1) / 2 = c / 2 + 1 by omega, h2]; rfl

theorem Ew_full (T : Tape) : ∀ w : Nat,
    Ew w (2 ^ (w + 1) - 1) T = rep w [true, false, false, false, false] (cons true T)
  | 0 => rfl
  | w + 1 => by
    have h := pow_succ' (w + 1)
    have h2 := Nat.two_pow_pos (w + 1)
    simp only [Ew, show (2 ^ (w + 1 + 1) - 1) % 2 = 1 by omega,
      show (2 ^ (w + 1 + 1) - 1) / 2 = 2 ^ (w + 1) - 1 by omega, Ew_full T w]
    rfl

theorem z4_blank : z4 blank = blank := by unfold z4; simp only [cons_false_blank]

theorem Ew_pad1 : ∀ (w m : Nat), m < 2 ^ (w + 1) → Ew (w + 1) m blank = Ew w m blank
  | 0, m, h => by
    have : m / 2 = 0 := by simp at h; omega
    simp only [Ew, this]
    show cons _ (z4 (cons false blank)) = _
    rw [cons_false_blank, z4_blank]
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

theorem rc_step (m : Nat) : rc m = cons (m % 2 == 1) (z4 (rc (m / 2))) := by
  have h := lt_two_pow_succ m
  rw [rc_eq (m + 1) m (by rw [pow_succ']; omega), rc_eq m (m / 2) (by omega)]; rfl

/-- What follows the first digits after an overflow: three 0s, a digit 1, the counter `m`. -/
def gap (m : Nat) : Tape := cons false (cons false (cons false (cons true (z4 (rc m)))))

theorem z4_rc (m : Nat) : ∀ i : Nat, z4 (rc ((2 * m + 1) * 2 ^ i)) = Ew i 0 (gap m)
  | 0 => by
    rw [Nat.pow_zero, Nat.mul_one, rc_step, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]; rfl
  | i + 1 => by
    have e : (2 * m + 1) * 2 ^ (i + 1) = 2 * ((2 * m + 1) * 2 ^ i) := by rw [pow_succ', Nat.mul_left_comm]
    rw [e, rc_step, Nat.mul_mod_right, Nat.mul_div_right _ (by omega), z4_rc m i]
    simp only [Ew, Nat.zero_div, ← z4_rc m i]; rfl

/-! ## Runs of counts, and the overflow -/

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

/-- A gap with an even number `i` of digits 0 behind it: the counter on the right is regular again, and the left one
counts down to 0. -/
theorem gap_even (len k a m : Nat) (hk : k < 2 ^ len) (hn : 2 ^ (2 * a + 1) - 1 ≤ k) :
    ReachN ((2 * (k - (2 ^ (2 * a + 1) - 1)) + 1) * 2 ^ (5 * a)) (BC len k (z4 (rc ((2 * m + 1) * 2 ^ (2 * a)))))
      (Z (len + 1 + (5 * a + 1)) (m + (2 * (k - (2 ^ (2 * a + 1) - 1)) + 1) * 2 ^ (5 * a))) := by
  have h2 := Nat.two_pow_pos (2 * a + 1)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + (2 ^ (2 * a + 1) - 1) := ⟨k - (2 ^ (2 * a + 1) - 1), by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := counts len k' (2 * a) 0 (gap m) (2 ^ (2 * a + 1) - 1) hk (by omega)
  rw [← z4_rc, Nat.zero_add, Ew_full] at h1
  have h3 := ov_even a (Lw len k') (rc m)
  rw [← Lw_push] at h3
  generalize hN : (2 * k' + 1) * 2 ^ (5 * a) = N at *
  have hN1 : (2 * k' + 1) * 2 ^ (5 * a + 1) = 2 * N := by rw [pow_succ', Nat.mul_left_comm, hN]
  have hN0 : 0 < N := by rw [← hN]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hlt : 2 * N - 1 < 2 ^ (len + 1 + (5 * a + 1)) := by
    have : (2 * k' + 1) * 2 ^ (5 * a + 1) ≤ 2 ^ (len + 1) * 2 ^ (5 * a + 1) :=
      Nat.mul_le_mul_right _ (by rw [pow_succ']; omega)
    rw [hN1, ← Nat.pow_add] at this
    omega
  rw [hN1] at h3
  have e : cons true (z4 (rc m)) = rc (2 * m + 1) := by
    rw [rc_step (2 * m + 1), show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]; rfl
  have h3' : ReachN 0 (BC len k' (rep (2 * a) [true, false, false, false, false] (cons true (gap m))))
      (BC (len + 1 + (5 * a + 1)) (2 * N - 1) (Ew (2 * m + 2 * N) (2 * m + 1) blank)) := by
    rw [← rc_eq (2 * m + 2 * N) (2 * m + 1) (by have := lt_two_pow_succ (2 * m + 2 * N); omega), ← e]
    exact reachN_of (t := 30 * a + 14) h3 (Nat.zero_le _)
  have h4 := counts (len + 1 + (5 * a + 1)) 0 (2 * m + 2 * N) (2 * m + 1) blank (2 * N - 1) (by omega)
    (by have := lt_two_pow_succ (2 * m + 2 * N); omega)
  rw [show 2 * m + 1 + (2 * N - 1) = 2 * (m + N) by omega,
    ← rc_eq (2 * m + 2 * N) (2 * (m + N)) (by have := lt_two_pow_succ (2 * m + 2 * N); omega), Nat.zero_add] at h4
  exact ((h1.trans' h3').trans' h4).mono (by omega)

/-- A gap with an odd number of digits 0 behind it: the gap moves on to the next digit 1. -/
theorem gap_odd (len k a m : Nat) (hk : k < 2 ^ len) (hn : 2 ^ (2 * a + 2) - 1 ≤ k) :
    ReachN 0 (BC len k (z4 (rc ((2 * m + 1) * 2 ^ (2 * a + 1)))))
      (BC (len + 1 + (5 * a + 4)) ((2 * (k - (2 ^ (2 * a + 2) - 1)) + 1) * 2 ^ (5 * a + 4) - 1) (z4 (rc m))) := by
  have h2 := Nat.two_pow_pos (2 * a + 2)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + (2 ^ (2 * a + 2) - 1) := ⟨k - (2 ^ (2 * a + 2) - 1), by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := counts len k' (2 * a + 1) 0 (gap m) (2 ^ (2 * a + 2) - 1) hk (by
    show 0 + (2 ^ (2 * a + 2) - 1) < 2 ^ (2 * a + 2); omega)
  rw [← z4_rc, Nat.zero_add, show 2 * a + 2 = 2 * a + 1 + 1 from rfl, Ew_full] at h1
  have h3 := ov_odd a (Lw len k') (rc m)
  rw [← Lw_push] at h3
  exact (h1.trans' (reachN_of (n := 0) h3 (by omega))).mono (by omega)

/-! ## The round map on numbers -/

/-- The gap in front of the counter `m · 2^i`, the left counter at `k`: the next `Z L m`, or `none` (no digit 1 is
left, the fuel is spent, or the left counter is too small; the last case does not occur). -/
def gapGo : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | f + 1, len, k, i, m =>
    bif m % 2 == 0 then gapGo f len k (i + 1) (m / 2)
    else bif Nat.ble (2 ^ (i + 1) - 1) k then
      bif i % 2 == 0 then
        some (len + 1 + (5 * (i / 2) + 1), m / 2 + (2 * (k - (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2)))
      else gapGo f (len + 1 + (5 * (i / 2) + 4)) ((2 * (k - (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2) + 4) - 1) 0 (m / 2)
    else none

theorem gapGo_spec : ∀ (f len k i m : Nat) {L' m' : Nat}, k < 2 ^ len → gapGo f len k i m = some (L', m') →
    ReachN (m' - m) (BC len k (z4 (rc (m * 2 ^ i)))) (Z L' m')
  | 0, _, _, _, _, _, _, _, h => by cases h
  | f + 1, len, k, i, m, L', m', hk, h => by
    unfold gapGo at h
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · rw [hm] at h
      have := gapGo_spec f len k (i + 1) (m / 2) hk h
      rw [pow_succ', ← Nat.mul_assoc, show m / 2 * 2 = m by omega] at this
      exact this.mono (by omega)
    · rw [hm, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false] at h
      have em : 2 * (m / 2) + 1 = m := by omega
      cases hb : Nat.ble (2 ^ (i + 1) - 1) k with
      | false => rw [hb] at h; cases h
      | true =>
        rw [hb, Bool.cond_true] at h
        have hn := Nat.ble_eq.mp hb
        rcases Nat.mod_two_eq_zero_or_one i with hi | hi
        · rw [hi, BEq.rfl, Bool.cond_true] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ei : 2 * (i / 2) = i := by omega
          have := gap_even len k (i / 2) (m / 2) hk (by rw [ei]; exact hn)
          rw [em, ei] at this
          exact this.mono (by omega)
        · rw [hi, show ((1 : Nat) == 0) = false from rfl, Bool.cond_false] at h
          have ei : 2 * (i / 2) + 1 = i := by omega
          have h1 := gap_odd len k (i / 2) (m / 2) hk (by rw [show 2 * (i / 2) + 2 = i + 1 by omega]; exact hn)
          rw [em, ei, show 2 * (i / 2) + 2 = i + 1 by omega] at h1
          have hlt : (2 * (k - (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2) + 4) - 1 < 2 ^ (len + 1 + (5 * (i / 2) + 4)) := by
            have a1 : (2 * (k - (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2) + 4) ≤ 2 ^ (len + 1) * 2 ^ (5 * (i / 2) + 4) :=
              Nat.mul_le_mul_right _ (by rw [pow_succ']; omega)
            rw [← Nat.pow_add] at a1
            have := Nat.two_pow_pos (len + 1 + (5 * (i / 2) + 4))
            omega
          have h2 := gapGo_spec f _ _ 0 (m / 2) hlt h
          rw [Nat.pow_zero, Nat.mul_one] at h2
          exact (h1.trans' h2).mono (by omega)

/-- One round: the next configuration `Z L m`. -/
def rnd (L m : Nat) : Option (Nat × Nat) := gapGo (L + 5) (L + 1) (2 ^ (L + 1) - 1) 0 m

theorem rnd_spec {L m L' m' : Nat} (h : rnd L m = some (L', m')) : ReachN (m' - m + 1) (Z L m) (Z L' m') := by
  have hp := Nat.two_pow_pos (L + 1)
  have h2 := gapGo_spec _ _ _ 0 m (by omega) h
  rw [Nat.pow_zero, Nat.mul_one] at h2
  refine (ReachN.trans' (m := 1) ?_ h2).mono (by omega)
  refine reachN_of (t := 4 * L + 9) ?_ (by omega)
  unfold Z BC
  rw [Lw_zero, Lw_full, rc_step (2 * m), Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]
  exact turn L (rc m)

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

/-! ## Many rounds, written so that Lean's kernel can evaluate them -/

/-- `force x f = f x`; the kernel evaluates `x` to a numeral before it goes on. -/
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

/-- `gapGo` with its arguments evaluated at every step, except `k`: the kernel finds a stored numeral by its lowest 64
bits, and those of `k` are nearly always the same, so numerals for `k` would make it slower and slower. -/
def gapF : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | f + 1, len, k, i, m =>
    bif m % 2 == 0 then force (i + 1) fun i => force (m / 2) fun m => gapF f len k i m
    else bif Nat.ble (2 ^ (i + 1) - 1) k then
      bif i % 2 == 0 then
        force (len + 1 + (5 * (i / 2) + 1)) fun len =>
          force (m / 2 + (2 * (k - (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2))) fun m => some (len, m)
      else force (len + 1 + (5 * (i / 2) + 4)) fun len =>
        force (m / 2) fun m => gapF f len ((2 * (k - (2 ^ (i + 1) - 1)) + 1) * 2 ^ (5 * (i / 2) + 4) - 1) 0 m
    else none

theorem gapF_eq : ∀ (f len k i m : Nat), gapF f len k i m = gapGo f len k i m
  | 0, _, _, _, _ => rfl
  | f + 1, len, k, i, m => by simp only [gapF, gapGo, force_eq, gapF_eq f]

/-- `2^j` rounds. -/
def rounds : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, (L, m) => force (L + 5) fun f => force (L + 1) fun l => gapF f l (2 ^ l - 1) 0 m
  | j + 1, s => match rounds j s with
    | none => none
    | some s' => rounds j s'

theorem rounds_spec : ∀ (j : Nat) {s s' : Nat × Nat}, rounds j s = some s' →
    ReachN (s'.2 - s.2) (Z s.1 s.2) (Z s'.1 s'.2)
  | 0, (L, m), (L', m'), h => by
    simp only [rounds, force_eq, gapF_eq] at h
    exact (rnd_spec h).mono (by omega)
  | j + 1, s, s', h => by
    unfold rounds at h
    split at h
    · cases h
    · rename_i s1 hs
      exact ((rounds_spec j hs).trans' (rounds_spec j h)).mono (by omega)

end RoundMap

end H150065
