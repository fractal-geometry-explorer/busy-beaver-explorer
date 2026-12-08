import Carry
/-!
# Whole stretches of the late regime

The left counter `x` as `m` binary digits (`000`/`111`, least significant next to the engine, after one blank cell),
the right counter `z` as `k` base-4 words (least significant first, after two blank cells).  `count1`/`count2`
(Carry.lean) make one count, `x ↦ x + 1`, `z ↦ z + 2`; here they are put on these encodings and iterated:
`stretch` jumps `n` counts at once, for any `m`, `k`, `x`, `z` with no overflow on the way and `z` odd.
-/
namespace H51101
open TM

def dig (b : Bool) : List Bool := if b then [true, true, true] else [false, false, false]

def Lenc : List Bool → Tape → Tape
  | [], P => P
  | b :: bs, P => app (dig b) (Lenc bs P)

def lbits : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, x => (x % 2 == 1) :: lbits m (x / 2)

def Zenc : List Nat → Tape → Tape
  | [], R => R
  | d :: ds, R => app (zw d) (Zenc ds R)

def zdig : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, z => (z % 4) :: zdig k (z / 4)

theorem Lenc_rep (t : Nat) (b : Bool) (rest : List Bool) (P : Tape) :
    Lenc (List.replicate t b ++ rest) P = rep t (dig b) (Lenc rest P) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [List.replicate_succ, List.cons_append, Lenc, ih, rep_succ]

theorem Zenc_rep (j d : Nat) (rest : List Nat) (R : Tape) :
    Zenc (List.replicate j d ++ rest) R = rep j (zw d) (Zenc rest R) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, List.cons_append, Zenc, ih, rep_succ]

theorem linc (m x : Nat) (h : x + 1 < 2 ^ m) : ∃ t rest,
    lbits m x = List.replicate t true ++ false :: rest ∧
    lbits m (x + 1) = List.replicate t false ++ true :: rest := by
  induction m generalizing x with
  | zero => simp at h
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · refine ⟨0, lbits m (x / 2), ?_, ?_⟩
      · simp [lbits, hx]
      · have e1 : (x + 1) % 2 = 1 := by omega
        have e2 : (x + 1) / 2 = x / 2 := by omega
        simp [lbits, e1, e2]
    · have h' : x / 2 + 1 < 2 ^ m := by rw [Nat.pow_succ] at h; omega
      obtain ⟨t, rest, h1, h2⟩ := ih (x / 2) h'
      refine ⟨t + 1, rest, ?_, ?_⟩
      · simp [lbits, hx, h1, List.replicate_succ]
      · have e1 : (x + 1) % 2 = 0 := by omega
        have e2 : (x + 1) / 2 = x / 2 + 1 := by omega
        simp [lbits, e1, e2, h2, List.replicate_succ]

theorem zinc (k z : Nat) (h : z + 1 < 4 ^ k) : ∃ j v rest, v < 3 ∧
    zdig k z = List.replicate j 3 ++ v :: rest ∧
    zdig k (z + 1) = List.replicate j 0 ++ (v + 1) :: rest := by
  induction k generalizing z with
  | zero => simp at h
  | succ k ih =>
    by_cases h3 : z % 4 = 3
    · have h' : z / 4 + 1 < 4 ^ k := by rw [Nat.pow_succ] at h; omega
      obtain ⟨j, v, rest, hv, h1, h2⟩ := ih (z / 4) h'
      refine ⟨j + 1, v, rest, hv, ?_, ?_⟩
      · simp [zdig, h3, h1, List.replicate_succ]
      · have e1 : (z + 1) % 4 = 0 := by omega
        have e2 : (z + 1) / 4 = z / 4 + 1 := by omega
        simp [zdig, e1, e2, h2, List.replicate_succ]
    · refine ⟨0, z % 4, zdig k (z / 4), by omega, ?_, ?_⟩
      · simp [zdig]
      · have e1 : (z + 1) % 4 = z % 4 + 1 := by omega
        have e2 : (z + 1) / 4 = z / 4 := by omega
        simp [zdig, e1, e2]

/-- One count on the encodings. -/
theorem count_num (m k x z : Nat) (hx : x + 1 < 2 ^ m) (hz : z + 2 < 4 ^ (k + 1)) (hodd : z % 2 = 1)
    (P R : Tape) : ∃ n, steps n
      ⟨app [false] (Lenc (lbits m x) P), app [false] (app [false] (Zenc (zdig (k + 1) z) R)), .D⟩ =
      some ⟨app [false] (Lenc (lbits m (x + 1)) P),
        app [false] (app [false] (Zenc (zdig (k + 1) (z + 2)) R)), .D⟩ := by
  obtain ⟨t, rest, hl1, hl2⟩ := linc m x hx
  have eL1 : app [false] (Lenc (lbits m x) P) =
      app [false] (rep (3 * t) [true] (app [false, false, false] (Lenc rest P))) := by
    rw [hl1, Lenc_rep, rep_three]; rfl
  have eL2 : app [false] (Lenc (lbits m (x + 1)) P) =
      rep (3 * t + 1) [false] (app [true, true, true] (Lenc rest P)) := by
    rw [hl2, Lenc_rep, rep_succ, rep_three]; rfl
  rw [eL1, eL2]
  by_cases h1 : z % 4 = 1
  · have ez1 : zdig (k + 1) z = 1 :: zdig k (z / 4) := by simp [zdig, h1]
    have ez2 : zdig (k + 1) (z + 2) = 3 :: zdig k (z / 4) := by
      have e1 : (z + 2) % 4 = 3 := by omega
      have e2 : (z + 2) / 4 = z / 4 := by omega
      simp [zdig, e1, e2]
    rw [ez1, ez2]
    exact ⟨_, count1 (3 * t) (Lenc rest P) (Zenc (zdig k (z / 4)) R)⟩
  · have h3 : z % 4 = 3 := by omega
    have h' : z / 4 + 1 < 4 ^ k := by rw [Nat.pow_succ] at hz; omega
    obtain ⟨j, v, rest', hv, hz1, hz2⟩ := zinc k (z / 4) h'
    have ez1 : Zenc (zdig (k + 1) z) R = rep (j + 1) (zw 3) (app (zw v) (Zenc rest' R)) := by
      have : zdig (k + 1) z = List.replicate (j + 1) 3 ++ v :: rest' := by
        simp [zdig, h3, hz1, List.replicate_succ]
      rw [this, Zenc_rep]; rfl
    have ez2 : Zenc (zdig (k + 1) (z + 2)) R =
        app (zw 1) (rep j (zw 0) (app (zw (v + 1)) (Zenc rest' R))) := by
      have e1 : (z + 2) % 4 = 1 := by omega
      have e2 : (z + 2) / 4 = z / 4 + 1 := by omega
      have : zdig (k + 1) (z + 2) = 1 :: (List.replicate j 0 ++ (v + 1) :: rest') := by
        simp [zdig, e1, e2, hz2]
      rw [this]; simp only [Zenc, Zenc_rep]
    rw [ez1, ez2]
    exact ⟨_, count2 (3 * t) j v hv (Lenc rest P) (Zenc rest' R)⟩

/-- A whole stretch: `n` counts at once, for any lengths and values with no overflow on the way. -/
theorem stretch (n m k x z : Nat) (hx : x + n < 2 ^ m) (hz : z + 2 * n < 4 ^ (k + 1)) (hodd : z % 2 = 1)
    (P R : Tape) : ∃ N, steps N
      ⟨app [false] (Lenc (lbits m x) P), app [false] (app [false] (Zenc (zdig (k + 1) z) R)), .D⟩ =
      some ⟨app [false] (Lenc (lbits m (x + n)) P),
        app [false] (app [false] (Zenc (zdig (k + 1) (z + 2 * n)) R)), .D⟩ := by
  induction n generalizing x z with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := count_num m k x z (by omega) (by omega) hodd P R
    obtain ⟨b, hb⟩ := ih (x + 1) (z + 2) (by omega) (by omega) (by omega)
    refine ⟨a + b, ?_⟩
    have e1 : x + 1 + n = x + (n + 1) := by omega
    have e2 : z + 2 + 2 * n = z + 2 * (n + 1) := by omega
    rw [e1, e2] at hb
    exact steps_seq trans ha hb

end H51101

namespace H51101
open TM

theorem lbits_blank1 (m x : Nat) (h : x < 2 ^ m) : Lenc (lbits (m + 1) x) blank = Lenc (lbits m x) blank := by
  induction m generalizing x with
  | zero =>
    have hx : x = 0 := by simp at h; omega
    subst hx
    show app [false, false, false] blank = blank
    simp only [app, cons_false_blank]
  | succ m ih =>
    have h' : x / 2 < 2 ^ m := by rw [Nat.pow_succ] at h; omega
    show app (dig (x % 2 == 1)) (Lenc (lbits (m + 1) (x / 2)) blank) = app (dig (x % 2 == 1)) (Lenc (lbits m (x / 2)) blank)
    rw [ih (x / 2) h']

theorem lbits_blank (d m x : Nat) (h : x < 2 ^ m) : Lenc (lbits (m + d) x) blank = Lenc (lbits m x) blank := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h' : x < 2 ^ (m + d) := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
    rw [show m + (d + 1) = (m + d) + 1 from by omega, lbits_blank1 _ _ h', ih]

/-- With blank tape beyond the left counter's top digit, the left counter never overflows: its new top digits
are written on blank cells.  So a late-regime stretch ends only when the right counter overflows. -/
theorem stretch_blank (n m k x z : Nat) (hx : x < 2 ^ m) (hz : z + 2 * n < 4 ^ (k + 1)) (hodd : z % 2 = 1)
    (R : Tape) : ∃ N, steps N
      ⟨app [false] (Lenc (lbits m x) blank), app [false] (app [false] (Zenc (zdig (k + 1) z) R)), .D⟩ =
      some ⟨app [false] (Lenc (lbits (m + n) (x + n)) blank),
        app [false] (app [false] (Zenc (zdig (k + 1) (z + 2 * n)) R)), .D⟩ := by
  have hM : x + n < 2 ^ (m + n) := by
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    rw [Nat.pow_add]
    have h6 := Nat.mul_le_mul (show x + 1 ≤ 2 ^ m by omega) (show n + 1 ≤ 2 ^ n by omega)
    have h5 : (x + 1) * (n + 1) = x * n + x + n + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  have e := lbits_blank n m x hx
  rw [← e]
  exact stretch n (m + n) k x z hM hz hodd blank R

end H51101
