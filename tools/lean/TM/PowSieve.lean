import TM.Basic

/-!
# Tripling against thresholds, walked backwards

Three BB(6) holdouts (one table started in three states) follow the map

    x  ->  3x + 3k + 14 - 10·2^k     for  h k < x < h (k + 1),      h k = 5·2^k - k - 6,

and halt exactly when the orbit lands on a threshold `h t` (their `lean/Closed.lean`).  `Stp k x x'` is one step at
level `k`.  This file shows, with remainders only, that no orbit from a small start lands on `h t` for `t` in a long
range (`no_landing`, given `sweep … = true`).

* The number before `x'` is `(x' + 10·2^k - 3k - 14) / 3`.  It is whole only if `x' % 3 = 0` and `k` is odd, or
  `x' % 3 = 1` and `k` is even.
* On the last steps before a landing the level goes up by 0 or 1 a step (`window`), and by 1 or 2 at the landing.  So
  `x' % 3` settles the level before, or shows that there is no number before.
* So the walk back from `h t` needs only `2^t mod 3^d` for `d` steps (`walk`).  It ends early for almost every `t`;
  `look` starts with 36 steps on numbers below 2^63 and goes on to 100 steps when those are not enough.

An orbit from a small start needs more than 100 steps to get to `h t` with `t ≥ 600`, so a walk that ends sooner rules
out the landing.  `landing` puts this together for an orbit given step by step.  A landing on `h t` needs a tape with
more than `2^t` cells, so it comes after more than `2^t` steps (`time_ge`, `runs_to`).

The last two sections use the remainders by 3 once more.  No two numbers have the same next number (`Stp.inj`), so the runs of
the three machines never share a number (`runs_apart`), and of the `5·2^k - 2` numbers of level `k` at most `D (D + 1)` land on a
threshold within `D` steps (`few`).
-/

set_option autoImplicit false

namespace TM.PowSieve

/-- One step of the map at level `k`. -/
def Stp (k x x' : Nat) : Prop := 5 * 2 ^ k < x + k + 6 ∧ x + k + 7 < 10 * 2 ^ k ∧ x' + 10 * 2 ^ k = 3 * x + 3 * k + 14

/-- `x` is the threshold `h t`. -/
def Hit (t x : Nat) : Prop := x + t + 6 = 5 * 2 ^ t

/-! ## Levels -/

theorem pow_lt (k : Nat) : k < 2 ^ k := Nat.lt_two_pow_self

theorem pow_gap {a b c : Nat} (h : a + c ≤ b) : 2 ^ a * 2 ^ c ≤ 2 ^ b := by
  rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) h

/-- `b - a` more in the exponent outweighs `b - a` more in the sum. -/
theorem pow_mono {a b : Nat} (h : a < b) : 2 * 2 ^ a ≤ 2 ^ b ∧ 2 * 2 ^ a + b ≤ 2 ^ b + a + 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
  have h₁ : 2 ^ (a + (c + 1)) = 2 ^ a * 2 ^ (c + 1) := Nat.pow_add ..
  have h₂ := pow_lt (c + 1)
  have h₃ := Nat.mul_le_mul_left (2 ^ a) (show c + 2 ≤ 2 ^ (c + 1) by omega)
  have h₄ : 2 ^ a * (c + 2) = 2 ^ a * c + 2 * 2 ^ a := by rw [Nat.mul_add]; omega
  have h₅ : c ≤ 2 ^ a * c := Nat.le_mul_of_pos_left c (Nat.pow_pos (by decide))
  have h₆ : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
  rw [h₁]; omega

theorem level_unique {k k' x : Nat} (h₁ : 5 * 2 ^ k < x + k + 6) (h₂ : x + k + 7 < 10 * 2 ^ k)
    (h₁' : 5 * 2 ^ k' < x + k' + 6) (h₂' : x + k' + 7 < 10 * 2 ^ k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := pow_mono h; omega
  · exact h
  · have := pow_mono h; omega

theorem Stp.level_le {k k' x x' : Nat} (s : Stp k x x') (h₁ : 5 * 2 ^ k' < x' + k' + 6) (h₂ : x' + k' + 7 < 10 * 2 ^ k') :
    k ≤ k' ∧ k' ≤ k + 2 := by
  obtain ⟨a, b, c⟩ := s
  constructor
  · apply Classical.byContradiction; intro h
    have := pow_mono (show k' < k by omega); omega
  · apply Classical.byContradiction; intro h
    have h₃ := pow_gap (show k + 3 ≤ k' by omega)
    have := pow_lt k'; omega

theorem Stp.hit_level {k t x x' : Nat} (s : Stp k x x') (h : Hit t x') : k + 1 ≤ t ∧ t ≤ k + 2 := by
  obtain ⟨a, b, c⟩ := s
  unfold Hit at h
  constructor
  · apply Classical.byContradiction; intro h'
    rcases Nat.lt_or_ge t k with h'' | h''
    · have := pow_mono h''; omega
    · have : t = k := by omega
      subst this; omega
  · apply Classical.byContradiction; intro h'
    have h₃ := pow_gap (show k + 3 ≤ t by omega)
    have := pow_lt t; omega

/-! ## Just above a threshold -/

/-- `j` steps after a number a little above `h K`, the number is still at level `K`, or the path has more steps than
`3^j` allows. -/
theorem low_stays {x lev : Nat → Nat} {i K v j : Nat} (hs : ∀ m, m < j → Stp (lev (i + m)) (x (i + m)) (x (i + m + 1)))
    (hv : 0 < v) (hx : x i + K + 6 = 5 * 2 ^ K + v) (hj : 3 ^ j * (v + K + 7) < 2 ^ K) :
    ∃ w, 0 < w ∧ x (i + j) + K + 6 = 5 * 2 ^ K + w ∧ w + K + 7 ≤ 3 ^ j * (v + K + 7) := by
  induction j with
  | zero => exact ⟨v, hv, hx, by omega⟩
  | succ j ih =>
    have e : 3 ^ (j + 1) * (v + K + 7) = 3 * (3 ^ j * (v + K + 7)) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ j) 3, Nat.mul_assoc]
    rw [e] at hj
    obtain ⟨w, hw, hxw, hb⟩ := ih (fun m hm => hs m (by omega)) (by omega)
    obtain ⟨a, b, c⟩ := hs j (by omega)
    have hl : lev (i + j) = K := level_unique a b (by omega) (by omega)
    rw [hl] at c
    refine ⟨3 * w + K + 2, by omega, ?_, by rw [e]; omega⟩
    rw [show i + (j + 1) = i + j + 1 by omega]; omega

theorem low_no_hit {K w t x : Nat} (hw : 0 < w) (hx : x + K + 6 = 5 * 2 ^ K + w) (hb : w + K + 7 < 2 ^ K)
    (h : Hit t x) : False := by
  unfold Hit at h
  rcases Nat.lt_trichotomy t K with h' | h' | h'
  · have := pow_mono h'; omega
  · subst h'; omega
  · have := pow_mono h'; omega

/-- A path of the map from `x 0` to a threshold `h t` after `N` steps. -/
structure Path (x lev : Nat → Nat) (N t : Nat) : Prop where
  stp : ∀ i, i < N → Stp (lev i) (x i) (x (i + 1))
  hit : Hit t (x N)

variable {x lev : Nat → Nat} {N t : Nat}

theorem Path.level (P : Path x lev N t) {i : Nat} (h : i + 1 < N) : lev i ≤ lev (i + 1) ∧ lev (i + 1) ≤ lev i + 2 := by
  obtain ⟨a, b, -⟩ := P.stp (i + 1) h
  exact (P.stp i (by omega)).level_le a b

/-- `j` steps before the last one the level is at least `t - 2j - 2`. -/
theorem Path.level_back (P : Path x lev N t) : ∀ j, j < N → t ≤ lev (N - 1 - j) + 2 * j + 2
  | 0, h => by
    have := (P.stp (N - 1) (by omega)).hit_level (t := t) (by rw [show N - 1 + 1 = N by omega]; exact P.hit)
    rw [Nat.sub_zero]; omega
  | j + 1, h => by
    have h₁ := P.level_back j (by omega)
    have h₂ := P.level (i := N - 1 - (j + 1)) (by omega)
    rw [show N - 1 - (j + 1) + 1 = N - 1 - j by omega] at h₂
    omega

theorem pow_big (m : Nat) : 2 * (m + 300) + 3 ≤ 2 ^ (m + 120) := by
  have h₁ : 2 ^ (m + 10) * 2 ^ 1 ≤ 2 ^ (m + 120) := pow_gap (by omega)
  have h₂ : 2 ^ (m + 10) = 2 ^ m * 1024 := Nat.pow_add ..
  have := pow_lt m
  omega

theorem three_pow_small {j K : Nat} (hj : j ≤ 110) (hK : 300 ≤ K) : 3 ^ j * (2 * K + 3) < 2 ^ K := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 300 := ⟨K - 300, by omega⟩
  have h₁ : 3 ^ j ≤ 3 ^ 110 := Nat.pow_le_pow_right (by decide) hj
  have h₂ : (3 ^ 110 : Nat) < 2 ^ 180 := by decide +kernel
  have h₃ := pow_big m
  calc 3 ^ j * (2 * (m + 300) + 3) ≤ 3 ^ 110 * 2 ^ (m + 120) := Nat.mul_le_mul h₁ h₃
    _ < 2 ^ 180 * 2 ^ (m + 120) := Nat.mul_lt_mul_of_pos_right h₂ (Nat.pow_pos (by decide))
    _ = 2 ^ (m + 300) := by rw [← Nat.pow_add]; congr 1; omega

/-- **On the last 110 steps the level goes up by at most 1 a step** (before the landing itself). -/
theorem Path.window (P : Path x lev N t) (ht : 600 ≤ t) {i : Nat} (h : i + 1 < N) (hi : N ≤ i + 110) :
    lev i ≤ lev (i + 1) ∧ lev (i + 1) ≤ lev i + 1 := by
  obtain ⟨h₁, h₂⟩ := P.level h
  refine ⟨h₁, ?_⟩
  apply Classical.byContradiction; intro h₃
  have hK := P.level_back (N - 1 - (i + 1)) (by omega)
  rw [show N - 1 - (N - 1 - (i + 1)) = i + 1 by omega] at hK
  obtain ⟨a, b, c⟩ := P.stp i (by omega)
  obtain ⟨a', b', -⟩ := P.stp (i + 1) h
  generalize lev (i + 1) = K at *
  obtain rfl : K = lev i + 2 := by omega
  have e : 2 ^ (lev i + 2) = 4 * 2 ^ lev i := by rw [Nat.pow_add]; omega
  obtain ⟨v, hv⟩ : ∃ v, x (i + 1) + (lev i + 2) + 6 = 5 * 2 ^ (lev i + 2) + v ∧ 0 < v :=
    ⟨x (i + 1) + (lev i + 2) + 6 - 5 * 2 ^ (lev i + 2), by omega, by omega⟩
  have hsm := three_pow_small (j := N - (i + 1)) (K := lev i + 2) (by omega) (by omega)
  have hle : 3 ^ (N - (i + 1)) * (v + (lev i + 2) + 7) ≤ 3 ^ (N - (i + 1)) * (2 * (lev i + 2) + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨w, hw, hxw, hb⟩ := low_stays (x := x) (lev := lev) (i := i + 1) (j := N - (i + 1))
    (fun m hm => P.stp (i + 1 + m) (by omega)) hv.2 hv.1 (by omega)
  rw [show i + 1 + (N - (i + 1)) = N by omega] at hxw
  exact low_no_hit hw hxw (by omega) P.hit

/-! ## Remainders -/

/-- `a` and `b` leave the same remainder mod `m`. -/
def Cong (m a b : Nat) : Prop := ∃ z : Int, (a : Int) = b + m * z

theorem Cong.of_dvd {m m' a b : Nat} (h : Cong (m * m') a b) : Cong m a b := by
  obtain ⟨z, hz⟩ := h
  exact ⟨m' * z, by rw [hz, Int.natCast_mul, Int.mul_assoc]⟩

/-- Half of `p` modulo the odd number `m`. -/
@[inline] def half (m p : Nat) : Nat := if p % 2 = 0 then p / 2 else (p + m) / 2

theorem half_cong {m p k : Nat} (hm : m % 2 = 1) (h : Cong m p (2 ^ (k + 1))) : Cong m (half m p) (2 ^ k) := by
  obtain ⟨z, hz⟩ := h
  have e : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by rw [Nat.pow_succ]; omega
  rw [e] at hz
  unfold half
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h | h
  · obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w := ⟨z / 2, by omega⟩
    have e₂ : (m : Int) * (2 * w) = 2 * (m * w) := Int.mul_left_comm ..
    refine ⟨w, ?_⟩
    rw [e₂] at hz
    split <;> omega
  · obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    have e₂ : (m : Int) * (2 * w + 1) = 2 * (m * w) + m := by rw [Int.mul_add, Int.mul_left_comm]; omega
    have e₃ : (m : Int) * (w + 1) = m * w + m := by rw [Int.mul_add]; omega
    rw [e₂] at hz
    split
    · omega
    · exact ⟨w + 1, by rw [e₃]; omega⟩

/-- The remainder of the number before `y`, one step back at level `k` (`p` is `2^k`). -/
@[inline] def back (m y p k : Nat) : Nat := (y + 10 * p + (m - (3 * k + 14))) / 3

theorem back_cong {m d e k y p a b : Nat} (hm : m = 3 ^ (d + 1) * 3 ^ e) (hk : 3 * k + 14 ≤ m)
    (hs : b + 10 * 2 ^ k = 3 * a + 3 * k + 14) (hy : Cong (3 ^ (d + 1)) y b) (hp : Cong m p (2 ^ k)) :
    Cong (3 ^ d) (back m y p k) a := by
  obtain ⟨u, hu⟩ := hy
  rw [hm] at hp
  obtain ⟨v, hv⟩ := hp.of_dvd
  have e₁ : ((3 ^ (d + 1) : Nat) : Int) = 3 * ((3 ^ d : Nat) : Int) := by rw [Nat.pow_succ]; omega
  have e₂ : (m : Int) = 3 * (((3 ^ d : Nat) : Int) * ((3 ^ e : Nat) : Int)) := by
    rw [hm, Int.natCast_mul, e₁, Int.mul_assoc]
  rw [e₁, Int.mul_assoc] at hu hv
  generalize hq : ((3 ^ d : Nat) : Int) = q at hu hv e₁ e₂
  have e₃ : q * (u + 10 * v + ((3 ^ e : Nat) : Int)) = q * u + 10 * (q * v) + q * ((3 ^ e : Nat) : Int) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_left_comm]
  have e₄ : (back m y p k : Int) = a + (q * u + 10 * (q * v) + q * ((3 ^ e : Nat) : Int)) := by unfold back; omega
  exact ⟨u + 10 * v + ((3 ^ e : Nat) : Int), by rw [e₄, ← e₃, hq]⟩

theorem two_pow_mod (k : Nat) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]; split <;> split <;> omega

/-- What a whole number before `y` needs. -/
theorem back_parity {k a b d y : Nat} (hs : b + 10 * 2 ^ k = 3 * a + 3 * k + 14) (hy : Cong (3 ^ (d + 1)) y b) :
    y % 3 = 0 ∧ k % 2 = 1 ∨ y % 3 = 1 ∧ k % 2 = 0 := by
  have h2 := two_pow_mod k
  obtain ⟨u, hu⟩ := hy
  have e₁ : ((3 ^ (d + 1) : Nat) : Int) = 3 * ((3 ^ d : Nat) : Int) := by rw [Nat.pow_succ]; omega
  rw [e₁, Int.mul_assoc] at hu
  split at h2 <;> omega

/-- The walk back from the remainder `y` of a number at level `k` (`p` is `2^k` mod `m`), at most `d` steps: `true` if
some step has no number before it. -/
def walk (m : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | d + 1, y, p, k =>
    let r := y % 3
    if r = 2 then true
    else if (r + k) % 2 = 1 then walk m d (back m y p k) p k
    else let p' := half m p; walk m d (back m y p' (k - 1)) p' (k - 1)

theorem Path.walk_false (P : Path x lev N t) (ht : 600 ≤ t) {m : Nat} : ∀ (d i y p e : Nat), m = 3 ^ d * 3 ^ e →
    3 * lev i + 14 ≤ m → d ≤ i → i < N → N + d ≤ i + 109 → Cong (3 ^ d) y (x i) → Cong m p (2 ^ lev i) →
    walk m d y p (lev i) = false
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | d + 1, i, y, p, e, hm, hk, hd, hi, hw, hy, hp => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨h₁, h₂⟩ := P.window ht hi (by omega)
    have hs := (P.stp j (by omega)).2.2
    have hpar := back_parity hs hy
    have hodd : m % 2 = 1 := by
      rw [hm, ← Nat.pow_add, Nat.pow_mod]; simp
    have hm' : m = 3 ^ d * 3 ^ (e + 1) := by
      rw [hm, Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 3]
    simp only [walk]
    rw [ite_eq_right (by omega)]
    rcases (by omega : lev (j + 1) = lev j ∨ lev (j + 1) = lev j + 1) with hl | hl
    · rw [hl] at hp hk ⊢
      rw [ite_eq_left (by omega)]
      exact P.walk_false ht d j _ _ (e + 1) hm' hk (by omega) (by omega) (by omega) (back_cong hm hk hs hy hp) hp
    · rw [hl] at hp hk ⊢
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      have hp' := half_cong hodd hp
      exact P.walk_false ht d j _ _ (e + 1) hm' (by omega) (by omega) (by omega) (by omega)
        (back_cong hm (by omega) hs hy hp') hp'

/-- The walk back from the threshold `h t`, `d + 1` steps, with `m = 3^(d+1)` and `p` the remainder of `2^t`. -/
def gone (m d t p : Nat) : Bool :=
  let y := 5 * p + (m - (t + 6))
  let r := y % 3
  if r = 2 then true
  else
    let p₁ := half m p
    if (r + t) % 2 = 0 then walk m d (back m y p₁ (t - 1)) p₁ (t - 1)
    else let p₂ := half m p₁; walk m d (back m y p₂ (t - 2)) p₂ (t - 2)

theorem Path.gone_false (P : Path x lev N t) (ht : 600 ≤ t) {m d p : Nat} (hm : m = 3 ^ (d + 1)) (hk : 3 * t + 14 ≤ m)
    (hd : d + 1 ≤ N) (hd' : d ≤ 100) (hp : Cong m p (2 ^ t)) : gone m d t p = false := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  obtain ⟨h₁, h₂⟩ := (P.stp j (by omega)).hit_level P.hit
  have hs := (P.stp j (by omega)).2.2
  have hh := P.hit
  unfold Hit at hh
  have hodd : m % 2 = 1 := by rw [hm, Nat.pow_mod]; simp
  have hy : Cong (3 ^ (d + 1)) (5 * p + (m - (t + 6))) (x (j + 1)) := by
    obtain ⟨z, hz⟩ := hp
    refine ⟨5 * z + 1, ?_⟩
    have : (m : Int) * (5 * z + 1) = 5 * (m * z) + m := by rw [Int.mul_add, Int.mul_left_comm]; omega
    rw [← hm, this]; omega
  have hpar := back_parity hs hy
  have hm₁ : m = 3 ^ (d + 1) * 3 ^ 0 := by rw [hm, Nat.pow_zero, Nat.mul_one]
  have hm₂ : m = 3 ^ d * 3 ^ 1 := by rw [hm, Nat.pow_succ]
  simp only [gone]
  rw [ite_eq_right (by omega)]
  rcases (by omega : t = lev j + 1 ∨ t = lev j + 2) with hl | hl
  · have hp₁ : Cong m (half m p) (2 ^ lev j) := half_cong hodd (by rw [← hl]; exact hp)
    rw [ite_eq_left (by omega), show t - 1 = lev j by omega]
    exact P.walk_false ht d j _ _ 1 hm₂ (by omega) (by omega) (by omega) (by omega)
      (back_cong hm₁ (by omega) hs hy hp₁) hp₁
  · have hp₁ : Cong m (half m p) (2 ^ (lev j + 1)) := half_cong hodd (by rw [← hl]; exact hp)
    have hp₂ := half_cong hodd hp₁
    rw [ite_eq_right (by omega), show t - 2 = lev j by omega]
    exact P.walk_false ht d j _ _ 1 hm₂ (by omega) (by omega) (by omega) (by omega)
      (back_cong hm₁ (by omega) hs hy hp₂) hp₂

/-! ## A long range of thresholds -/

/-- `2^k` modulo `m`, by squaring. -/
def powMod (m k : Nat) : Nat :=
  if h : k = 0 then 1 % m
  else
    let r := powMod m (k / 2)
    if k % 2 = 0 then r * r % m else 2 * (r * r % m) % m
termination_by k
decreasing_by omega

theorem powMod_eq (m k : Nat) : powMod m k = 2 ^ k % m := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    rw [powMod]
    split
    · next h => rw [h, Nat.pow_zero]
    · next h =>
      have e := ih (k / 2) (by omega)
      have hs : 2 ^ (k / 2) * 2 ^ (k / 2) = 2 ^ (2 * (k / 2)) := by rw [← Nat.pow_add]; congr 1; omega
      simp only [e, ← Nat.mul_mod, hs]
      split
      · congr 2; omega
      · rw [Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ]; congr 2; omega

theorem cong_mod (m a : Nat) : Cong m (a % m) a :=
  ⟨-((a / m : Nat) : Int), by
    have h := Nat.div_add_mod a m
    have h' : (m : Int) * ((a / m : Nat) : Int) + ((a % m : Nat) : Int) = a := by
      rw [← Int.natCast_mul, ← Int.natCast_add, h]
    rw [Int.mul_neg]; omega⟩

/-- `3^36` and `3^101`. -/
def M : Nat := 150094635296999121
def M' : Nat := 1546132562196033993109383389296863818106322566003

/-- Threshold `t` has no path of 101 steps to it (`p` is `2^t` mod `3^36`). -/
def look (t p : Nat) : Bool := gone M 35 t p || gone M' 100 t (powMod M' t)

/-- Twice `p`, modulo `m`. -/
@[inline] def dbl (m p : Nat) : Nat := if 2 * p < m then 2 * p else 2 * p - m

/-- `look` for `n` thresholds from `t`. -/
def sweep : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, t, p => if look t p then sweep n (t + 1) (dbl M p) else false

theorem dbl_cong {m p k : Nat} (h : Cong m p (2 ^ k)) : Cong m (dbl m p) (2 ^ (k + 1)) := by
  obtain ⟨z, hz⟩ := h
  unfold dbl
  have e : (m : Int) * (2 * z) = 2 * (m * z) := Int.mul_left_comm ..
  split
  · exact ⟨2 * z, by rw [e, Nat.pow_succ]; omega⟩
  · exact ⟨2 * z - 1, by rw [Int.mul_sub, e, Nat.pow_succ]; omega⟩

theorem sweep_spec : ∀ (n t p : Nat), Cong M p (2 ^ t) → sweep n t p = true →
    ∀ s, t ≤ s → s < t + n → ∃ q, Cong M q (2 ^ s) ∧ look s q = true
  | 0, _, _, _, _, _, _, _ => by omega
  | n + 1, t, p, hp, h, s, h₁, h₂ => by
    simp only [sweep] at h
    split at h
    · next hl =>
      by_cases e : s = t
      · subst e; exact ⟨p, hp, hl⟩
      · exact sweep_spec n (t + 1) _ (dbl_cong hp) h s (by omega) (by omega)
    · cases h

/-- The thresholds from `a` up to `b` have no path of 101 steps to them. -/
def Clear (a b : Nat) : Prop := ∀ s, a ≤ s → s < b → ∃ q, Cong M q (2 ^ s) ∧ look s q = true

theorem clear_of_sweep (a n : Nat) (h : sweep n a (powMod M a) = true) : Clear a (a + n) :=
  sweep_spec n a _ (by rw [powMod_eq]; exact cong_mod _ _) h

/-- The same from a given remainder, for the kernel. -/
theorem clear_of_sweep' (a n p : Nat) (hp : p = 2 ^ a % M) (h : sweep n a p = true) : Clear a (a + n) :=
  sweep_spec n a _ (by rw [hp]; exact cong_mod _ _) h

set_option exponentiation.threshold 600 in
/-- The thresholds below level 20000, evaluated by the kernel.  `tools/lean/PowSieve` goes on to `10^10` with compiled
code. -/
theorem clear_20000 : Clear 600 20000 := clear_of_sweep' 600 19400 (2 ^ 600 % M) rfl (by decide +kernel)

theorem Clear.join {a b c : Nat} (h₁ : Clear a b) (h₂ : Clear b c) : Clear a c := fun s h h' =>
  if hb : s < b then h₁ s h hb else h₂ s (by omega) h'

theorem Path.not_look (P : Path x lev N t) (ht : 600 ≤ t) (ht' : t < 10 ^ 16) (hN : 101 ≤ N) {p : Nat}
    (hp : Cong M p (2 ^ t)) : look t p = false := by
  have h₁ := P.gone_false ht (m := M) (d := 35) (by decide +kernel) (by unfold M; omega) (by omega) (by omega) hp
  have h₂ := P.gone_false ht (m := M') (d := 100) (p := powMod M' t) (by decide +kernel) (by unfold M'; omega)
    (by omega) (by omega) (by rw [powMod_eq]; exact cong_mod _ _)
  rw [look, h₁, h₂]; rfl

/-! ## The first thresholds, forwards -/

/-- Follow the map from `x`, a number above `h k`, up to level 600: `true` if no threshold is met. -/
def fwd : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, x, k =>
    if x + k + 7 = 10 * 2 ^ k then false
    else if 10 * 2 ^ k < x + k + 7 then fwd f x (k + 1)
    else if 600 ≤ k then true
    else fwd f (3 * x + 3 * k + 14 - 10 * 2 ^ k) k

theorem Path.level_mono (P : Path x lev N t) {i : Nat} : ∀ j, i + j < N → lev i ≤ lev (i + j)
  | 0, _ => Nat.le_refl _
  | j + 1, h => Nat.le_trans (P.level_mono j (by omega)) (P.level (i := i + j) (by omega)).1

theorem Path.fwd_level (P : Path x lev N t) : ∀ (f k i : Nat), i ≤ N → 5 * 2 ^ k < x i + k + 6 →
    fwd f (x i) k = true → 600 ≤ t
  | 0, _, _, _, _, h => by cases h
  | f + 1, k, i, hi, hx, h => by
    simp only [fwd] at h
    split at h
    · cases h
    · split at h
      · next h₁ => exact P.fwd_level f (k + 1) i hi (by rw [Nat.pow_succ]; omega) h
      · next h₁ h₂ =>
        have hlt : i < N := by
          apply Classical.byContradiction; intro hge
          have hN : i = N := by omega
          have hh := P.hit
          rw [← hN] at hh
          unfold Hit at hh
          rcases Nat.lt_trichotomy t k with h' | h' | h'
          · have := pow_mono h'; omega
          · subst h'; omega
          · have := pow_mono h'; omega
        obtain ⟨a, b, c⟩ := P.stp i hlt
        have hl : lev i = k := level_unique a b hx (by omega)
        rw [hl] at c a b
        split at h
        · have h₃ := P.level_mono (i := i) (N - 1 - i) (by omega)
          have h₄ := (P.stp (N - 1) (by omega)).hit_level (t := t) (by rw [show N - 1 + 1 = N by omega]; exact P.hit)
          rw [show i + (N - 1 - i) = N - 1 by omega] at h₃
          omega
        · rw [show 3 * x i + 3 * k + 14 - 10 * 2 ^ k = x (i + 1) by omega] at h
          exact P.fwd_level f k (i + 1) hlt (by omega) h

/-- **No landing below level `T`**: an orbit from a small start that meets no threshold up to level 600 meets none
below `h T`. -/
theorem Path.no_landing (P : Path x lev N t) {T f k : Nat} (hT : T ≤ 10 ^ 16) (hc : Clear 600 T)
    (hk : 5 * 2 ^ k < x 0 + k + 6) (h₀ : x 0 < 1000) (hf : fwd f (x 0) k = true) : T ≤ t := by
  have ht := P.fwd_level f k 0 (Nat.zero_le _) hk hf
  apply Classical.byContradiction; intro h
  have hN0 : 0 < N := by
    apply Nat.pos_of_ne_zero; intro h0
    have hh := P.hit
    rw [h0] at hh; unfold Hit at hh
    have := pow_gap (show 10 + 10 ≤ t by omega)
    have := pow_lt t
    omega
  have h₁ := P.level_back (N - 1) (by omega)
  rw [Nat.sub_self] at h₁
  obtain ⟨a, b, -⟩ := P.stp 0 hN0
  have h₂ : lev 0 < 10 := by
    apply Classical.byContradiction; intro h'
    have := pow_mono (show 9 < lev 0 by omega)
    omega
  obtain ⟨q, hq, hl⟩ := hc t ht (by omega)
  rw [P.not_look ht (by omega) (by omega) hq] at hl
  cases hl

/-! ## From an orbit to a path -/

/-- A number above `h k` is a threshold or lies between two. -/
theorem level_or_hit {y : Nat} : ∀ (f k : Nat), y < k + f → 5 * 2 ^ k < y + k + 6 →
    ∃ k', Hit k' y ∨ (5 * 2 ^ k' < y + k' + 6 ∧ y + k' + 7 < 10 * 2 ^ k')
  | 0, k, h, h' => by have := pow_lt k; omega
  | f + 1, k, h, h' => by
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rcases Nat.lt_trichotomy (y + k + 7) (10 * 2 ^ k) with h₁ | h₁ | h₁
    · exact ⟨k, .inr ⟨h', h₁⟩⟩
    · exact ⟨k + 1, .inl (by unfold Hit; omega)⟩
    · exact level_or_hit f (k + 1) (by omega) (by omega)

/-- **An orbit of the map that stops has landed on a threshold `h t` with `T ≤ t`**, if the thresholds from 600 up to
`T` are clear and the start `a < 1000`, above `h k`, meets no threshold up to level 600. -/
theorem landing {orb : Nat → Option Nat} {a k f T : Nat} (h₀ : orb 0 = some a)
    (hs : ∀ i n k, orb i = some n → 0 < n → 5 * 2 ^ k < n + k + 6 → n + k + 7 < 10 * 2 ^ k →
      orb (i + 1) = some (3 * n + 3 * k + 14 - 10 * 2 ^ k))
    (hk : 5 * 2 ^ k < a + k + 6) (ha₀ : 0 < a) (ha : a < 1000) (hf : fwd f a k = true) (hT : T ≤ 10 ^ 16) (hc : Clear 600 T)
    {j : Nat} (hj : orb j = none) : ∃ i t y, T ≤ t ∧ Hit t y ∧ orb i = some y := by
  let x : Nat → Nat := fun i => (orb i).getD 0
  have hx0 : x 0 = a := by simp [x, h₀]
  have key : ∀ i, (∃ N t lev, Path x lev N t ∧ orb N = some (x N)) ∨
      (orb i = some (x i) ∧ 0 < x i ∧ (∃ k, 5 * 2 ^ k < x i + k + 6) ∧ ∃ lev : Nat → Nat, ∀ m, m < i → Stp (lev m) (x m) (x (m + 1))) := by
    intro i
    induction i with
    | zero => exact .inr ⟨by rw [hx0, h₀], by omega, ⟨k, by rw [hx0]; exact hk⟩, fun _ => 0, fun m hm => by omega⟩
    | succ i ih =>
      rcases ih with h | ⟨ho, hp, ⟨k₁, h₁⟩, lev, hl⟩
      · exact .inl h
      · obtain ⟨k₂, h | ⟨h₂, h₃⟩⟩ := level_or_hit (x i + 1) k₁ (by omega) h₁
        · exact .inl ⟨i, k₂, lev, ⟨hl, h⟩, ho⟩
        · have hn := hs i _ k₂ ho hp h₂ h₃
          have hx : x (i + 1) = 3 * x i + 3 * k₂ + 14 - 10 * 2 ^ k₂ := by
            show (orb (i + 1)).getD 0 = _; rw [hn]; rfl
          refine .inr ⟨by rw [hn, hx], by omega, ⟨k₂, by omega⟩, fun m => if m = i then k₂ else lev m, fun m hm => ?_⟩
          by_cases hm' : m = i
          · subst hm'; show Stp (if m = m then k₂ else _) _ _; rw [ite_eq_left rfl]; exact ⟨h₂, h₃, by omega⟩
          · show Stp (if m = i then k₂ else lev m) _ _; rw [ite_eq_right hm']; exact hl m (by omega)
  rcases key j with ⟨N, t, lev, P, hN⟩ | ⟨h, -⟩
  · exact ⟨N, t, x N, P.no_landing hT hc (by rw [hx0]; exact hk) (by rw [hx0]; exact ha) (by rw [hx0]; exact hf), P.hit, hN⟩
  · rw [hj] at h; cases h

/-! ## A wide tape takes long to write -/

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)}

theorem cell_lt {c : Cfg Q} : ∀ {s : Nat} {c₀ : Cfg Q} {e : Nat}, steps δ s c₀ = some c →
    (∀ i, e < i → c₀.l i = false ∧ c₀.r i = false) → ∀ i, e + s < i → c.l i = false ∧ c.r i = false
  | 0, c₀, e, h, hb, i, hi => by cases h; exact hb i hi
  | s + 1, c₀, e, h, hb, i, hi => by
    cases h₁ : step δ c₀ with
    | none => simp [steps, h₁] at h
    | some c₁ =>
      rw [steps_succ_of_step δ s h₁] at h
      refine cell_lt (e := e + 1) h (fun i hi => ?_) i (by omega)
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      have a := hb (i + 1) (by omega)
      have b := hb (i + 2 + 1) (by omega)
      simp only [step] at h₁
      split at h₁
      · cases h₁
      · cases h₁; exact ⟨a.1, b.2⟩
      · cases h₁; exact ⟨b.1, a.2⟩

/-- A 1 in cell `i` of either side of the tape takes at least `i` steps from blank tape. -/
theorem time_ge {q : Q} {s i : Nat} {c : Cfg Q} (h : steps δ s (blankCfg q) = some c)
    (hi : c.l i = true ∨ c.r i = true) : i ≤ s := by
  apply Classical.byContradiction; intro hn
  have := cell_lt h (e := 0) (fun _ _ => ⟨rfl, rfl⟩) i (by omega)
  rw [this.1, this.2] at hi; rcases hi with hi | hi <;> cases hi

/-- No halt up to step `B`, if a halt would come after a configuration reached at some step from `B` on. -/
theorem runs_to {c₀ : Cfg Q} {B : Nat} (h : Halts δ c₀ → ∃ m c, B ≤ m ∧ steps δ m c₀ = some c) :
    ∀ s, s ≤ B → ∃ c, steps δ s c₀ = some c := by
  have hl : ∀ s, steps δ s c₀ = none → Halts δ c₀ := by
    intro s
    induction s with
    | zero => intro h; cases h
    | succ s ih =>
      intro h
      cases e : steps δ s c₀ with
      | none => exact ih e
      | some c =>
        refine ⟨s, c, e, ?_⟩
        cases e₁ : step δ c with
        | none => rfl
        | some c' =>
          rw [steps_seq δ e (show steps δ 1 c = some c' by rw [steps_succ_of_step δ 0 e₁]; rfl)] at h
          cases h
  intro s hs
  cases e : steps δ s c₀ with
  | some c => exact ⟨c, rfl⟩
  | none =>
    obtain ⟨m, c, hm, hc⟩ := h (hl s e)
    obtain ⟨b, rfl⟩ : ∃ b, m = s + b := ⟨m - s, by omega⟩
    obtain ⟨c', hc'⟩ := steps_le δ hc
    rw [e] at hc'; cases hc'

theorem Hit.big {t y : Nat} (h : Hit t y) (ht : 10 ≤ t) : 4 * 2 ^ t < y := by
  unfold Hit at h
  have := pow_gap (show t - 1 + 1 ≤ t by omega)
  have := pow_gap (show t - 1 - 2 + 2 ≤ t - 1 by omega)
  have := pow_lt (t - 1 - 2)
  omega

/-! ## The map is injective -/

theorem pow_mod3 : ∀ k : Nat, 2 ^ k % 3 ≠ 0
  | 0 => by decide
  | k + 1 => by have := pow_mod3 k; rw [Nat.pow_succ]; omega

/-- **No two numbers have the same next number.**  The numbers reached from level `k` lie between `5·2^k - 1` and `20·2^k - 7`, so only
two neighbouring levels can reach the same number, and these two give different remainders by 3. -/
theorem Stp.inj {k k' x y z : Nat} (s : Stp k x z) (s' : Stp k' y z) : x = y := by
  have key : ∀ {k k' x y : Nat}, k < k' → Stp k x z → Stp k' y z → False := by
    intro k k' x y h ⟨a, b, c⟩ ⟨a', b', c'⟩
    rcases Nat.lt_or_ge (k + 1) k' with h₁ | h₁
    · have h₂ := pow_gap (show k + 2 ≤ k' by omega)
      omega
    · obtain rfl : k' = k + 1 := by omega
      have := pow_mod3 k
      rw [Nat.pow_succ] at c'
      omega
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact (key h s s').elim
  · subst h; obtain ⟨-, -, c⟩ := s; obtain ⟨-, -, c'⟩ := s'; omega
  · exact (key h s' s).elim

theorem Stp.lt {k x y : Nat} (s : Stp k x y) : x < y := by obtain ⟨a, b, c⟩ := s; omega

/-- `Run a i x`: the map leads from `a` to `x` in `i` steps. -/
inductive Run (a : Nat) : Nat → Nat → Prop
  | zero : Run a 0 a
  | succ {i x y k : Nat} : Run a i x → Stp k x y → Run a (i + 1) y

theorem Run.le {a i x : Nat} (r : Run a i x) : a + i ≤ x := by
  induction r with
  | zero => omega
  | succ _ s ih => have := s.lt; omega

/-- If runs from `a` and `b` meet, one of the two numbers is on the run of the other. -/
theorem Run.meet {a b i j x : Nat} (r : Run a i x) (r' : Run b j x) : (∃ m, Run a m b) ∨ ∃ m, Run b m a := by
  induction r generalizing j with
  | zero => exact .inr ⟨j, r'⟩
  | succ r s ih =>
    cases r' with
    | zero => exact .inl ⟨_, .succ r s⟩
    | succ r' s' => exact ih (by rw [s.inj s']; exact r')

theorem Stp.fun {k k' x y z : Nat} (s : Stp k x y) (s' : Stp k' x z) : y = z := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := s'
  obtain rfl := level_unique a b a' b'
  omega

theorem Run.head {a b i x : Nat} (r : Run a i x) (h : a < x) {k : Nat} (s : Stp k a b) : ∃ j, Run b j x := by
  induction r with
  | zero => omega
  | @succ i x y k' r s' ih =>
    rcases Nat.lt_or_ge a x with h' | h'
    · obtain ⟨j, r'⟩ := ih h'; exact ⟨_, .succ r' s'⟩
    · obtain rfl : a = x := by have := r.le; omega
      exact ⟨0, by rw [s.fun s']; exact .zero⟩

/-- **The runs from 1, 4 and 10 never share a number.** -/
theorem runs_apart {i j x : Nat} : ¬ (Run 1 i x ∧ Run 4 j x) ∧ ¬ (Run 1 i x ∧ Run 10 j x) ∧ ¬ (Run 4 i x ∧ Run 10 j x) := by
  have s1 : Stp 0 1 7 := by unfold Stp; decide
  have s7 : Stp 1 7 18 := by unfold Stp; decide
  have s4 : Stp 1 4 9 := by unfold Stp; decide
  have s9 : Stp 1 9 24 := by unfold Stp; decide
  have a14 : ∀ m, ¬ Run 1 m 4 := fun m r => by
    obtain ⟨_, r⟩ := r.head (by omega) s1; have := r.le; omega
  have a10 : ∀ m, ¬ Run 1 m 10 := fun m r => by
    obtain ⟨_, r⟩ := r.head (by omega) s1
    obtain ⟨_, r⟩ := r.head (by omega) s7; have := r.le; omega
  have a40 : ∀ m, ¬ Run 4 m 10 := fun m r => by
    obtain ⟨_, r⟩ := r.head (by omega) s4
    obtain ⟨_, r⟩ := r.head (by omega) s9; have := r.le; omega
  refine ⟨fun ⟨r, r'⟩ => ?_, fun ⟨r, r'⟩ => ?_, fun ⟨r, r'⟩ => ?_⟩ <;> rcases r.meet r' with ⟨m, h⟩ | ⟨m, h⟩
  · exact a14 m h
  · have := h.le; omega
  · exact a10 m h
  · have := h.le; omega
  · exact a40 m h
  · have := h.le; omega

/-! ## Few starts halt -/

/-- `x` lies between two thresholds, at level `k`. -/
def At (k x : Nat) : Prop := 5 * 2 ^ k < x + k + 6 ∧ x + k + 7 < 10 * 2 ^ k

/-- The level goes up by at most 2 a step, so there are `2d` thresholds that can be met after `d` steps. -/
theorem Run.hit_level {k a d x t : Nat} (ha : At k a) (r : Run a d x) (h : Hit t x) : d ≠ 0 ∧ k + 1 ≤ t ∧ t ≤ k + 2 * d := by
  have key : ∀ {d x}, Run a d x → ∀ k', At k' x → k ≤ k' ∧ k' ≤ k + 2 * d := by
    intro d x r
    induction r with
    | zero => intro k' h; have := level_unique ha.1 ha.2 h.1 h.2; omega
    | succ r s ih =>
      intro k' h
      have := s.level_le h.1 h.2
      have := ih _ ⟨s.1, s.2.1⟩
      omega
  cases r with
  | zero =>
    exfalso
    unfold Hit At at *
    rcases Nat.lt_trichotomy t k with h' | h' | h'
    · have := pow_mono h'; omega
    · subst h'; omega
    · have := pow_mono h'; omega
  | succ r s =>
    have := s.hit_level h
    have := key r _ ⟨s.1, s.2.1⟩
    omega

theorem Run.inj {a b i x : Nat} (r : Run a i x) (r' : Run b i x) : a = b := by
  induction r with
  | zero => cases r'; rfl
  | succ r s ih => cases r' with
    | succ r' s' => exact ih (by rw [s.inj s']; exact r')

theorem Hit.inj {t x y : Nat} (h : Hit t x) (h' : Hit t y) : x = y := by unfold Hit at *; omega

/-- The start that lands on `h t` after `d` steps, or 0. -/
noncomputable def source (d t : Nat) : Nat := open Classical in if h : ∃ a x, Run a d x ∧ Hit t x then h.choose else 0

theorem source_eq {a d t x : Nat} (r : Run a d x) (h : Hit t x) : source d t = a := by
  have e : ∃ a x, Run a d x ∧ Hit t x := ⟨a, x, r, h⟩
  obtain ⟨y, r', h'⟩ := e.choose_spec
  unfold source; rw [dite_eq_left e]
  rw [h'.inj h] at r'
  exact r'.inj r

/-- **Few starts halt.**  Level `k` has `5·2^k - 2` numbers.  At most `D (D + 1)` of them land on a threshold within `D` steps. -/
theorem few (k : Nat) : ∀ D, ∃ L : List Nat, L.length = D * (D + 1) ∧
    ∀ a d x t, At k a → d ≤ D → Run a d x → Hit t x → a ∈ L
  | 0 => ⟨[], rfl, fun a d x t ha hd r h => by
      have := r.hit_level ha h; omega⟩
  | D + 1 => by
    obtain ⟨L, hl, hL⟩ := few k D
    refine ⟨L ++ (List.range (2 * (D + 1))).map fun i => source (D + 1) (k + 1 + i), ?_, fun a d x t ha hd r h => ?_⟩
    · simp [hl, Nat.mul_add, Nat.add_mul]; omega
    · rcases Nat.lt_or_ge D d with h' | h'
      · obtain rfl : d = D + 1 := by omega
        have l := r.hit_level ha h
        refine List.mem_append_right _ (List.mem_map.2 ⟨t - (k + 1), List.mem_range.2 (by omega), ?_⟩)
        rw [show k + 1 + (t - (k + 1)) = t by omega]
        exact source_eq r h
      · exact List.mem_append_left _ (hL a d x t ha h' r h)

/-- A number on a run from level `k` is a threshold or lies at a level. -/
theorem Run.at {k a i x : Nat} (ha : At k a) (r : Run a i x) (h : ∀ t, ¬ Hit t x) : ∃ k', At k' x := by
  have := r.le
  obtain ⟨k', h' | h'⟩ := level_or_hit (y := x) (x + 1) k (by omega) (by have := ha.1; omega)
  · exact (h _ h').elim
  · exact ⟨k', h'⟩

/-- An orbit that follows the map and stops at the thresholds is a `Run`. -/
theorem run_of_orb {orb : Nat → Option Nat} {a k : Nat} (h₀ : orb 0 = some a) (ha₀ : 0 < a) (ha : At k a)
    (hs : ∀ i n k, orb i = some n → 0 < n → 5 * 2 ^ k < n + k + 6 → n + k + 7 < 10 * 2 ^ k →
      orb (i + 1) = some (3 * n + 3 * k + 14 - 10 * 2 ^ k))
    (hn : ∀ i, orb i = none → orb (i + 1) = none) (hh : ∀ i x t, orb i = some x → 1 ≤ t → Hit t x → orb (i + 1) = none) :
    ∀ i x, orb i = some x → Run a i x
  | 0, x, h => by rw [h₀] at h; cases h; exact .zero
  | i + 1, y, h => by
    cases e : orb i with
    | none => rw [hn i e] at h; cases h
    | some x =>
      have r := run_of_orb h₀ ha₀ ha hs hn hh i x e
      have hx := r.le
      obtain ⟨k', h'⟩ := r.at ha fun t ht => by
        have : 1 ≤ t := by
          apply Classical.byContradiction; intro h0
          obtain rfl : t = 0 := by omega
          unfold Hit at ht; omega
        rw [hh i x t e this ht] at h; cases h
      rw [hs i x k' e (by omega) h'.1 h'.2] at h
      cases h
      exact r.succ ⟨h'.1, h'.2, by have := h'.1; omega⟩

end TM.PowSieve
