import DMMap

/-!
# The levels of the map

DeepMind's map on `A(a, b)` and `B(a, b, c)` (`DMMap.lean`), over long stretches.

* **Leaps** (`leapA`, `leapB`): `n` doublings of the first counter at once.
* **Levels.**  Every state that starts a round is `A(2, b)`.  Write `b = 2^(i+2) - 4 - i + v` with `v` smaller than `2^(i+2)` (`Lev i v`):
  the level `i` is about the binary logarithm of the tape.
* **Even levels** (`even_level`): in terms of `x = 2^(i+2) - 4 - i - v` a round takes the largest power of two out of `x` and doubles the rest.
  So once `x` is divisible by a power of two above `2i + 8`, it ends in 0, and the next level starts with a number that depends on `i` alone
  (`even_exit`).
* **Odd levels**: from a start `v` with `3v ≤ i` one round leads to the next level (`odd_short`), which then ends as above.  So a whole pair of
  levels is one step on small numbers (`two_levels`).  From other starts `v` goes to `4v + 8 + i` as long as there is room (`odd_run`).
-/

set_option autoImplicit false

namespace H113170

open DM

/-- The map leads from one state to another. -/
inductive To : State → State → Prop
  | refl (s : State) : To s s
  | step {s t u : State} : next s = some t → To t u → To s u

theorem To.trans {s t u : State} (h : To s t) (k : To t u) : To s u := by
  induction h with
  | refl => exact k
  | step e _ ih => exact .step e (ih k)

theorem To.one {s t : State} (h : next s = some t) : To s t := .step h (.refl t)

theorem To.eq {s t u : State} (h : To s t) (e : t = u) : To s u := e ▸ h

theorem lt_pow (n : Nat) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem pow_step (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Leaps -/

theorem room (n a b r : Nat) (h : r + 2 ^ (n + 1) * (a + 2) = b + (n + 1) + (a + 2)) : a < b := by
  have h₁ := Nat.mul_le_mul_right (a + 2) (lt_pow n)
  have h₂ := Nat.le_mul_of_pos_right n (show 0 < a + 2 by omega)
  rw [pow_step, Nat.mul_assoc] at h
  rw [Nat.add_mul, Nat.one_mul] at h₁
  omega

theorem leap_next (n a b r : Nat) (h : r + 2 ^ (n + 1) * (a + 2) = b + (n + 1) + (a + 2)) (hab : a < b) :
    r + 2 ^ n * (2 * a + 2 + 2) = (b - a - 1) + n + (2 * a + 2 + 2) := by
  have e : 2 ^ (n + 1) * (a + 2) = 2 ^ n * (2 * a + 2 + 2) := by
    rw [Nat.pow_succ, Nat.mul_assoc]; congr 1
  omega

theorem leapA (n : Nat) : ∀ (a b r : Nat), r + 2 ^ n * (a + 2) = b + n + (a + 2) → To (.A a b) (.A (2 ^ n * (a + 2) - 2) r) := by
  induction n with
  | zero =>
    intro a b r h
    rw [Nat.pow_zero, Nat.one_mul] at h ⊢
    exact (To.refl _).eq (by congr 1 <;> omega)
  | succ n ih =>
    intro a b r h
    have hab := room n a b r h
    refine .step (t := .A (2 * a + 2) (b - a - 1)) (by simp [next, hab]) ?_
    refine (ih _ _ r (leap_next n a b r h hab)).eq ?_
    congr 2
    rw [Nat.pow_succ, Nat.mul_assoc]; congr 1

theorem leapB (n : Nat) : ∀ (a b c r : Nat), r + 2 ^ n * (a + 2) = b + n + (a + 2) →
    To (.B a b c) (.B (2 ^ n * (a + 2) - 2) r c) := by
  induction n with
  | zero =>
    intro a b c r h
    rw [Nat.pow_zero, Nat.one_mul] at h ⊢
    exact (To.refl _).eq (by congr 1 <;> omega)
  | succ n ih =>
    intro a b c r h
    have hab := room n a b r h
    refine .step (t := .B (2 * a + 2) (b - a - 1) c) (by simp [next, hab]) ?_
    refine (ih _ _ c r (leap_next n a b r h hab)).eq ?_
    congr 2
    rw [Nat.pow_succ, Nat.mul_assoc]; congr 1

/-- From `A(2, b)`: `P = 2^(n+2)` is the first counter plus 2 after `n` doublings. -/
theorem leapA2 (n b r P : Nat) (hP : P = 2 ^ (n + 2)) (h : r + P = b + n + 4) : To (.A 2 b) (.A (P - 2) r) := by
  have e : 2 ^ n * (2 + 2) = P := by rw [hP, Nat.pow_add]
  exact (leapA n 2 b r (by omega)).eq (by rw [e])

theorem leapB2 (n b c r P : Nat) (hP : P = 2 ^ (n + 2)) (h : r + P = b + n + 4) : To (.B 2 b c) (.B (P - 2) r c) := by
  have e : 2 ^ n * (2 + 2) = P := by rw [hP, Nat.pow_add]
  exact (leapB n 2 b c r (by omega)).eq (by rw [e])

theorem next_even {a b : Nat} (h : b < a) (e : (a - b - 1) % 2 = 0) : next (.A a b) = some (.A (a - b + 1) (2 * b + 2)) := by
  simp only [next]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
  congr 2; omega

theorem next_odd {a b : Nat} (h : b < a) (e : (a - b - 1) % 2 = 1) : next (.A a b) = some (.B 2 (a - b - 1) (b + 1)) := by
  simp only [next]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2; omega

theorem next_back {a b c : Nat} (h : b < a) : next (.B a b c) = some (.A 2 (2 * a + 2 * c + 2)) := by
  simp only [next]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem next_meet (a c : Nat) : next (.B a a c) = some (.A 2 (4 * a + 2 * c + 6)) := by
  simp only [next]
  rw [ite_eq_right (by omega), ite_eq_left trivial]

/-- A round from `A(2, b)` with an odd rest: `n` and then `m` doublings. -/
theorem round_odd (n m b v r P Q : Nat) (hP : P = 2 ^ (n + 2)) (hQ : Q = 2 ^ (m + 2)) (h₁ : v + P = b + n + 4) (h₂ : v + 3 ≤ P)
    (ho : (P - 3 - v) % 2 = 1) (h₃ : r + Q = P - 3 - v + m + 4) (h₄ : r + 2 < Q) : To (.A 2 b) (.A 2 (2 * Q + 2 * v)) := by
  refine (leapA2 n b v P hP h₁).trans ?_
  refine .step (next_odd (by omega) (by omega)) ?_
  refine (leapB2 m _ (v + 1) r Q hQ (by omega)).trans ?_
  exact (To.one (next_back (by omega))).eq (by congr 1; omega)

/-! ## Even levels -/

/-- The start of a round at level `i`, in terms of `x`. -/
def Top (i x : Nat) : State := .A 2 (2 * 2 ^ (i + 2) - 8 - 2 * i - x)

/-- The start of a round at level `i`, in terms of `v`. -/
def Lev (i v : Nat) : State := .A 2 (2 ^ (i + 2) + v - 4 - i)

/-- One round takes the power `2^p` out of `x` and doubles the rest. -/
theorem even_round (i x p : Nat) (hp : 2 ≤ p) (he : (i + x) % 2 = 0) (hx : 2 ^ p ≤ x) (hr : x + i + p + 6 ≤ 2 ^ (p + 1))
    (hD : x + 4 + i ≤ 2 ^ (i + 2)) : To (Top i x) (Top i (2 * (x - 2 ^ p))) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have e2 := pow_step (m + 2)
  have e4 : 2 ^ (i + 2) % 2 = 0 := by rw [pow_step (i + 1)]; omega
  generalize hP : 2 ^ (i + 2) = P at *
  generalize hQ : 2 ^ (m + 2) = Q at *
  unfold Top
  rw [hP]
  refine (round_odd i m _ (P - 4 - i - x) (x + i + m + 5 - Q) P Q hP.symm hQ.symm ?_ ?_ ?_ ?_ ?_).eq ?_
  all_goals first | omega | (congr 1; omega)

/-- **An even level ends in `x = 0`**, from every `x` that is divisible by a power of two of size `2i + 8` or more. -/
theorem even_level (i : Nat) (hi : i % 2 = 0) (k : Nat) : ∀ (T x : Nat), T + k = i + 2 → 2 * i + 8 ≤ 2 ^ T → 2 ^ T ∣ x →
    x + 2 ^ T ≤ 2 ^ (i + 2) → To (Top i x) (Top i 0) := by
  induction k with
  | zero =>
    intro T x hT _ _ hx
    obtain rfl : T = i + 2 := by omega
    obtain rfl : x = 0 := by omega
    exact .refl _
  | succ k ih =>
    intro T x hT h8 hd hx
    by_cases h0 : x = 0
    · subst h0; exact .refl _
    · have hT2 : 2 ≤ T := by
        rcases T with _ | _ | T
        · omega
        · omega
        · omega
      have hp₁ := Nat.log2_self_le h0
      have hp₂ : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
      generalize x.log2 = p at hp₁ hp₂
      have hTx := Nat.le_of_dvd (by omega) hd
      have hTp : T ≤ p := by
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (Nat.lt_of_le_of_lt hTx hp₂)
        omega
      have hpi : p ≤ i + 1 := by
        have h : 2 ^ p < 2 ^ (i + 2) := by omega
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 h
        omega
      have hup : x + 2 ^ T ≤ 2 ^ (p + 1) := by
        have hd' : 2 ^ T ∣ 2 ^ (p + 1) := Nat.pow_dvd_pow 2 (by omega)
        have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd' hd)
        omega
      have h2x : x % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ T by omega)) hd)
      have hle : 2 ^ (p + 1) ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have ep := pow_step p
      have eT := pow_step T
      refine (even_round i x p (by omega) (by omega) hp₁ (by omega) (by omega)).trans (ih (T + 1) _ (by omega) (by omega) ?_ (by omega))
      rw [eT]
      exact Nat.mul_dvd_mul_left 2 (Nat.dvd_sub hd (Nat.pow_dvd_pow 2 hTp))

/-- **The start of the level after an even one** depends on `i` alone. -/
theorem even_exit (i q : Nat) (hi : i % 2 = 0) (h₁ : 2 ^ (q + 2) ≤ i + q + 6) (h₂ : i + q + 8 ≤ 2 ^ (q + 3)) :
    To (Top i 0) (Lev (i + 1) (2 ^ (q + 3) - i - 3)) := by
  have e2 := pow_step (q + 2)
  have e4 : 2 ^ (i + 2) % 2 = 0 := by rw [pow_step (i + 1)]; omega
  have hP4 := lt_pow (i + 2)
  have e3 := pow_step (i + 2)
  have hi4 : i + 4 ≤ 2 ^ (i + 2) := by
    have := lt_pow (i + 1); have := pow_step (i + 1); omega
  unfold Top Lev
  rw [show i + 1 + 2 = i + 2 + 1 by omega, e3]
  rw [show q + 3 = q + 2 + 1 by omega] at *
  generalize hP : 2 ^ (i + 2) = P at *
  generalize hQ : 2 ^ (q + 2) = Q at *
  rcases Nat.lt_or_eq_of_le h₁ with h₁ | h₁
  case inr =>
    -- the two counters meet, in a state `B`
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := by
      rcases q with _ | m
      · have : 2 ^ (0 + 2) = 4 := rfl
        omega
      · exact ⟨m, rfl⟩
    have e5 := pow_step (m + 2)
    have e6 := lt_pow (m + 2)
    rw [show m + 1 + 2 = m + 2 + 1 by omega, e5] at hQ
    generalize hR : 2 ^ (m + 2) = R at *
    refine (leapA2 i _ (P - 4 - i) P hP.symm (by omega)).trans (.step (next_odd (by omega) (by omega)) ?_)
    refine (leapB2 m _ (P - 4 - i + 1) (R - 2) R hR.symm (by omega)).trans (.step (next_meet _ _) ?_)
    exact (To.refl _).eq (by congr 1; omega)
  refine (round_odd i q _ (P - 4 - i) (i + q + 5 - Q) P Q hP.symm hQ.symm ?_ ?_ ?_ ?_ ?_).eq ?_
  all_goals first | omega | (congr 1; omega)

/-- At an even level, a start that is `w` below the top: `w` doubles. -/
theorem even_start (i w : Nat) (hi : i % 2 = 0) (hw : w % 2 = 0) (h7 : 2 * i + 7 ≤ w) (T : Nat) (hT : w * 2 ^ T ≤ 2 ^ (i + 2)) :
    To (Top i (2 ^ (i + 2) - w)) (Top i (2 ^ (i + 2) - w * 2 ^ T)) := by
  induction T with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; exact .refl _
  | succ T ih =>
    have e : w * 2 ^ (T + 1) = 2 * (w * 2 ^ T) := by rw [pow_step, Nat.mul_left_comm]
    have hge : w ≤ w * 2 ^ T := Nat.le_mul_of_pos_right w (Nat.two_pow_pos T)
    have hm : (w * 2 ^ T) % 2 = 0 := by rw [Nat.mul_mod, hw]; simp
    rw [e] at hT ⊢
    refine (ih (by omega)).trans ?_
    generalize w * 2 ^ T = z at *
    have e1 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := pow_step (i + 1)
    have hi1 : 1 ≤ i := by
      rcases i with _ | i
      · have : 2 ^ (0 + 2) = 4 := rfl
        omega
      · omega
    refine (even_round i (2 ^ (i + 2) - z) (i + 1) (by omega) (by omega) (by omega) ?_ (by omega)).eq (by congr 1; omega)
    show 2 ^ (i + 2) - z + i + (i + 1) + 6 ≤ 2 ^ (i + 2)
    omega

/-! ## Odd levels -/

/-- A round at an odd level: `n` doublings, one even rest, one odd rest, `m` doublings. -/
theorem round_two (n m b v r P Q : Nat) (hP : P = 2 ^ (n + 2)) (hQ : Q = 2 ^ (m + 2)) (h₁ : v + P = b + n + 4) (h₂ : 3 * v + 5 ≤ P)
    (hv : v % 2 = 1) (h₃ : r + Q = P - 4 - 3 * v + m + 4) (h₄ : r + 2 < Q) : To (.A 2 b) (.A 2 (2 * Q + 4 * v + 4)) := by
  have hp : P % 2 = 0 := by rw [hP, pow_step (n + 1)]; omega
  refine (leapA2 n b v P hP h₁).trans ?_
  refine .step (next_even (by omega) (by omega)) ?_
  refine .step (next_odd (by omega) (by omega)) ?_
  refine (leapB2 m _ (2 * v + 2 + 1) r Q hQ (by omega)).trans ?_
  exact (To.one (next_back (by omega))).eq (by congr 1; omega)

/-- **A small start of an odd level** leads to the next level in one round. -/
theorem odd_short (i v : Nat) (hv : v % 2 = 1) (hi : 3 * v ≤ i) :
    To (Lev i v) (Top (i + 1) (2 ^ (i + 3) - (4 * v + 2 * i + 14))) := by
  have e := pow_step (i + 2)
  have h1 := lt_pow i
  have h2 := pow_step (i + 1)
  have h3 := pow_step i
  unfold Lev Top
  rw [show i + 1 + 2 = i + 2 + 1 by omega, show i + 3 = i + 2 + 1 by omega, e]
  generalize hP : 2 ^ (i + 2) = P at *
  refine (round_two i i _ v (i - 3 * v) P P hP.symm hP.symm ?_ ?_ hv ?_ ?_).eq ?_
  all_goals first | omega | (congr 1; omega)

/-- Other starts: `v` goes to `4v + 8 + i`. -/
theorem odd_round (i v : Nat) (h1 : 1 ≤ i) (hv : v % 2 = 1) (hi : i + 1 < 3 * v) (hr : 3 * v + 1 ≤ 2 ^ (i + 1) + i) :
    To (Lev i v) (Lev i (4 * v + 8 + i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have e := pow_step (m + 2)
  have h1 := lt_pow m
  have h2 := pow_step (m + 1)
  have h3 := pow_step m
  unfold Lev
  rw [show m + 1 + 2 = m + 2 + 1 by omega, e]
  rw [show m + 1 + 1 = m + 2 by omega] at hr
  generalize hQ : 2 ^ (m + 2) = Q at *
  refine (round_two (m + 1) m _ v (Q + m - 3 * v) (2 * Q) Q (by rw [← e]) hQ.symm ?_ ?_ hv ?_ ?_).eq ?_
  all_goals first | omega | (congr 1; omega)

/-- `t` such rounds: `3v + 8 + i` is multiplied by `4^t`. -/
theorem odd_run (i : Nat) (h1 : i % 2 = 1) (t : Nat) : ∀ (v u : Nat), v % 2 = 1 → i + 1 < 3 * v →
    3 * u + 8 + i = 4 ^ t * (3 * v + 8 + i) → 4 ^ t * (3 * v + 8 + i) ≤ 2 ^ (i + 3) → To (Lev i v) (Lev i u) := by
  induction t with
  | zero => intro v u _ _ e _; rw [Nat.pow_zero, Nat.one_mul] at e; exact (To.refl _).eq (by congr 1; omega)
  | succ t ih =>
    intro v u hv hi e hr
    have e' : 4 ^ (t + 1) * (3 * v + 8 + i) = 4 ^ t * (3 * (4 * v + 8 + i) + 8 + i) := by
      rw [Nat.pow_succ, Nat.mul_assoc]; congr 1; omega
    have h4 : 4 * (3 * v + 8 + i) ≤ 4 ^ (t + 1) * (3 * v + 8 + i) :=
      Nat.mul_le_mul_right _ (by rw [Nat.pow_succ]; have : 0 < 4 ^ t := Nat.pow_pos (by omega); omega)
    have p1 : 2 ^ (i + 3) = 2 * 2 ^ (i + 2) := pow_step (i + 2)
    have p2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := pow_step (i + 1)
    refine (odd_round i v (by omega) hv hi (by omega)).trans (ih _ u (by omega) (by omega) (by rw [← e']; exact e) (by rw [← e']; exact hr))

/-- **Two levels at once, on small numbers.**  From an odd level `i` with a start `3v ≤ i` the map comes to level `i + 2`, with a start that
depends on `i` alone. -/
theorem two_levels (i v q T : Nat) (hi : i % 2 = 1) (hv : v % 2 = 1) (h : 3 * v ≤ i) (hT : 2 * i + 10 ≤ 2 ^ T)
    (hr : (4 * v + 2 * i + 14) * 2 ^ T ≤ 2 ^ (i + 3)) (h₁ : 2 ^ (q + 2) ≤ i + q + 7) (h₂ : i + q + 9 ≤ 2 ^ (q + 3)) :
    To (Lev i v) (Lev (i + 2) (2 ^ (q + 3) - i - 4)) := by
  refine (odd_short i v hv h).trans ?_
  refine (even_start (i + 1) (4 * v + 2 * i + 14) (by omega) (by omega) (by omega) T hr).trans ?_
  have hTi : T ≤ i + 3 := by
    have h1 : 2 ^ T ≤ (4 * v + 2 * i + 14) * 2 ^ T := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 (Nat.le_trans h1 hr)
  have h1 : 2 ^ T ≤ (4 * v + 2 * i + 14) * 2 ^ T := Nat.le_mul_of_pos_left _ (by omega)
  refine (even_level (i + 1) (by omega) (i + 3 - T) T _ (by omega) (by omega) ?_ ?_).trans ?_
  · exact Nat.dvd_sub (Nat.pow_dvd_pow 2 hTi) (Nat.dvd_mul_left _ _)
  · show 2 ^ (i + 3) - _ + _ ≤ 2 ^ (i + 3)
    omega
  · exact (even_exit (i + 1) q (by omega) (by omega) (by omega)).eq (by congr 1)

end H113170

#print axioms H113170.two_levels
#print axioms H113170.odd_run
