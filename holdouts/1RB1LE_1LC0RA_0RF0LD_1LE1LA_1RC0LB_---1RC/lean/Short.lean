import ShortDef

/-!
# A level on short numbers: proofs

`level_to`: what `level` answers is right.
-/

set_option autoImplicit false

namespace H113170.Short

open DM

/-! ## Comparison and doubling -/

theorem le_sound {U y r y' r' : Int} (hU : (big : Int) ≤ U) (h : le y r y' r' = true) : y * U + r ≤ y' * U + r' := by
  simp only [le, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨rfl, h2⟩
  · have hb : (0 : Int) ≤ big := Int.natCast_nonneg _
    have := Int.mul_le_mul_of_nonneg_right (show y + 1 ≤ y' by omega) (show 0 ≤ U by omega)
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · omega

theorem lt_sound {U y r y' r' : Int} (hU : (big : Int) ≤ U) (h : lt y r y' r' = true) : y * U + r < y' * U + r' := by
  have := le_sound hU h
  omega

theorem twice_sound {E n : Nat} {y r y' r' : Int} (h : twice E n y r = some (y', r')) :
    y' * 2 ^ E + r' = 2 ^ n * (y * 2 ^ E + r) := by
  unfold twice at h
  split at h
  · cases h; grind
  · split at h
    · next c =>
      obtain ⟨rfl, hn, _⟩ := c
      cases h
      rw [show (2 : Int) ^ n = 2 ^ (n - E) * 2 ^ E by rw [← Int.pow_add]; congr 1; omega]
      grind
    · cases h

/-! ## States -/

/-- `s` stands for `A(a, b)`, or the first two counters of `B(a, b, c)`. -/
structure Rep (E : Nat) (s : Sy) (a b : Nat) : Prop where
  pos : 0 < s.K
  odd : s.K % 2 = 1
  ha : s.K * a = s.ya * 2 ^ E + s.ra
  hT : s.K * (a + b) = s.yt * 2 ^ E + s.rt

/-- `2^E` is large and even. -/
def Large (E : Nat) : Prop := (big : Int) ≤ 2 ^ E ∧ 1 ≤ E

theorem two_E {E : Nat} (h : Large E) : ∃ u : Int, (2 : Int) ^ E = 2 * u := by
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by have := h.2; omega⟩
  exact ⟨2 ^ e, by rw [Int.pow_succ, Int.mul_comm]⟩

theorem parity {E : Nat} (hE : Large E) {K N y r : Int} (hK : K % 2 = 1) (h : K * N = y * 2 ^ E + r) : N % 2 = r % 2 := by
  obtain ⟨u, hu⟩ := two_E hE
  have e1 : K * N = 2 * (K / 2 * N) + N := by
    have : K = 2 * (K / 2) + 1 := by omega
    grind
  have e2 : y * 2 ^ E = 2 * (y * u) := by rw [hu]; grind
  omega

theorem leapBy_sound {E n : Nat} (hE : Large E) {s s' : Sy} {a b : Nat} (h : Rep E s a b) (hs : leapBy E n s = some s') :
    ∃ r : Nat, r + 2 ^ n * (a + 2) = b + n + (a + 2) ∧ Rep E s' (2 ^ n * (a + 2) - 2) r := by
  unfold leapBy at hs
  split at hs
  · cases hs
  · next y r ht =>
    split at hs
    · next c =>
      cases hs
      obtain ⟨h1, h2, h3, h4⟩ := h
      have h5 := le_sound hE.1 c
      have h6 := twice_sound ht
      have hP := Nat.two_pow_pos n
      have h7 : s.K * ((2 : Int) ^ n * (a + 2)) = y * 2 ^ E + r := by rw [h6]; grind
      have h8 : s.K * ((2 : Int) ^ n * (a + 2)) ≤ s.K * (a + b + n + 2) := by
        rw [h7, show s.K * ((a : Int) + b + n + 2) = s.K * (a + b) + (n + 2) * s.K by grind, h4]; omega
      have h9 := Int.le_of_mul_le_mul_left h8 h1
      have h10 : 2 ^ n * (a + 2) ≤ b + n + (a + 2) := by
        have : ((2 ^ n * (a + 2) : Nat) : Int) ≤ ((b + n + (a + 2) : Nat) : Int) := by
          push_cast; rw [show (a : Int) + 1 + 1 = a + 2 by omega]; omega
        exact Int.ofNat_le.mp this
      have h11 : 2 ≤ 2 ^ n * (a + 2) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (a + 2) hP)
      have e1 : ((2 ^ n * (a + 2) - 2 : Nat) : Int) = 2 ^ n * ((a : Int) + 2) - 2 := by
        rw [Int.ofNat_sub h11]; push_cast; rfl
      have e2 : ((b + n + (a + 2) - 2 ^ n * (a + 2) : Nat) : Int) = b + n + (a + 2) - 2 ^ n * ((a : Int) + 2) := by
        rw [Int.ofNat_sub h10]; push_cast; rfl
      refine ⟨b + n + (a + 2) - 2 ^ n * (a + 2), by omega, h1, h2, ?_, ?_⟩
      · rw [e1]; simp only; grind
      · rw [e1, e2]; simp only; grind
    · cases hs

theorem leap_sound {E : Nat} (hE : Large E) : ∀ (f m m' : Nat) (s s' : Sy) (a b : Nat), Rep E s a b → leap E f m s = some (m', s') →
    ∃ a' b', Rep E s' a' b' ∧ To (.A a b) (.A a' b') ∧ (∀ c, To (.B a b c) (.B a' b' c)) := by
  intro f
  induction f with
  | zero => intro m m' s s' a b _ h; cases h
  | succ f ih =>
    intro m m' s s' a b hr h
    unfold leap at h
    split at h
    · cases h; exact ⟨a, b, hr, .refl _, fun c => .refl _⟩
    · simp only at h
      have key : ∀ (n k : Nat) (t : Sy), leapBy E n s = some t → leap E f k t = some (m', s') →
          ∃ a' b', Rep E s' a' b' ∧ To (.A a b) (.A a' b') ∧ (∀ c, To (.B a b c) (.B a' b' c)) := by
        intro n k t ht hk
        obtain ⟨r, e, hr'⟩ := leapBy_sound hE hr ht
        obtain ⟨a', b', h1, h2, h3⟩ := ih _ _ _ _ _ _ hr' hk
        exact ⟨a', b', h1, (leapA n a b r e).trans h2, fun c => (leapB n a b c r e).trans (h3 c)⟩
      split at h
      · next ht => exact key _ _ _ ht h
      · split at h
        · next ht => exact key _ _ _ ht h
        · cases h

theorem leapBy_K {E n : Nat} {s s' : Sy} (h : leapBy E n s = some s') : s'.K = s.K := by
  unfold leapBy at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem leap_K (E : Nat) : ∀ (f m m' : Nat) (s s' : Sy), leap E f m s = some (m', s') → s'.K = s.K := by
  intro f
  induction f with
  | zero => intro m m' s s' h; cases h
  | succ f ih =>
    intro m m' s s' h
    unfold leap at h
    split at h
    · cases h; rfl
    · simp only at h
      split at h
      · next ht => rw [ih _ _ _ _ h, leapBy_K ht]
      · split at h
        · next ht => rw [ih _ _ _ _ h, leapBy_K ht]
        · cases h

theorem lt_rep {E : Nat} (hE : Large E) {s : Sy} {a b : Nat} (hr : Rep E s a b) (h : lt s.yt s.rt (2 * s.ya) (2 * s.ra) = true) : b < a := by
  have h1 := lt_sound hE.1 h
  have h2 : s.K * ((a : Int) + b) < s.K * (2 * a) := by
    rw [hr.hT, show s.K * (2 * (a : Int)) = 2 * (s.K * a) by grind, hr.ha]; grind
  have := Int.lt_of_mul_lt_mul_left h2 (Int.le_of_lt hr.pos)
  omega

theorem odd_total {E : Nat} (hE : Large E) {s : Sy} {a b : Nat} (hr : Rep E s a b) : ((a : Int) + b) % 2 = s.rt % 2 :=
  parity hE hr.odd hr.hT

theorem step_sound {E : Nat} (hE : Large E) {s : Sy} {a b : Nat} (hr : Rep E s a b) (h : lt s.yt s.rt (2 * s.ya) (2 * s.ra) = true)
    (ho : ¬ s.rt % 2 = 0) : ∃ a' b', Rep E (step s) a' b' ∧ To (.A a b) (.A a' b') := by
  have hb := lt_rep hE hr h
  have hp := odd_total hE hr
  refine ⟨a - b + 1, 2 * b + 2, ⟨hr.pos, hr.odd, ?_, ?_⟩, .one (next_even hb (by omega))⟩
  · have e : ((a - b + 1 : Nat) : Int) = 2 * a - (a + b) + 1 := by omega
    have := hr.ha; have := hr.hT
    rw [e]; simp only [step]; grind
  · have e : ((a - b + 1 : Nat) : Int) + ((2 * b + 2 : Nat) : Int) = (a + b) + 3 := by omega
    have := hr.hT
    rw [e]; simp only [step]; grind

/-! ## Repeated steps -/

/-- `A(a, T - a)`. -/
def St (a T : Int) : State := .A a.toNat (T - a).toNat

theorem sum_eff (l : List Nat) : ∀ (e : Eff), 0 ≤ e.g → e.g ≤ (l.foldl Eff.next e).g := by
  induction l with
  | nil => intro e _; exact Int.le_refl _
  | cons n l ih =>
    intro e h
    have h1 : 0 ≤ (e.next n).g := by simp only [Eff.next]; omega
    have := ih _ h1
    simp only [Eff.next] at this
    simp only [List.foldl_cons]
    refine Int.le_trans ?_ this
    omega

/-- One step of the plan, on whole numbers. -/
theorem plan_step {U K yt y e a T : Int} {n : Nat} (hU : (big : Int) ≤ U) (hK : 0 < K) (h1 : n % 2 = 1)
    (h2 : K * (2 * 2 ^ (n + 1) + n + 3) ≤ big) (h3 : 2 ^ (n + 1) * (y + e) + 4 ≤ 2 * yt) (h4 : yt + 2 ≤ 2 ^ (n + 1) * (y - e))
    (ea : a % 2 = 0) (eT : T % 2 = 0) (a0 : 0 ≤ a) (aT : a ≤ T) (b1 : (y - e) * U ≤ K * a) (b2 : K * a ≤ (y + e) * U)
    (b3 : (yt - 1) * U ≤ K * T) (b4 : K * (T + n) ≤ (yt + 1) * U) :
    let a' := 2 ^ (n + 1) * a + (2 * 2 ^ (n + 1) - 3 - n) - T
    let T' := T + n + 3
    To (St a T) (St a' T') ∧ a' % 2 = 0 ∧ T' % 2 = 0 ∧ 0 ≤ a' ∧ a' ≤ T' ∧
      (2 ^ (n + 1) * y - yt - (2 ^ (n + 1) * e + 2)) * U ≤ K * a' ∧ K * a' ≤ (2 ^ (n + 1) * y - yt + (2 ^ (n + 1) * e + 2)) * U := by
  have hb : (0 : Int) ≤ big := Int.natCast_nonneg _
  have hP : (2 : Int) ^ (n + 1) = 2 * 2 ^ n := by rw [Int.pow_succ, Int.mul_comm]
  have hp : (1 : Int) ≤ 2 ^ n := by exact_mod_cast Nat.two_pow_pos n
  rw [hP] at h2 h3 h4 ⊢
  generalize hp' : (2 : Int) ^ n = p at *
  have hU0 : 0 ≤ U := by omega
  have hKn : 0 ≤ K * n := Int.mul_nonneg (by omega) (by omega)
  have hKp : K ≤ K * p := by have := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hK); omega
  have h2' : 4 * (K * p) + K * n + 3 * K ≤ U := by
    have : K * (2 * (2 * p) + n + 3) = 4 * (K * p) + K * n + 3 * K := by grind
    omega
  have m1 := Int.mul_le_mul_of_nonneg_left b1 (show 0 ≤ 2 * p by omega)
  have m2 := Int.mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 * p by omega)
  have m3 := Int.mul_le_mul_of_nonneg_right h3 hU0
  have m4 := Int.mul_le_mul_of_nonneg_right h4 hU0
  have e3 : (2 * p * (y + e) + 4) * U = 2 * p * ((y + e) * U) + 4 * U := by grind
  have e4 : 2 * p * (y - e) * U = 2 * p * ((y - e) * U) := by grind
  have e5 : (yt + 2) * U = yt * U + 2 * U := by grind
  have e6 : (yt - 1) * U = yt * U - U := by grind
  have e7 : (yt + 1) * U = yt * U + U := by grind
  have e8 : K * (T + n) = K * T + K * n := by grind
  have e9 : 2 * yt * U = 2 * (yt * U) := by grind
  have e10 : 2 * p * (K * a) = K * (2 * p * a) := by grind
  rw [e3, e9] at m3
  rw [e4, e5] at m4
  rw [e10] at m1 m2
  rw [e6] at b3
  rw [e7, e8] at b4
  -- room for the doublings
  have r1 : p * (a + 2) ≤ T + n + 2 := by
    have : K * (2 * (p * (a + 2))) ≤ K * (2 * (T + n + 2)) := by
      rw [show K * (2 * (p * (a + 2))) = K * (2 * p * a) + 4 * (K * p) by grind,
        show K * (2 * (T + n + 2)) = 2 * (K * T) + 2 * (K * n) + 4 * K by grind]
      omega
    have := Int.le_of_mul_le_mul_left this hK
    omega
  -- and the first counter is then the larger one
  have r2 : T + n < 2 * (p * (a + 2) - 2) := by
    have : K * (T + n) < K * (2 * (p * (a + 2) - 2)) := by
      rw [e8, show K * (2 * (p * (a + 2) - 2)) = K * (2 * p * a) + 4 * (K * p) - 4 * K by grind]
      omega
    exact Int.lt_of_mul_lt_mul_left this (Int.le_of_lt hK)
  have hpa : p * (a + 2) = p * a + 2 * p := by grind
  have hpa' : 2 * p * a = 2 * (p * a) := by grind
  have hpa0 : 0 ≤ p * a := Int.mul_nonneg (by omega) a0
  intro a' T'
  refine ⟨?_, by simp only [a']; omega, by simp only [T']; omega, by simp only [a']; omega, by simp only [a', T']; omega, ?_, ?_⟩
  · -- the run
    have q1 : (2 ^ n * (a.toNat + 2) : Nat) = (p * (a + 2)).toNat := by
      have : ((2 ^ n * (a.toNat + 2) : Nat) : Int) = p * (a + 2) := by
        push_cast; rw [hp', Int.toNat_of_nonneg a0, show a + 1 + 1 = a + 2 by omega]
      omega
    have l1 := leapA n a.toNat (T - a).toNat (T + n - (p * (a + 2) - 2)).toNat (by rw [q1]; omega)
    rw [q1] at l1
    refine l1.trans ?_
    refine (To.one (next_even (by omega) (by omega))).eq ?_
    unfold St
    congr 1 <;> (simp only [a', T']; omega)
  · rw [show K * a' = K * (2 * p * a) + 4 * (K * p) - 3 * K - K * n - K * T by simp only [a']; grind,
      show (2 * p * y - yt - (2 * p * e + 2)) * U = 2 * p * ((y - e) * U) - yt * U - 2 * U by grind]
    omega
  · rw [show K * a' = K * (2 * p * a) + 4 * (K * p) - 3 * K - K * n - K * T by simp only [a']; grind,
      show (2 * p * y - yt + (2 * p * e + 2)) * U = 2 * p * ((y + e) * U) - yt * U + 2 * U by grind]
    omega

/-- The value of an effect at `(a, T)`. -/
def Eff.at (e : Eff) (a T : Int) : Int := e.Q * a + e.u - e.w * T

theorem plan_run {U K yt : Int} (hU : (big : Int) ≤ U) (hK : 0 < K) (a₀ T₀ : Int) : ∀ (l : List Nat) (y e : Int) (f : Eff),
    planOk K yt l y e = true → 0 ≤ f.g →
    f.at a₀ T₀ % 2 = 0 → (T₀ + f.g) % 2 = 0 → 0 ≤ f.at a₀ T₀ → f.at a₀ T₀ ≤ T₀ + f.g → (y - e) * U ≤ K * f.at a₀ T₀ →
    K * f.at a₀ T₀ ≤ (y + e) * U → (yt - 1) * U ≤ K * T₀ → K * (T₀ + (l.foldl Eff.next f).g) ≤ (yt + 1) * U →
    let f' := l.foldl Eff.next f
    To (St (f.at a₀ T₀) (T₀ + f.g)) (St (f'.at a₀ T₀) (T₀ + f'.g)) ∧ f'.at a₀ T₀ % 2 = 0 ∧ (T₀ + f'.g) % 2 = 0 ∧
      0 ≤ f'.at a₀ T₀ ∧ f'.at a₀ T₀ ≤ T₀ + f'.g := by
  intro l
  induction l with
  | nil => intro y e f _ _ h1 h2 h3 h4 _ _ _ _; exact ⟨.refl _, h1, h2, h3, h4⟩
  | cons n l ih =>
    intro y e f hp hg h1 h2 h3 h4 h5 h6 h7 h8
    simp only [planOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hp
    have hg' : 0 ≤ (f.next n).g := by simp only [Eff.next]; omega
    have hs := sum_eff l _ hg'
    simp only [List.foldl_cons] at h8 ⊢
    have m1 := Int.mul_le_mul_of_nonneg_left (show T₀ + f.g + n ≤ T₀ + (l.foldl Eff.next (f.next n)).g by
      simp only [Eff.next] at hs ⊢; omega) (Int.le_of_lt hK)
    have m2 := Int.mul_le_mul_of_nonneg_left (show T₀ ≤ T₀ + f.g by omega) (Int.le_of_lt hK)
    have st := plan_step hU hK p1 p2 p3 p4 h1 h2 h3 h4 h5 h6 (Int.le_trans h7 m2) (Int.le_trans m1 h8)
    have e1 : 2 ^ (n + 1) * f.at a₀ T₀ + (2 * 2 ^ (n + 1) - 3 - n) - (T₀ + f.g) = (f.next n).at a₀ T₀ := by
      simp only [Eff.at, Eff.next]; grind
    have e2 : T₀ + f.g + n + 3 = T₀ + (f.next n).g := by simp only [Eff.next]; omega
    simp only [e1, e2] at st
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := st
    obtain ⟨t1, t2⟩ := ih _ _ (f.next n) p5 hg' s2 s3 s4 s5 s6 s7 h7 h8
    exact ⟨s1.trans t1, t2⟩

/-- `t` times the effect `e`. -/
def many (e : Eff) (a T : Int) : Nat → Int
  | 0 => a
  | t + 1 => e.at (many e a T t) (T + t * e.g)

/-- The closed form of `many`. -/
theorem many_eq {U K q ya ra yt rt a T : Int} (e : Eff) (hq : e.Q = q + 1) (hy : q * ya = e.w * yt) (ha : K * a = ya * U + ra)
    (hT : K * T = yt * U + rt) (t : Nat) :
    K * (q * q) * many e a T t = q * q * ya * U + (q * q * ra + (q * (K * e.u - e.w * rt) - K * e.w * e.g)) * e.Q ^ t + K * q * e.w * e.g * t
      - (q * (K * e.u - e.w * rt) - K * e.w * e.g) := by
  induction t with
  | zero =>
    simp only [many, Int.pow_zero]
    grind
  | succ t ih =>
    simp only [many, Eff.at]
    rw [Int.pow_succ]
    push_cast
    generalize many e a T t = x at *
    generalize e.Q ^ t = z at *
    have h1 : K * (q * q) * (e.Q * x + e.u - e.w * (T + t * e.g)) =
      e.Q * (K * (q * q) * x) + q * q * (K * e.u) - q * q * e.w * (K * T) - K * q * q * e.w * e.g * t := by grind
    rw [h1, ih, hT, hq]
    have h2 : q * q * e.w * (yt * U + rt) = q * q * (q * ya) * U + q * q * e.w * rt := by rw [hy]; grind
    rw [h2]
    grind

theorem shr_bound (A x : Nat) : A < (A >>> x + 1) * 2 ^ x := by
  rw [Nat.shiftRight_eq_div_pow]
  have := Nat.div_add_mod A (2 ^ x)
  have := Nat.mod_lt A (Nat.two_pow_pos x)
  grind

theorem reduce_sound {E : Nat} {s : Sy} {a b : Nat} (h : Rep E s a b) : Rep E (reduce s) a b := by
  unfold reduce
  simp only
  generalize (Nat.gcd s.K.natAbs (Nat.gcd (Nat.gcd s.ya.natAbs s.yt.natAbs) (Nat.gcd s.ra.natAbs s.rt.natAbs)) : Int) = g
  split
  · exact h
  · split
    · next c =>
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := c
      obtain ⟨p, o, ha, hT⟩ := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← h1] at p; rw [Int.mul_comm] at p; exact Int.pos_of_mul_pos_left p h0
      · show s.K / g % 2 = 1
        rw [← h1, Int.mul_emod] at o
        rcases (show s.K / g % 2 = 0 ∨ s.K / g % 2 = 1 by omega) with z | z
        · rw [z] at o; simp at o
        · exact z
      · refine Int.eq_of_mul_eq_mul_left (Int.ne_of_gt h0) ?_
        show g * (s.K / g * _) = g * (_ * _ + _); rw [← h1, ← h2, ← h3] at ha; grind
      · refine Int.eq_of_mul_eq_mul_left (Int.ne_of_gt h0) ?_
        show g * (s.K / g * _) = g * (_ * _ + _); rw [← h1, ← h4, ← h5] at hT; grind
    · exact h

/-- `t` passes through the plan. -/
theorem many_run {U K yt y d : Int} (hU : (big : Int) ≤ U) (hK : 0 < K) (l : List Nat) (hp : planOk K yt l y d = true) (a T : Int)
    (ea : a % 2 = 0) (eT : T % 2 = 0) (a0 : 0 ≤ a) (aT : a ≤ T) (b3 : (yt - 1) * U ≤ K * T) (t : Nat)
    (b4 : K * (T + t * (eff l).g) ≤ (yt + 1) * U)
    (hb : ∀ s, s < t → (y - d) * U ≤ K * many (eff l) a T s ∧ K * many (eff l) a T s ≤ (y + d) * U) :
    ∀ s, s ≤ t → To (St a T) (St (many (eff l) a T s) (T + s * (eff l).g)) ∧ many (eff l) a T s % 2 = 0 ∧ (T + s * (eff l).g) % 2 = 0 ∧
      0 ≤ many (eff l) a T s ∧ many (eff l) a T s ≤ T + s * (eff l).g := by
  have hg : 0 ≤ (eff l).g := sum_eff l ⟨1, 0, 0, 0⟩ (Int.le_refl _)
  intro s
  induction s with
  | zero =>
    intro _
    simp only [many, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    exact ⟨.refl _, ea, eT, a0, aT⟩
  | succ s ih =>
    intro hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    obtain ⟨c1, c2⟩ := hb s (by omega)
    have e0 : ∀ x X : Int, (⟨1, 0, 0, 0⟩ : Eff).at x X = x := by intro x X; simp [Eff.at]
    have n1 : 0 ≤ (s : Int) * (eff l).g := Int.mul_nonneg (by omega) hg
    have n2 : T + s * (eff l).g + (eff l).g = T + ((s + 1 : Nat) : Int) * (eff l).g := by push_cast; grind
    have n3 : ((s + 1 : Nat) : Int) * (eff l).g ≤ t * (eff l).g := Int.mul_le_mul_of_nonneg_right (by omega) hg
    have n4 := Int.mul_le_mul_of_nonneg_left (show T ≤ T + s * (eff l).g by omega) (Int.le_of_lt hK)
    have n5 := Int.mul_le_mul_of_nonneg_left (show T + s * (eff l).g + (eff l).g ≤ T + t * (eff l).g by omega) (Int.le_of_lt hK)
    have r := plan_run hU hK (many (eff l) a T s) (T + s * (eff l).g) l y d ⟨1, 0, 0, 0⟩ hp (Int.le_refl _)
      (by rw [e0]; exact i2) (by simpa using i3) (by rw [e0]; exact i4) (by rw [e0]; simpa using i5) (by rw [e0]; exact c1)
      (by rw [e0]; exact c2) (Int.le_trans b3 n4) (Int.le_trans n5 b4)
    simp only [e0, Int.add_zero] at r
    change To _ (St ((eff l).at _ _) (_ + (eff l).g)) ∧ (eff l).at _ _ % 2 = 0 ∧ (_ + (eff l).g) % 2 = 0 ∧ 0 ≤ (eff l).at _ _ ∧ (eff l).at _ _ ≤ _ + (eff l).g at r
    rw [n2] at r
    exact ⟨i1.trans r.1, r.2⟩

theorem jump_sound {E : Nat} (hE : Large E) {l : List Nat} {s s' : Sy} {a b : Nat} (hr : Rep E s a b) (h : jump E l s = some s') :
    ∃ a' b', Rep E s' a' b' ∧ To (.A a b) (.A a' b') := by
  unfold jump at h
  simp only at h
  generalize l.foldl (fun m n => m + n + 1) 0 = m at h
  split at h
  · cases h
  next hm =>
  generalize (E + m - 1) / m = t at h
  generalize he : eff l = e at h
  generalize hH : (e.Q - 1) * (s.K * e.u - e.w * s.rt) - s.K * e.w * e.g = H at h
  generalize hA : (e.Q - 1) * (e.Q - 1) * s.ra + H = A at h
  generalize hC : s.K * (e.Q - 1) * e.w * e.g = C at h
  generalize hx : E - m * (t - 1) = x at h
  generalize hh : ((A.natAbs >>> x : Nat) : Int) + 1 = hh' at h
  generalize (hh' + 1) / ((e.Q - 1) * (e.Q - 1)) + 1 = d at h
  split at h
  · next c =>
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := c
    cases h
    obtain ⟨hU, hE1⟩ := hE
    have hr' := hr
    obtain ⟨hK, hodd, ha, hT⟩ := hr
    have hb0 : (0 : Int) ≤ big := Int.natCast_nonneg _
    have hg : 0 ≤ e.g := by rw [← he]; exact sum_eff l ⟨1, 0, 0, 0⟩ (Int.le_refl _)
    have hQ2 : (2 : Int) ≤ e.Q := by
      rw [c4]
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ m by omega)
      exact_mod_cast this
    have hQp : e.Q % 2 = 0 := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [c4, Int.pow_succ]; omega
    generalize hq : e.Q - 1 = q at *
    have hq1 : 1 ≤ q := by omega
    have hqq : 0 < q * q := Int.mul_pos (by omega) (by omega)
    have hU0 : (0 : Int) ≤ 2 ^ E := by omega
    have ea : (a : Int) % 2 = 0 := by rw [parity ⟨hU, hE1⟩ hodd ha]; exact c6
    have eT : ((a : Int) + b) % 2 = 0 := by rw [parity ⟨hU, hE1⟩ hodd hT]; exact c7
    have form := many_eq (U := 2 ^ E) e (show e.Q = q + 1 by omega) c5 ha hT
    rw [hH, hA, hC] at form
    have hC0 : (C.natAbs : Int) = C ∨ (C.natAbs : Int) = -C := by omega
    have hKg : 0 ≤ s.K * (t * e.g) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hg)
    -- the first counter stays near its large part
    have near : ∀ j, j < t → (s.ya - d) * 2 ^ E ≤ s.K * many e a (a + b) j ∧ s.K * many e a (a + b) j ≤ (s.ya + d) * 2 ^ E := by
      intro j hj
      have f1 := form j
      have hz : (A * e.Q ^ j).natAbs ≤ hh'.natAbs * 2 ^ E := by
        rw [Int.natAbs_mul, c4, ← Int.pow_mul, Int.natAbs_pow]
        have g1 := shr_bound A.natAbs x
        have g2 : (2 : Nat) ^ (m * j) ≤ 2 ^ (m * (t - 1)) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
        have g3 : 2 ^ E = 2 ^ x * 2 ^ (m * (t - 1)) := by rw [← Nat.pow_add]; congr 1; omega
        have g4 : hh'.natAbs = A.natAbs >>> x + 1 := by
          rw [← hh]; generalize A.natAbs >>> x = z; omega
        rw [g4, g3, ← Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.le_of_lt g1) g2
      have hh0 : 0 ≤ hh' := by rw [← hh]; generalize A.natAbs >>> x = z; omega
      have hz' : ((A * e.Q ^ j).natAbs : Int) ≤ hh' * 2 ^ E := by
        have : ((A * e.Q ^ j).natAbs : Int) ≤ ((hh'.natAbs * 2 ^ E : Nat) : Int) := Int.ofNat_le.mpr hz
        push_cast at this
        rwa [Int.natAbs_of_nonneg hh0] at this
      have hc : (C * j).natAbs ≤ C.natAbs * t := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (by omega)
      have hc' : ((C * j).natAbs : Int) ≤ C.natAbs * t := by exact_mod_cast hc
      have z1 : -(hh' * 2 ^ E) ≤ A * e.Q ^ j ∧ A * e.Q ^ j ≤ hh' * 2 ^ E := by
        generalize A * e.Q ^ j = z at hz' ⊢
        generalize hh' * 2 ^ E = w at hz' ⊢
        omega
      have z2 : -((C.natAbs : Int) * t) ≤ C * j ∧ C * j ≤ (C.natAbs : Int) * t := by
        generalize C * (j : Int) = z at hc' ⊢
        generalize (C.natAbs : Int) * t = w at hc' ⊢
        omega
      have z3 : -(H.natAbs : Int) ≤ H ∧ H ≤ (H.natAbs : Int) := by omega
      have g5 := Int.mul_le_mul_of_nonneg_right c10 hU0
      rw [Int.add_mul, Int.one_mul] at g5
      generalize (C.natAbs : Int) * t = w1 at z2 c8
      generalize (H.natAbs : Int) = w2 at z3 c8
      generalize hh' * 2 ^ E = w3 at z1 g5
      generalize A * e.Q ^ j = w4 at z1 f1
      generalize C * (j : Int) = w5 at z2 f1
      constructor
      · refine Int.le_of_mul_le_mul_left ?_ hqq
        rw [show q * q * ((s.ya - d) * 2 ^ E) = q * q * s.ya * 2 ^ E - q * q * d * 2 ^ E by grind,
          show q * q * (s.K * many e a (a + b) j) = s.K * (q * q) * many e a (a + b) j by grind, f1]
        generalize q * q * d * 2 ^ E = w6 at *
        omega
      · refine Int.le_of_mul_le_mul_left ?_ hqq
        rw [show q * q * ((s.ya + d) * 2 ^ E) = q * q * s.ya * 2 ^ E + q * q * d * 2 ^ E by grind,
          show q * q * (s.K * many e a (a + b) j) = s.K * (q * q) * many e a (a + b) j by grind, f1]
        generalize q * q * d * 2 ^ E = w6 at *
        omega
    have b3 : (s.yt - 1) * 2 ^ E ≤ s.K * ((a : Int) + b) := by
      rw [hT, Int.sub_mul, Int.one_mul]; omega
    have b4 : s.K * ((a : Int) + b + t * (eff l).g) ≤ (s.yt + 1) * 2 ^ E := by
      rw [he, Int.mul_add, hT, Int.add_mul, Int.one_mul]; omega
    have run := many_run hU hK l c11 a (a + b) ea eT (by omega) (by omega) b3 t b4 (by rw [he]; exact near) t (Nat.le_refl _)
    rw [he] at run
    obtain ⟨r1, r2, r3, r4, r5⟩ := run
    have f1 := form t
    refine ⟨(many e a (a + b) t).toNat, ((a : Int) + b + t * e.g - many e a (a + b) t).toNat, reduce_sound ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Int.mul_pos hK hqq
    · have : q % 2 = 1 := by omega
      simp [Int.mul_emod, hodd, this]
    · show s.K * (q * q) * _ = _
      rw [Int.toNat_of_nonneg r4, f1]
      have : e.Q ^ t = 2 ^ (m * t - E) * 2 ^ E := by
        rw [c4, ← Int.pow_mul, ← Int.pow_add]; congr 1; omega
      rw [this]
      grind
    · show s.K * (q * q) * _ = _
      rw [Int.toNat_of_nonneg r4, Int.toNat_of_nonneg (by omega)]
      have : s.K * (q * q) * (many e a (a + b) t + ((a : Int) + b + t * e.g - many e a (a + b) t)) = q * q * (s.K * (a + b) + s.K * (t * e.g)) := by grind
      rw [this, hT]
      grind
    · refine To.trans ?_ r1
      refine (To.refl _).eq ?_
      unfold St
      congr 1 <;> omega
  · cases h

/-! ## Chains and rounds -/

theorem chain_sound {E : Nat} (hE : Large E) : ∀ (f : Nat) (seen : List (Int × Nat)) (s s' : Sy) (a b : Nat), Rep E s a b →
    chain E f seen s = some s' → ∃ a' b', Rep E s' a' b' ∧ To (.A a b) (.A a' b') ∧ s'.rt % 2 = 0 := by
  intro f
  induction f with
  | zero => intro seen s s' a b _ h; cases h
  | succ f ih =>
    intro seen s s' a b hr h
    rw [chain] at h
    split at h
    · next t ht =>
      obtain ⟨l, _, hl⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨a1, b1, r1, k1⟩ := jump_sound hE hr hl
      obtain ⟨a2, b2, r2, k2, p⟩ := ih _ _ _ _ _ r1 h
      exact ⟨a2, b2, r2, k1.trans k2, p⟩
    · split at h
      · cases h
      · next n t ht =>
        obtain ⟨a1, b1, r1, k1, _⟩ := leap_sound hE _ _ _ _ _ _ _ hr ht
        split at h
        · next p => cases h; exact ⟨a1, b1, r1, k1, p⟩
        · next p =>
          split at h
          · next c =>
            obtain ⟨a2, b2, r2, k2⟩ := step_sound hE r1 c p
            obtain ⟨a3, b3, r3, k3, p3⟩ := ih _ _ _ _ _ r2 h
            exact ⟨a3, b3, r3, k1.trans (k2.trans k3), p3⟩
          · cases h

/-- `K (b + 2) = y 2^E + r`. -/
structure Tot (E : Nat) (K y r : Int) (b : Nat) : Prop where
  pos : 0 < K
  odd : K % 2 = 1
  h : K * (b + 2) = y * 2 ^ E + r

theorem round_sound {E : Nat} (hE : Large E) {K y r K' y' r' : Int} {b : Nat} (hr : Tot E K y r b)
    (h : round E K y r = some (K', y', r')) : ∃ b', Tot E K' y' r' b' ∧ To (.A 2 b) (.A 2 b') := by
  unfold round at h
  split at h
  · cases h
  · next s hs =>
    have h0 : Rep E ⟨K, 0, 2 * K, y, r⟩ 2 b := ⟨hr.pos, hr.odd, by simp only; push_cast; grind, by
      have := hr.h; simp only; push_cast; grind⟩
    obtain ⟨a1, b1, r1, k1, p1⟩ := chain_sound hE _ _ _ _ _ _ h0 hs
    split at h
    · next c =>
      have hb := lt_rep hE r1 c
      have hp := odd_total hE r1
      have k2 : To (.A a1 b1) (.B 2 (a1 - b1 - 1) (b1 + 1)) := .one (next_odd hb (by omega))
      have e1 : ((a1 - b1 - 1 : Nat) : Int) = 2 * a1 - (a1 + b1) - 1 := by omega
      have h2 : Rep E ⟨s.K, 0, 2 * s.K, 2 * s.ya - s.yt, 2 * s.ra - s.rt + s.K⟩ 2 (a1 - b1 - 1) := by
        have := r1.ha; have := r1.hT
        refine ⟨r1.pos, r1.odd, by simp only; push_cast; grind, ?_⟩
        rw [e1]; simp only; push_cast; grind
      split at h
      · cases h
      · next m u hu =>
        obtain ⟨a2, b2, r2, _, k3⟩ := leap_sound hE _ _ _ _ _ _ _ h2 hu
        have hK : u.K = s.K := by have := leap_K _ _ _ _ _ _ hu; exact this
        have k4 := k1.trans (k2.trans (k3 (b1 + 1)))
        have ha2 := r2.ha; have hT2 := r2.hT; have ha1 := r1.ha; have hT1 := r1.hT
        rw [hK] at ha2 hT2
        simp only at h
        split at h
        · next c2 =>
          cases h
          have : a2 = b2 := by
            have : s.K * ((a2 : Int) + b2) = s.K * (2 * a2) := by
              rw [hT2, c2.1, c2.2, show s.K * (2 * (a2 : Int)) = 2 * (s.K * a2) by grind, ha2]; grind
            have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt r1.pos) this
            omega
          subst this
          refine ⟨4 * a2 + 2 * (b1 + 1) + 6, ⟨r1.pos, r1.odd, ?_⟩, k4.trans (.one (by simp [next]))⟩
          push_cast; grind
        · split at h
          · next c2 =>
            cases h
            have hb2 := lt_rep hE r2 c2
            refine ⟨2 * a2 + 2 * (b1 + 1) + 2, ⟨r1.pos, r1.odd, ?_⟩, k4.trans (.one (next_back hb2))⟩
            push_cast; grind
          · cases h
    · cases h

/-! ## Levels -/

theorem norm_sound {i q : Nat} (h : norm i = some q) : 2 ^ (q + 2) ≤ i + q + 6 ∧ i + q + 8 ≤ 2 ^ (q + 3) := by
  unfold norm at h
  simp only at h
  split at h
  · next c => cases h; exact c
  · split at h
    · next c => cases h; exact ⟨by have := c.1; rw [show i.log2 - 2 + 1 + 2 = i.log2 - 2 + 3 by omega]; omega,
        by have := c.2; rw [show i.log2 - 2 + 1 + 3 = i.log2 - 2 + 4 by omega]; omega⟩
    · cases h

theorem four_i (i : Nat) (h : 1 ≤ i) : i + 4 ≤ 2 ^ (i + 2) := by
  have h1 := lt_pow i; rw [Nat.pow_add]; omega

theorem scale {E n : Nat} (h : E ≤ n) (K : Int) : K * 2 ^ (n - E) * 2 ^ E = K * 2 ^ n := by
  rw [Int.mul_assoc, ← Int.pow_add]; congr 2; omega

theorem rounds_sound {E i₀ : Nat} (hE : Large E) (h0 : E ≤ i₀) : ∀ (f i : Nat) (K y r : Int) (b j v : Nat), i₀ ≤ i → Tot E K y r b →
    rounds E i₀ f i K y r = some (j, v) → To (.A 2 b) (Lev j v) := by
  intro f
  induction f with
  | zero => intro i K y r b j v _ _ h; cases h
  | succ f ih =>
    intro i K y r b j v hi ht h
    rw [rounds] at h
    simp only at h
    generalize hi' : (if le (K * 2 ^ (i + 3 - E)) 0 y (r + K * (3 + i)) = true then i + 1 else i) = n at h
    have hn : i₀ ≤ n := by rw [← hi']; split <;> omega
    clear hi'
    obtain ⟨hK, hodd, hb⟩ := ht
    split at h
    · next c =>
      obtain ⟨_, _, hy⟩ := c
      split at h
      · next c2 =>
        obtain ⟨d1, d2, _⟩ := c2
        cases h
        have e1 : K * (r / K) = r := by have := Int.mul_ediv_add_emod r K; omega
        rw [hy, scale (by omega)] at hb
        have e2 : K * ((b : Int) + 2) = K * (2 ^ (j + 2) + r / K) := by grind
        have e3 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hK) e2
        have e4 : ((2 ^ (j + 2) : Nat) : Int) = 2 ^ (j + 2) := by push_cast; rfl
        have e5 := four_i j (by omega)
        refine (To.refl _).eq ?_
        unfold Lev
        congr 1
        rw [← e4] at e3
        omega
      · cases h
    · split at h
      · next c =>
        obtain ⟨c1, c2, c3, c4, c5⟩ := c
        split at h
        · next q hq =>
          cases h
          obtain ⟨q1, q2⟩ := norm_sound hq
          have hP : 2 * n + 8 ≤ 2 ^ ((2 * n + 7).log2 + 1) := Nat.lt_log2_self (n := 2 * n + 7)
          generalize (2 * n + 7).log2 + 1 = T at *
          have hTE : T ≤ E := by
            have h2 : ((2 ^ T : Nat) : Int) ≤ ((2 ^ E : Nat) : Int) := by push_cast; exact Int.le_trans c2 hE.1
            exact (Nat.pow_le_pow_iff_right (by omega)).1 (Int.ofNat_le.1 h2)
          have l1 := le_sound hE.1 c4
          have l2 := le_sound hE.1 c5
          rw [scale (by omega)] at l1 l2
          have e0 : y * 2 ^ E + (r + K * (6 + 2 * n)) = K * (b + 8 + 2 * n) := by grind
          rw [e0] at l1 l2
          have m1 : (2 : Int) ^ (n + 2) + 2 ^ T ≤ b + 8 + 2 * n := by
            refine Int.le_of_mul_le_mul_left (a := K) ?_ hK
            grind
          have m2 : (b : Int) + 8 + 2 * n ≤ 2 ^ (n + 3) := by
            refine Int.le_of_mul_le_mul_left (a := K) ?_ hK
            omega
          have m1' : 2 ^ (n + 2) + 2 ^ T ≤ b + 8 + 2 * n := by exact_mod_cast m1
          have m2' : b + 8 + 2 * n ≤ 2 ^ (n + 3) := by exact_mod_cast m2
          -- the power divides the rest
          have dv : 2 ^ T ∣ b + 8 + 2 * n := by
            have d1 : (2 : Int) ^ T ∣ K * (b + 8 + 2 * n) := by
              rw [← e0]
              have : (2 : Int) ^ T ∣ 2 ^ E := ⟨2 ^ (E - T), by rw [← Int.pow_add]; congr 1; omega⟩
              refine Int.dvd_add (Int.dvd_mul_of_dvd_right this) ?_
              rw [Int.add_comm]; exact Int.dvd_of_emod_eq_zero c3
            obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hK)
            have d2 : 2 ^ T ∣ k * (b + 8 + 2 * n) := by exact_mod_cast d1
            have cop : Nat.Coprime (2 ^ T) k := Nat.Coprime.pow_left _ (by
              rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show k % 2 = 1 by omega]; rfl)
            exact cop.dvd_of_dvd_mul_left d2
          have e3 := pow_step (n + 2)
          have dx : 2 ^ T ∣ 2 * 2 ^ (n + 2) - 8 - 2 * n - b := by
            have : 2 ^ T ∣ 2 ^ (n + 3) := Nat.pow_dvd_pow 2 (by omega)
            have := Nat.dvd_sub this dv
            rwa [show 2 ^ (n + 3) - (b + 8 + 2 * n) = 2 * 2 ^ (n + 2) - 8 - 2 * n - b by
              rw [show n + 3 = n + 2 + 1 by omega]; omega] at this
          rw [show n + 3 = n + 2 + 1 by omega] at m2'
          have t1 := even_level n c1 (n + 2 - T) T _ (by omega) hP dx (by omega)
          have t2 := t1.trans (even_exit n q c1 q1 q2)
          refine To.trans ((To.refl _).eq ?_) t2
          unfold Top
          congr 1
          omega
        · cases h
      · split at h
        · next K' y' r' hr =>
          obtain ⟨b', t1, t2⟩ := round_sound hE ⟨hK, hodd, hb⟩ hr
          exact t2.trans (ih _ _ _ _ _ _ _ hn t1 h)
        · cases h

theorem square_pow (i : Nat) (h : 12 ≤ i) : (4 * i + 18) * (4 * i + 18) ≤ 2 ^ (i + 3) := by
  obtain ⟨k, c, e, hc⟩ : ∃ k c, i = 2 * k + 10 + c ∧ c ≤ 1 := ⟨(i - 10) / 2, (i - 10) % 2, by omega, by omega⟩
  have h1 := lt_pow k
  have h2 := Nat.mul_le_mul h1 h1
  rw [← Nat.pow_add] at h2
  have h3 : 2 ^ (k + k) * 2 ^ 13 ≤ 2 ^ (i + 3) := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * i + 18 ≤ 8 * k + 62 := by omega
  have h5 := Nat.mul_le_mul h4 h4
  have h6 : (8 * k + 62) * (8 * k + 62) ≤ (k + 1) * (k + 1) * 2 ^ 13 := by grind
  omega

theorem four_mod (t : Nat) : 4 ^ t % 3 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.pow_succ]; omega

/-- **What `level` answers is right.** -/
theorem level_to {G i s j v : Nat} (h : level G i s = some (j, v)) : To (Lev i s) (Lev j v) := by
  unfold level at h
  split at h
  · cases h
  next c0 =>
  have hE : Large (i - G) := by
    refine ⟨?_, by omega⟩
    have : 2 ^ 1000 ≤ 2 ^ (i - G) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  split at h
  · next c1 =>
    split at h
    · next q hq =>
      cases h
      obtain ⟨q1, q2⟩ := norm_sound hq
      refine two_levels i s q ((2 * i + 9).log2 + 1) (by omega) (by omega) c1 (Nat.lt_log2_self (n := 2 * i + 9)) ?_ (by omega) (by omega)
      have h1 := Nat.log2_self_le (n := 2 * i + 9) (by omega)
      refine Nat.le_trans ?_ (square_pow i (by omega))
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul (by omega) (by omega)
    · cases h
  · next c1 =>
    simp only at h
    have b4 := four_i i (by omega)
    split at h
    · next c2 =>
      split at h
      · next c3 =>
        generalize ht : (i - G + 1) / 2 = t at h c3
        rw [Nat.shiftLeft_eq] at c3
        have e4 : 4 ^ t = 2 ^ (2 * t - (i - G)) * 2 ^ (i - G) := by
          rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
        have hZ : 4 ^ t * (3 * s + 8 + i) ≤ 2 ^ (i + 3) := by
          have := Nat.mul_le_mul_right (2 ^ (i - G)) c3
          rw [← Nat.pow_add, show G + 3 + (i - G) = i + 3 by omega] at this
          rw [e4]; grind
        have hmod : (4 ^ t * (3 * s + 8 + i)) % 3 = (8 + i) % 3 := by
          rw [Nat.mul_mod, four_mod]; omega
        have hge : 3 * s + 8 + i ≤ 4 ^ t * (3 * s + 8 + i) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
        obtain ⟨u, hu⟩ : ∃ u, 3 * u + 8 + i = 4 ^ t * (3 * s + 8 + i) := ⟨(4 ^ t * (3 * s + 8 + i) - 8 - i) / 3, by omega⟩
        refine (odd_run i (by omega) t s u (by omega) c2 hu hZ).trans ?_
        refine rounds_sound hE (by omega) _ _ _ _ _ _ _ _ (Nat.le_refl _) ⟨by omega, by omega, ?_⟩ h
        have e5 : ((2 ^ (i + 2) + u - 4 - i : Nat) : Int) = 2 ^ (i + 2) + u - 4 - i := by
          have : ((2 ^ (i + 2) : Nat) : Int) = 2 ^ (i + 2) := by push_cast; rfl
          omega
        have e6 : (3 : Int) * u + 8 + i = 2 ^ (2 * t - (i - G)) * 2 ^ (i - G) * (3 * s + 8 + i) := by
          rw [e4] at hu; exact_mod_cast hu
        have e7 : (2 : Int) ^ (i + 2) = 2 ^ (G + 2) * 2 ^ (i - G) := by rw [← Int.pow_add]; congr 1; omega
        rw [e5, e7]
        push_cast
        grind
      · cases h
    · refine rounds_sound hE (by omega) _ _ _ _ _ _ _ _ (Nat.le_refl _) ⟨by omega, by omega, ?_⟩ h
      have e5 : ((2 ^ (i + 2) + s - 4 - i : Nat) : Int) = 2 ^ (i + 2) + s - 4 - i := by
        have : ((2 ^ (i + 2) : Nat) : Int) = 2 ^ (i + 2) := by push_cast; rfl
        omega
      have e7 : (2 : Int) ^ (i + 2) = 2 ^ (G + 2) * 2 ^ (i - G) := by rw [← Int.pow_add]; congr 1; omega
      rw [e5, e7]
      grind

theorem levels_to {J : Nat} : ∀ (f i s j v : Nat), levels J f i s = some (j, v) → To (Lev i s) (Lev j v) := by
  intro f
  induction f with
  | zero => intro i s j v h; cases h
  | succ f ih =>
    intro i s j v h
    rw [levels] at h
    split at h
    · cases h; exact .refl _
    · split at h
      · next h3 =>
        refine To.trans ?_ (ih _ _ _ _ h)
        unfold level' at h3
        rcases Option.or_eq_some_iff.1 h3 with h3 | ⟨_, h3⟩
        · exact level_to h3
        rcases Option.or_eq_some_iff.1 h3 with h3 | ⟨_, h3⟩
        · exact level_to h3
        rcases Option.or_eq_some_iff.1 h3 with h3 | ⟨_, h3⟩ <;> exact level_to h3
      · cases h

theorem levels_le {J : Nat} : ∀ (f i s j v : Nat), levels J f i s = some (j, v) → J ≤ j := by
  intro f
  induction f with
  | zero => intro i s j v h; cases h
  | succ f ih =>
    intro i s j v h
    rw [levels] at h
    split at h
    · cases h; assumption
    · split at h
      · exact ih _ _ _ _ h
      · cases h

/-! ## The run -/

def isAt (a b : Nat) : State → Bool
  | .A a' b' => a' == a && b' == b
  | _ => false

theorem isAt_eq {a b : Nat} {t : State} (h : isAt a b t = true) : t = .A a b := by
  unfold isAt at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

/-- Jumps of `LongRun.lean` up to the start of level `i`, with `v = s`. -/
def meets (i s : Nat) : Nat → State → Bool
  | 0, _ => false
  | n + 1, t => if isAt 2 (2 ^ (i + 2) + s - (4 + i)) t then true else match advance t with
    | some t => meets i s n t
    | none => false

theorem meets_to {i s : Nat} : ∀ (n : Nat) (t : State), meets i s n t = true → To t (Lev i s) := by
  intro n
  induction n with
  | zero => intro t h; cases h
  | succ n ih =>
    intro t h
    rw [meets] at h
    split at h
    · next e => rw [isAt_eq e]; refine (To.refl _).eq ?_; unfold Lev; congr 1; try omega
    · split at h
      · next e => exact (advance_to e).trans (ih _ h)
      · cases h

/-- **Level `i` is reached**: the machine makes `2^(i+2)` steps from blank tape without halting. -/
theorem no_halt_of_level {i s : Nat} (h1 : 2 ≤ i) (h : To start (Lev i s)) : ∃ c, steps (2 ^ (i + 2)) init = some c := by
  have h3 := lt_pow i
  have e1 : 2 ^ (i + 1) = 2 * 2 ^ i := pow_step i
  have e2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := pow_step (i + 1)
  rw [e2]
  exact no_halt_of_to (by omega) h

/-- The same with a power of ten. -/
theorem no_halt_of_level_ten {i s k e : Nat} (hk : 10 * k ≤ i) (he : e = 3 * k) (h1 : 2 ≤ i) (h : To start (Lev i s)) :
    ∃ c, steps (2 * 10 ^ e) init = some c := by
  have h2 : 10 ^ e ≤ 2 ^ i := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by omega) hk)
    rw [he, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have h3 := lt_pow i
  have e1 : 2 ^ (i + 1) = 2 * 2 ^ i := pow_step i
  have e2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := pow_step (i + 1)
  exact no_halt_of_to (by omega) h

end H113170.Short

#print axioms H113170.Short.levels_to
#print axioms H113170.Short.no_halt_of_level_ten
