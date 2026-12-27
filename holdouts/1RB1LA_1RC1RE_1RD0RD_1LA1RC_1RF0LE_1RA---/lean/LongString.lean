import LastStocks

/-!
# A long run of cells is not used up in its gap: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written, for blocks of any length.  A sweep that erases a digit leaves its block as one long run of cells: 1^(6 n + 7), or (10)^k with k = 3 n + 4 or 3 n + 7, where n is the number of words of the block.

* `hit`: the first packet that reaches a run of ones walks over it, turns behind it, and leaves (10)^k there.
* `TenC`, `ten_life`: a certificate for a string in front of (10)^k: some packets lead to a string A, and then a cycle takes c words 10 and leads back to A.  So the run lasts for any number of cycles.
* `OneC`, `one_life`: the same for a string in front of a run of ones.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

def tn : List Bool := [true, false]
def tens (n : Nat) : List Bool := (List.replicate n tn).flatten
def Os (n : Nat) : List Bool := List.replicate n true

theorem app_tens (n : Nat) (T : Tape) : app (tens n) T = rep n tn T := by
  induction n with
  | zero => rfl
  | succ n ih => show app (tn ++ tens n) T = app tn (rep n tn T); rw [← app_app, ih]

theorem app_ones (n : Nat) (T : Tape) : app (Os n) T = rep n [true] T := by
  induction n with
  | zero => rfl
  | succ n ih => show app ([true] ++ Os n) T = app [true] (rep n [true] T); rw [← app_app, ih]

/-! ## The first packet that reaches a run of ones -/

theorem ones_in (n : Nat) (L R : Tape) : ∃ s, steps s (lcfg (rep n [true] L) R .A) = some (lcfg L (rep n [true] R) .A) :=
  ⟨_, cross_ml (δ := trans) (s := 1) (q := .A) (u := []) (w := [true]) (v := [true]) (fun _ _ => rfl) n L R⟩

theorem ones_turn (T R : Tape) : steps 11 (lcfg (app [false, true, false] T) (app [true, true] R) .A) = some ⟨app (Os 5) T, R, .D⟩ := rfl

theorem ones_back (k : Nat) : ∀ (L R : Tape), ∃ s, steps s ⟨L, rep k [true, true] R, .D⟩ = some ⟨rep k [false, true] L, R, .D⟩ := by
  induction k with
  | zero => exact fun L R => ⟨0, rfl⟩
  | succ k ih =>
    intro L R
    have h1 : steps 2 ⟨L, app [true, true] (rep k [true, true] R), .D⟩ = some ⟨app [false, true] L, rep k [true, true] R, .D⟩ := rfl
    obtain ⟨s, h2⟩ := ih (app [false, true] L) R
    rw [rep_app_comm] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

theorem ones_two (k : Nat) (R : Tape) : rep (2 * k) [true] R = rep k [true, true] R := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp only [rep_succ]; rw [ih]; rfl

/-- **The run is crossed once and becomes (10)^k.** -/
theorem hit {S0 R1 F : List Bool} {c : Nat} (h1 : isA (lrun trans 20000 0 S0 pk .E) R1 = true) (h2 : isR (lrun trans 20000 0 (tens c) R1 .C) F = true)
    (j : Nat) (T : Tape) : V (app S0 (rep (2 * (c + j) + 3) [true] (app [false, true, false] T))) (app F (rep j tn (app (Os 6) T))) := by
  intro R
  unfold isA at h1; split at h1
  · rename_i n1 r' e1
    have hr := eq_of_beq h1; subst hr
    have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (2 * (c + j) + 3) [true] (app [false, true, false] T)) R
    obtain ⟨n2, s2⟩ := ones_in (2 * (c + j) + 3) (app [false, true, false] T) (app r' R)
    have e2 : rep (2 * (c + j) + 3) [true] (app r' R) = app [true, true] (rep (c + j) [true, true] (app [true] (app r' R))) := by
      rw [← ones_two, rep_app_comm]; rfl
    rw [e2] at s2
    have s3 := ones_turn T (rep (c + j) [true, true] (app [true] (app r' R)))
    obtain ⟨n4, s4⟩ := ones_back (c + j) (app (Os 5) T) (app [true] (app r' R))
    have s5 : steps 1 ⟨rep (c + j) [false, true] (app (Os 5) T), app [true] (app r' R), .D⟩
        = some ⟨app [true] (rep (c + j) [false, true] (app (Os 5) T)), app r' R, .C⟩ := rfl
    have e5 : app [true] (rep (c + j) [false, true] (app (Os 5) T)) = app (tens c) (rep j tn (app (Os 6) T)) := by
      rw [rep_rotate (c + j) [true] [false, true] tn rfl, show app [true] (app (Os 5) T) = app (Os 6) T from rfl, rep_add, ← app_tens]
    rw [e5] at s5
    unfold isR at h2; split at h2
    · rename_i n3 l' e3
      have hl := eq_of_beq h2; subst hl
      have s6 := lrun_sound trans 20000 0 _ _ _ _ e3 (rep j tn (app (Os 6) T)) R
      exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5) s6⟩
    · simp at h2
  · cases h1

/-! ## A run of words 10 -/

/-- From F to A with a words, then from A to A with c words. -/
structure TenC where
  F : List Bool
  p : List Op
  a : Nat
  A : List Bool
  q : List Op
  c : Nat

def TenC.ok (C : TenC) : Bool := C.p.all quiet && C.q.all quiet && exec C.p (C.F ++ tens C.a) == some C.A && exec C.q (C.A ++ tens C.c) == some C.A

/-- The packets of r cycles. -/
def TenC.per (C : TenC) : Nat → Nat
  | 0 => 0
  | r + 1 => cost C.q + 4 ^ levs C.q * C.per r

def TenC.packets (C : TenC) (r : Nat) : Nat := cost C.p + 4 ^ levs C.p * C.per r

theorem cycles {C : TenC} (h : C.q.all quiet = true) (he : exec C.q (C.A ++ tens C.c) = some C.A) (Y : Tape) : ∀ r : Nat,
    ∃ f, Row (r * levs C.q) f ∧ Trips (C.per r) (app C.A (rep (r * C.c) tn Y)) (f (app C.A Y))
  | 0 => ⟨id, by rw [Nat.zero_mul]; exact .nil, by rw [Nat.zero_mul]; rfl⟩
  | r + 1 => by
    obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ he (quiet_resp _ h (rep (r * C.c) tn Y))
    obtain ⟨f2, r2, k2⟩ := cycles h he Y r
    obtain ⟨f3, r3, k3⟩ := r1.trips k2
    refine ⟨_, by rw [Nat.succ_mul, Nat.add_comm]; exact r3.comp r2, ?_⟩
    have k4 := Trips.add k1 k3
    rwa [← app_app, app_tens, ← rep_add, show C.c + r * C.c = (r + 1) * C.c by rw [Nat.succ_mul, Nat.add_comm]] at k4

/-- **A run of words 10 lasts.**  After r cycles j words of it are still there, whatever stands behind it. -/
theorem ten_life {C : TenC} (h : C.ok = true) (r j : Nat) (Y : Tape) :
    ∃ v f, Row v f ∧ Trips (C.packets r) (app C.F (rep (C.a + r * C.c + j) tn Y)) (f (app C.A (rep j tn Y))) := by
  simp only [TenC.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ h3 (quiet_resp _ h1 (rep (r * C.c + j) tn Y))
  obtain ⟨f2, r2, k2⟩ := cycles h2 h4 (rep j tn Y) r
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  refine ⟨_, _, r3.comp r2, ?_⟩
  rw [← rep_add] at k3
  have k4 := Trips.add k1 k3
  rwa [← app_app, app_tens, ← rep_add, ← Nat.add_assoc] at k4

/-! ## A run of ones -/

/-- The string F with e ones of the run goes to a string from which the next packet reaches the run (`hit`), and then comes a run of words 10. -/
structure OneC where
  F : List Bool
  p : List Op
  e : Nat
  S : List Bool
  R : List Bool
  b : Nat
  T : TenC

def OneC.ok (C : OneC) : Bool := C.p.all quiet && exec C.p (C.F ++ Os C.e) == some (uL ++ C.S) && isA (lrun trans 20000 0 C.S pk .E) C.R &&
  isR (lrun trans 20000 0 (tens C.b) C.R .C) C.T.F && C.T.ok

def OneC.packets (C : OneC) (r : Nat) : Nat := cost C.p + 4 ^ levs C.p * (1 + C.T.packets r)

/-- **A run of ones lasts.** -/
theorem one_life {C : OneC} (h : C.ok = true) (r j : Nat) (Y : Tape) :
    ∃ v f, Row v f ∧ Trips (C.packets r) (app C.F (rep (C.e + (2 * (C.b + (C.T.a + r * C.T.c + j)) + 3)) [true] (app [false, true, false] Y)))
      (f (app C.T.A (rep j tn (app (Os 6) Y)))) := by
  simp only [OneC.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨f1, r1, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (2 * (C.b + (C.T.a + r * C.T.c + j)) + 3) [true] (app [false, true, false] Y)))
  have k2 := hit h3 h4 (C.T.a + r * C.T.c + j) Y
  obtain ⟨v, f3, r3, k3⟩ := ten_life h5 r j (app (Os 6) Y)
  obtain ⟨f4, r4, k4⟩ := r1.trips (Trips.add (Trips.one ⟨_, (app_app ..).symm, k2⟩) k3)
  refine ⟨_, _, r4.comp r3, ?_⟩
  rw [rep_add, ← app_ones, app_app]
  exact Trips.add k1 k4

/-! ## Longer than the gap

The block behind a gap has n' words, the last erased digit had n = n'/4 words, and the gap is full after about 1.5 n' = 6 n packets (computed, `py/after/whole_row.cpp`).  So 7 n packets are more than fit. -/

/-- Packets for each cycle, at least. -/
def TenC.gain (C : TenC) : Nat := if levs C.q = 0 then cost C.q else 21

theorem four_pow (r : Nat) : 64 * (r - 2) ≤ 4 ^ r := by
  match r with
  | 0 | 1 | 2 => decide
  | r + 3 =>
    induction r with
    | zero => decide
    | succ r ih => rw [show 4 ^ (r + 1 + 3) = 4 ^ (r + 3) * 4 from rfl]; omega

theorem per_low {C : TenC} (h : 1 ≤ cost C.q) (r : Nat) : C.gain * (r - 2) ≤ C.per r + 1 := by
  unfold TenC.gain
  split
  · rename_i h0
    have : ∀ r, C.per r = cost C.q * r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => show cost C.q + 4 ^ levs C.q * C.per r = _; rw [h0, ih, Nat.pow_zero, Nat.one_mul, Nat.mul_succ, Nat.add_comm]
    rw [this]
    exact Nat.le_succ_of_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · rename_i h0
    have : ∀ r, 4 ^ r ≤ 3 * C.per r + 1 := by
      intro r
      induction r with
      | zero => exact Nat.le_refl 1
      | succ r ih =>
        show _ ≤ 3 * (cost C.q + 4 ^ levs C.q * C.per r) + 1
        have h4 : 4 ≤ 4 ^ levs C.q := Nat.pow_le_pow_right (n := 4) (by decide) (Nat.pos_of_ne_zero h0)
        have := Nat.mul_le_mul_right (C.per r) h4
        rw [Nat.pow_succ]; omega
    have h1 := this r
    have h2 := four_pow r
    omega

/-- K: the packets for each packet at the cycle; k: the words 10 that are used before the cycle.  The inequality of `enough` for n = 1000. -/
def TenC.fits (C : TenC) (K k : Nat) : Bool := decide (1 ≤ C.c ∧ 1 ≤ cost C.q ∧ k + 1 ≤ 3000 ∧
  K * C.gain * (k + 1 + 3 * C.c) + K * C.c + 7000 * C.c ≤ 3000 * (K * C.gain))

theorem enough {C : TenC} {K k : Nat} (h : C.fits K k = true) {n : Nat} (hn : 1000 ≤ n) :
    ∃ r j, 1 ≤ j ∧ 3 * n = k + r * C.c + j ∧ 7 * n ≤ K * C.per r := by
  simp only [TenC.fits, decide_eq_true_eq] at h
  obtain ⟨hc, hq, hk, h⟩ := h
  have hd := Nat.div_add_mod (3 * n - k - 1) C.c
  have hm := Nat.mod_lt (3 * n - k - 1) hc
  generalize hr : (3 * n - k - 1) / C.c = r at hd
  refine ⟨r, 3 * n - k - r * C.c, by rw [Nat.mul_comm r]; omega, by rw [Nat.mul_comm r]; omega, ?_⟩
  have hp := Nat.mul_le_mul_left K (per_low hq r)
  rw [Nat.mul_add, ← Nat.mul_assoc] at hp
  generalize K * C.gain = G at *
  generalize K * C.per r = P at *
  refine Nat.le_of_mul_le_mul_left (?_ : C.c * (7 * n) ≤ C.c * P) hc
  -- C.c * (r - 2) is at least 3 n - k - 1 - 3 C.c
  have h1 : 3 * n ≤ C.c * (r - 2) + (k + 1 + 3 * C.c) := by
    have : C.c * r ≤ C.c * (r - 2) + 2 * C.c := by
      rw [Nat.mul_comm 2, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h2 := Nat.mul_le_mul_left G h1
  have h3 := Nat.mul_le_mul_left C.c hp
  have h4 : 7 * C.c ≤ 3 * G := by
    have : 7000 * C.c ≤ 3000 * G := by omega
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = 1000 + m := ⟨n - 1000, by omega⟩
  have h5 := Nat.mul_le_mul_right m h4
  have e1 : G * (3 * (1000 + m)) = 3000 * G + 3 * G * m := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 3 G m, ← Nat.mul_left_comm G 3 m, Nat.mul_comm G (3 * 1000)]
  have e2 : C.c * (7 * (1000 + m)) = 7000 * C.c + 7 * C.c * m := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 7 C.c m, ← Nat.mul_left_comm C.c 7 m, Nat.mul_comm C.c (7 * 1000)]
  have e3 : G * (C.c * (r - 2) + (k + 1 + 3 * C.c)) = C.c * (G * (r - 2)) + G * (k + 1 + 3 * C.c) := by
    rw [Nat.mul_add, Nat.mul_left_comm]
  have e4 : C.c * (P + K * 1) = C.c * P + K * C.c := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm C.c K]
  rw [e1, e3] at h2
  rw [e4] at h3
  rw [e2]
  omega

/-- A certificate that is good enough for all n from 1000 on. -/
def TenC.long (C : TenC) : Bool := C.ok && C.fits (4 ^ levs C.p) C.a
def OneC.long (C : OneC) : Bool := C.ok && C.e % 2 == 0 && C.T.fits (4 ^ (levs C.p + levs C.T.p)) (C.e / 2 + C.b + C.T.a)

/-- **A string in front of (10)^m is not used up by 7 n packets**, if m ≥ 3 n. -/
theorem ten_long {C : TenC} (h : C.long = true) {n m : Nat} (hn : 1000 ≤ n) (hm : 3 * n ≤ m) (Y : Tape) :
    ∃ t v f j, 7 * n ≤ t ∧ 1 ≤ j ∧ Row v f ∧ Trips t (app C.F (rep m tn Y)) (f (app C.A (rep j tn Y))) := by
  simp only [TenC.long, Bool.and_eq_true] at h
  obtain ⟨r, j, h1, h2, h3⟩ := enough h.2 hn
  obtain ⟨v, f, h4, h5⟩ := ten_life h.1 r (j + (m - 3 * n)) Y
  rw [show C.a + r * C.c + (j + (m - 3 * n)) = m by omega] at h5
  exact ⟨_, v, f, _, Nat.le_trans h3 (Nat.le_add_left ..), by omega, h4, h5⟩

/-- **A string in front of 1^(6 n + 7) 010 is not used up by 7 n packets.** -/
theorem one_long {C : OneC} (h : C.long = true) {n : Nat} (hn : 1000 ≤ n) (Y : Tape) :
    ∃ t v f j, 7 * n ≤ t ∧ 1 ≤ j ∧ Row v f ∧
      Trips t (app C.F (rep (6 * n + 7) [true] (app [false, true, false] Y))) (f (app C.T.A (rep j tn (app (Os 6) Y)))) := by
  simp only [OneC.long, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, j, h1, h2, h3⟩ := enough h.2 hn
  obtain ⟨v, f, h4, h5⟩ := one_life h.1.1 r (j + 2) Y
  rw [show C.e + (2 * (C.b + (C.T.a + r * C.T.c + (j + 2))) + 3) = 6 * n + 7 by omega] at h5
  refine ⟨_, v, f, _, ?_, by omega, h4, h5⟩
  refine Nat.le_trans h3 ?_
  unfold OneC.packets TenC.packets
  rw [Nat.pow_add, Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left (4 ^ levs C.p) ?_) (Nat.le_add_left ..)
  omega

end H60438

#print axioms H60438.ten_long
#print axioms H60438.one_long
