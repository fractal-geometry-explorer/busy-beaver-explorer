import Changes

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: from one overflow to the next, for tapes of any length

`Sys m x p l t` says that a row of digits takes `m` carries, one after the other, and overflows at the next one.  A digit in front of
such a row makes a row that takes `4m` carries, and it loses `m / 2` pairs of words (`Sys.cons`).  So the change of the whole tape from
one overflow to the next is known exactly, for any number of digits (`cycle`).  If one run `r` is used up on the way and `r` is even
(first kind of change), its digit goes away and the digits to its right lose `(4m + 6r + 2) / 2` times a power of 4 in that cycle,
and in each later one a quarter of what they lost before (`merge_cycle`).  Kernel only. -/

namespace H153488

open TM Dig Top Res

theorem four_pos (n : Nat) : 0 < 4 ^ n := Nat.pow_pos (by omega)

/-- The digit in phase `p` (0 to 3) with life `ρ`. -/
def D : Nat → Nat → Dig
  | 0, ρ => w0 ρ
  | 1, ρ => w1 ρ
  | 2, ρ => w2 (ρ - 1)
  | _, ρ => w3 (ρ - 1)

/-- A digit `b` carries after an overflow. -/
def Dz : Nat → Nat → Dig
  | 0, ρ => U ρ
  | 1, ρ => T ρ
  | b + 2, ρ => D ((b + 1) % 4) ρ

/-- How many of the first `b` carries after an overflow get through a digit. -/
def pas (b : Nat) : Nat := if b < 2 then 0 else (b + 3) / 4

/-- How many of the first `b` carries after an overflow take a pair of words from the digit to the right. -/
def tr (b : Nat) : Nat := (b - 1) / 2

/-- Whether the next carry does. -/
def fl (b : Nat) : Bool := decide (2 ≤ b ∧ b % 2 = 0)

theorem tr_succ (b : Nat) : tr (b + 1) = tr b + (if fl b then 1 else 0) := by
  unfold tr fl
  by_cases h : 2 ≤ b ∧ b % 2 = 0
  · rw [decide_eq_true h]; simp only [ite_true]; omega
  · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ite_false]; omega

theorem tr_mono {a b : Nat} (h : a ≤ b) : tr a ≤ tr b := by unfold tr; omega

/-- The state `x b` after `b` carries, up to `m`; the next one overflows. -/
structure Sys (m : Nat) (x : Nat → List Dig × Top) (p : Nat) (l : List Dig) (t : Top) : Prop where
  step : ∀ b, b < m → carry (x b).1 (x b).2 = ok (x (b + 1)).1 (x (b + 1)).2 (fl b)
  over : carry (x m).1 (x m).2 = ov p l t
  even : m % 2 = 0
  four : 4 ≤ m

/-- A digit with run `ρ` in front of the row `x`. -/
def front (ρ : Nat) (x : Nat → List Dig × Top) (b : Nat) : List Dig × Top :=
  (Dz b (ρ - tr (pas b)) :: (x (pas b)).1, (x (pas b)).2)

theorem Dz_four (k ρ : Nat) : Dz (4 * k + 4) ρ = w3 (ρ - 1) := by
  show D ((4 * k + 2 + 1) % 4) ρ = _; rw [show (4 * k + 2 + 1) % 4 = 3 by omega]; rfl
theorem Dz_five (k ρ : Nat) : Dz (4 * k + 5) ρ = w0 ρ := by
  show D ((4 * k + 3 + 1) % 4) ρ = _; rw [show (4 * k + 3 + 1) % 4 = 0 by omega]; rfl
theorem Dz_six (k ρ : Nat) : Dz (4 * k + 6) ρ = w1 ρ := by
  show D ((4 * k + 4 + 1) % 4) ρ = _; rw [show (4 * k + 4 + 1) % 4 = 1 by omega]; rfl
theorem pas_eq {b : Nat} (h : 2 ≤ b) : pas b = (b + 3) / 4 := by unfold pas; rw [ite_eq_right (by omega)]

/-- One carry into a digit in front of a row, while its run lasts. -/
theorem front_step {ρ b : Nat} {x : Nat → List Dig × Top} (h : tr (pas b) + 1 ≤ ρ ∨ b % 4 ≠ 2 ∧ tr (pas b) ≤ ρ ∧ (b = 1 ∨ b % 4 = 1 ∨ b = 0))
    (hx : ∀ c, c ≤ (b + 3) / 4 → c + 1 = pas (b + 1) → carry (x c).1 (x c).2 = ok (x (c + 1)).1 (x (c + 1)).2 (fl c)) :
    carry (front ρ x b).1 (front ρ x b).2 = ok (front ρ x (b + 1)).1 (front ρ x (b + 1)).2 (fl b) := by
  unfold front
  by_cases b1 : b = 1
  · subst b1
    have g := hx 0 (by omega) rfl
    rw [show pas 1 = 0 from rfl, show pas (1 + 1) = 0 + 1 from rfl]
    show carry (T _ :: _) _ = _
    rw [carry, g]; rfl
  · by_cases b4 : 2 ≤ b ∧ b % 4 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, b = 4 * k + 4 := ⟨b / 4 - 1, by omega⟩
      have p1 : pas (4 * k + 4) = k + 1 := by rw [pas_eq (by omega)]; omega
      have p2 : pas (4 * k + 4 + 1) = k + 1 + 1 := by rw [pas_eq (by omega)]; omega
      have g := hx (k + 1) (by omega) p2.symm
      have f : fl (4 * k + 4) = true := by unfold fl; exact decide_eq_true (by omega)
      rw [p1] at h
      rw [p1, p2, Dz_four, show 4 * k + 4 + 1 = 4 * k + 5 from rfl, Dz_five, f, carry, g, tr_succ (k + 1)]
      cases fl (k + 1)
      · show ok (w0 (ρ - tr (k + 1) - 1 + 1) :: _) _ _ = ok (w0 (ρ - (tr (k + 1) + 0)) :: _) _ _
        rw [show ρ - tr (k + 1) - 1 + 1 = ρ - (tr (k + 1) + 0) by omega]
      · show ok (w0 (ρ - tr (k + 1) - 1) :: _) _ _ = ok (w0 (ρ - (tr (k + 1) + 1)) :: _) _ _
        rw [show ρ - tr (k + 1) - 1 = ρ - (tr (k + 1) + 1) by omega]
    · have q : pas (b + 1) = pas b := by unfold pas; split <;> split <;> omega
      rw [q]
      generalize hc : ρ - tr (pas b) = c
      have hc1 : b % 4 = 2 → 1 ≤ c := by omega
      match b, b1, b4 with
      | 0, _, _ => show carry (U c :: _) _ = _; rw [carry]; rfl
      | 1, b1, _ => exact absurd rfl b1
      | b + 2, _, b4 =>
        have : (b + 1) % 4 = 0 ∨ (b + 1) % 4 = 1 ∨ (b + 1) % 4 = 2 := by omega
        show carry (D ((b + 1) % 4) c :: _) _ = ok (D ((b + 1 + 1) % 4) c :: _) _ _
        rcases this with e | e | e
        · rw [e, show (b + 1 + 1) % 4 = 1 by omega, show fl (b + 2) = false from decide_eq_false (by omega)]
          show carry (w0 c :: _) _ = _; rw [carry]; rfl
        · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
          rw [e, show (b + 1 + 1) % 4 = 2 by omega, show fl (b + 2) = true from decide_eq_true (by omega)]
          show carry (w1 (d + 1) :: _) _ = _; rw [carry]; rfl
        · rw [e, show (b + 1 + 1) % 4 = 3 by omega, show fl (b + 2) = false from decide_eq_false (by omega)]
          show carry (w2 (c - 1) :: _) _ = _; rw [carry]; rfl

/-- **A digit in front of a row** takes four times as many carries and loses half as many pairs of words as the row takes carries. -/
theorem Sys.cons {m p : Nat} {x : Nat → List Dig × Top} {l : List Dig} {t : Top} (h : Sys m x p l t) {ρ : Nat} (hρ : m / 2 ≤ ρ) :
    Sys (4 * m) (front ρ x) (ρ - m / 2) (U p :: l) t := by
  have e := h.even; have f := h.four
  refine ⟨fun b hb => front_step (Or.inl ?_) (fun c _ hc => h.step c ?_), ?_, by omega, by omega⟩
  · unfold tr pas; split <;> omega
  · by_cases b1 : b = 0
    · subst b1; exact absurd hc (by decide +revert)
    · rw [pas_eq (by omega)] at hc; omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold front
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, Dz_four, show pas (4 * k + 4) = k + 1 by rw [pas_eq (by omega)]; omega, carry, h.over]
    show ov (ρ - tr (k + 1) - 1) _ _ = _
    rw [show ρ - tr (k + 1) - 1 = ρ - (k + 1) / 2 by unfold tr; omega]

/-! ## The first kind of change -/

/-- A digit with an even run `r` in front of a digit with run `c`, when `r` does not last until the overflow. -/
def merged (r c : Nat) (x : Nat → List Dig × Top) (b : Nat) : List Dig × Top :=
  if b ≤ 8 * r + 2 then front r (front c x) b else front (c + 1) x (b - (6 * r + 2))

/-- **The first kind of change.**  The digit with run `r` disappears, the one behind it gains a pair of words, and the row takes
`6r + 2` carries more than the row without that digit. -/
theorem Sys.merge {m p : Nat} {x : Nat → List Dig × Top} {l : List Dig} {t : Top} (h : Sys m x p l t) {r c : Nat} (hc : m / 2 ≤ c)
    (h2 : 2 ≤ r) (he : r % 2 = 0) (hr : r < 2 * m) :
    Sys (4 * m + 6 * r + 2) (merged r c x) (c + 1 - m / 2) (U p :: l) t := by
  have A := h.cons hc
  have B := h.cons (ρ := c + 1) (by omega)
  refine ⟨fun b hb => ?_, ?_, by omega, by omega⟩
  · unfold merged
    by_cases h1 : b + 1 ≤ 8 * r + 2
    · rw [ite_eq_left (by omega), ite_eq_left h1]
      refine front_step ?_ (fun d _ hd => A.step d ?_)
      · by_cases hb : b ≤ 8 * r
        · left; unfold tr pas; split <;> omega
        · right; rw [show b = 8 * r + 1 by omega, pas_eq (by omega)]; unfold tr; omega
      · by_cases b0 : b = 0
        · subst b0; exact absurd hd (by decide +revert)
        · rw [pas_eq (by omega)] at hd; omega
    · by_cases h3 : b = 8 * r + 2
      · subst h3
        obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 2 := ⟨r / 2 - 1, by omega⟩
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        have q : pas (8 * (2 * k + 2) + 2) = 4 * k + 5 := by rw [pas_eq (by omega)]; omega
        rw [show 8 * (2 * k + 2) + 2 + 1 - (6 * (2 * k + 2) + 2) = 4 * k + 5 by omega]
        have f : fl (8 * (2 * k + 2) + 2) = true := by unfold fl; exact decide_eq_true (by omega)
        rw [f]
        unfold front
        rw [q, show 8 * (2 * k + 2) + 2 = 4 * (4 * k + 3) + 6 by omega, Dz_six, Dz_five, Dz_five,
          show 2 * k + 2 - tr (4 * k + 5) = 0 by unfold tr; omega]
        have : tr (pas (4 * k + 5)) ≤ c := by rw [pas_eq (by omega)]; unfold tr; omega
        rw [show c + 1 - tr (pas (4 * k + 5)) = c - tr (pas (4 * k + 5)) + 1 by omega, carry]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show b + 1 - (6 * r + 2) = b - (6 * r + 2) + 1 by omega,
          B.step _ (by omega)]
        have : fl (b - (6 * r + 2)) = fl b := by unfold fl; exact decide_eq_decide.2 (by omega)
        rw [this]
  · unfold merged
    rw [ite_eq_right (by omega), show 4 * m + 6 * r + 2 - (6 * r + 2) = 4 * m by omega]
    exact B.over

/-! ## The whole tape -/

/-- The digit at the left end. -/
def last : Nat → List Dig × Top
  | 0 => ([U 0], t0 0)
  | 1 => ([T 0], t0 0)
  | 2 => ([], t1 0)
  | 3 => ([w0 0], s)
  | _ => ([w1 0], s)

theorem sys_last : Sys 4 last 0 [] (t0 0) := by
  refine ⟨fun b hb => ?_, by simp [last, carry], by omega, by omega⟩
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [last, carry, carryTop, passT, fl]

/-- What the runs lose when the row behind them takes `m` carries. -/
def lose (m : Nat) : List Nat → List Nat
  | [] => []
  | ρ :: ρs => (ρ - m * 4 ^ ρs.length / 2) :: lose m ρs

/-- No run is used up. -/
def Long (m : Nat) : List Nat → Prop
  | [] => True
  | ρ :: ρs => m * 4 ^ ρs.length / 2 ≤ ρ ∧ Long m ρs

/-- Many digits in front of a row. -/
theorem Sys.many {m p : Nat} {x : Nat → List Dig × Top} {l : List Dig} {t : Top} (h : Sys m x p l t) (ρs : List Nat)
    (hl : Long m ρs) : ∃ y q k, Sys (m * 4 ^ ρs.length) y q k t ∧ y 0 = (ρs.map U ++ (x 0).1, (x 0).2) ∧
      U q :: k = (lose m ρs).map U ++ U p :: l := by
  induction ρs with
  | nil => exact ⟨x, p, l, by rw [List.length_nil, Nat.pow_zero, Nat.mul_one]; exact h, rfl, rfl⟩
  | cons ρ ρs ih =>
    obtain ⟨y, q, k, s, e, u⟩ := ih hl.2
    refine ⟨front ρ y, ρ - m * 4 ^ ρs.length / 2, U q :: k, ?_, ?_, ?_⟩
    · have g := s.cons hl.1
      rw [show 4 * (m * 4 ^ ρs.length) = m * 4 ^ (ρ :: ρs).length by rw [List.length_cons, Nat.pow_succ]; ac_rfl] at g
      exact g
    · show (U (ρ - 0) :: (y 0).1, (y 0).2) = _; rw [e]; rfl
    · rw [u]; rfl

/-- `b` carries into the row behind the new digit. -/
theorem Sys.run {m p : Nat} {x : Nat → List Dig × Top} {l : List Dig} {t : Top} (h : Sys m x p l t) (b Z : Nat) (hb : b + 1 ≤ m)
    (hZ : tr (b + 1) ≤ Z) :
    iter (1 + 4 * b) (0, w3 Z :: (x 0).1, (x 0).2) = some (2 * b, w0 (Z + 1 - tr (b + 1)) :: (x (b + 1)).1, (x (b + 1)).2) := by
  induction b with
  | zero =>
    have g := h.step 0 (by omega)
    show (next 0 (w3 Z :: (x 0).1) (x 0).2).bind (iter 0) = _
    unfold next; rw [carry, g]; rfl
  | succ b ih =>
    have t := tr_succ (b + 1)
    have g := ih (by omega) (by omega)
    have c := h.step (b + 1) (by omega)
    rw [show 1 + 4 * (b + 1) = 1 + 4 * b + 4 by omega, iter_add g, show Z + 1 - tr (b + 1) = Z - tr (b + 1) + 1 by omega, iter_four c, t]
    cases e : fl (b + 1) <;> rw [e] at t <;> simp only [Bool.false_eq_true, ite_true, ite_false] at t ⊢
    · rw [show Z - tr (b + 1) + 1 = Z + 1 - (tr (b + 1) + 0) by omega]; rfl
    · rw [show Z - tr (b + 1) = Z + 1 - (tr (b + 1) + 1) by omega]; rfl

/-- From one overflow of the whole tape to the next. -/
theorem Sys.whole {m p : Nat} {x : Nat → List Dig × Top} {l : List Dig} {t : Top} (h : Sys m x p l t) (Z : Nat) (hZ : m / 2 ≤ Z + 1) :
    iter (4 * m + 1) (0, w3 Z :: (x 0).1, (x 0).2) = some (0, w3 (2 * m - 1) :: U (Z + 1 - m / 2) :: U p :: l, t) := by
  have e := h.even; have f := h.four; have o := h.over
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  have tb : tr (b + 1) = (b + 1) / 2 - 1 := by unfold tr; omega
  have g := h.run b Z (by omega) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, Z + 1 - tr (b + 1) = c + 1 := ⟨Z - tr (b + 1), by omega⟩
  rw [show 4 * (b + 1) + 1 = 1 + 4 * b + 4 by omega, iter_add g, hc]
  simp [iter, next, carry, after, o, pass3, show 2 * (b + 1) - 1 = 2 * b + 1 by omega, show Z + 1 - (b + 1) / 2 = c by omega]

/-- The tape right after an overflow, with a digit without a run at the left end. -/
def After (Z : Nat) (ρs : List Nat) : Nat × List Dig × Top := (0, w3 Z :: (ρs.map U ++ [U 0]), t0 0)

/-- **From one overflow to the next when no run is used up**, for any number of digits. -/
theorem cycle (Z : Nat) (ρs : List Nat) (h : Long 4 ρs) (hZ : 4 * 4 ^ ρs.length / 2 ≤ Z + 1) :
    iter (4 * (4 * 4 ^ ρs.length) + 1) (After Z ρs) =
      some (After (2 * (4 * 4 ^ ρs.length) - 1) ((Z + 1 - 4 * 4 ^ ρs.length / 2) :: lose 4 ρs)) := by
  obtain ⟨y, q, k, s, e, u⟩ := sys_last.many ρs h
  have g := s.whole Z hZ
  rw [e, u] at g
  unfold After; rw [List.map_cons]; exact g

/-- **The first kind of change, on the whole tape.**  The run `r` (even, not 0) is used up before the next overflow; every other run
lasts.  Its digit is gone at the next overflow, the digit behind it has a pair of words more, and the digits `ρs` in front have lost
what they would lose in front of a row that takes `4m + 6r + 2` carries. -/
theorem merge_cycle (Z r c : Nat) (ρs σs : List Nat) (m M : Nat) (hm : m = 4 * 4 ^ σs.length) (hM : M = (4 * m + 6 * r + 2) * 4 ^ ρs.length)
    (hσ : Long 4 (c :: σs)) (h2 : 2 ≤ r) (he : r % 2 = 0) (hr : r < 2 * m) (hρ : Long (4 * m + 6 * r + 2) ρs) (hZ : M / 2 ≤ Z + 1) :
    iter (4 * M + 1) (After Z (ρs ++ r :: c :: σs)) =
      some (After (2 * M - 1) ((Z + 1 - M / 2) :: lose (4 * m + 6 * r + 2) ρs ++ (c + 1 - m / 2) :: lose 4 σs)) := by
  subst hM
  obtain ⟨y, q, k, s, e, u⟩ := sys_last.many σs hσ.2
  rw [← hm] at s
  have a := s.merge (r := r) (c := c) (by rw [hm]; exact hσ.1) h2 he hr
  obtain ⟨y', q', k', s', e', u'⟩ := a.many ρs hρ
  have g := s'.whole Z hZ
  have e0 : merged r c y 0 = (U r :: U c :: (y 0).1, (y 0).2) := rfl
  rw [e', u', e0, e, u] at g
  unfold After
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact g

#print axioms cycle
#print axioms merge_cycle

end H153488
