import Cycle

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: the second kind of change, with exact times

A digit whose run `r` is odd is used up in front of a W2.  It stalls there until the run `c` behind it is used up too.  Then both
digits are gone, the next digit is as before or has two pairs of words more, and the row of digits has taken about `8r + 6c` carries more
than it would have without the two digits (`Sys.stall`, `stall_cycle`).  The digits in front must outlast the stall; the case where the
digit right in front of the stalled one is used up first is not covered.  Kernel only. -/

namespace H153488

set_option linter.unusedSimpArgs false

open TM Dig Top Res

/-- `n` carries lead from `a` to `z`; `b` carries have come before, which decides which of them take words from the right. -/
def Go : Nat → Nat → List Dig × Top → List Dig × Top → Prop
  | _, 0, a, z => a = z
  | b, n + 1, a, z => ∃ w : List Dig × Top, carry a.1 a.2 = ok w.1 w.2 (fl b) ∧ Go (b + 1) n w z

theorem Go.trans {b n m : Nat} {a z w : List Dig × Top} (h : Go b n a z) (g : Go (b + n) m z w) : Go b (n + m) a w := by
  induction n generalizing b a with
  | zero => cases h; rw [Nat.zero_add]; exact g
  | succ n ih =>
    obtain ⟨x, h1, h2⟩ := h
    rw [show n + 1 + m = n + m + 1 by omega]
    exact ⟨x, h1, ih h2 (by rw [show b + 1 + n = b + (n + 1) by omega]; exact g)⟩

theorem Go.of {b n : Nat} {x : Nat → List Dig × Top}
    (h : ∀ i, i < n → carry (x i).1 (x i).2 = ok (x (i + 1)).1 (x (i + 1)).2 (fl (b + i))) : Go b n (x 0) (x n) := by
  induction n generalizing b x with
  | zero => exact Eq.refl _
  | succ n ih =>
    refine ⟨x 1, h 0 (by omega), ih (x := fun i => x (i + 1)) fun i hi => ?_⟩
    rw [show b + 1 + i = b + (i + 1) by omega]; exact h (i + 1) (by omega)

theorem Go.fn {b n : Nat} {a z : List Dig × Top} (h : Go b n a z) :
    ∃ x : Nat → List Dig × Top, x 0 = a ∧ x n = z ∧ ∀ i, i < n → carry (x i).1 (x i).2 = ok (x (i + 1)).1 (x (i + 1)).2 (fl (b + i)) := by
  induction n generalizing b a with
  | zero => cases h; exact ⟨fun _ => _, rfl, rfl, nofun⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ := h
    obtain ⟨x, h0, hn, hx⟩ := ih h2
    refine ⟨fun i => match i with | 0 => a | i + 1 => x i, rfl, hn, fun i hi => ?_⟩
    match i with
    | 0 => show carry a.1 a.2 = ok (x 0).1 (x 0).2 _; rw [h0]; exact h1
    | i + 1 =>
      show carry (x i).1 (x i).2 = ok (x (i + 1)).1 (x (i + 1)).2 _
      rw [show b + (i + 1) = b + 1 + i by omega]; exact hx i (by omega)

theorem fl_odd {b : Nat} (h : b % 2 = 1) : fl b = false := decide_eq_false (by omega)
theorem fl_even {b : Nat} (h : b % 2 = 0) (h2 : 2 ≤ b) : fl b = true := decide_eq_true ⟨h2, h⟩

/-- The rest of a row, reached at another count of the same parity. -/
theorem Sys.go {m p : Nat} {x : Nat → List Dig × Top} {l : List Dig} {t : Top} (h : Sys m x p l t) {a b n : Nat} (hn : a + n = m)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (e : a % 2 = b % 2) : Go b n (x a) (x m) := by
  subst hn
  refine Go.of (x := fun i => x (a + i)) fun i hi => ?_
  have : fl (a + i) = fl (b + i) := decide_eq_decide.2 (by omega)
  rw [← this]; exact h.step (a + i) (by omega)

/-- The stall itself. -/
theorem stall_go (e b : Nat) (l : List Dig) (t : Top) (h : b % 2 = 1) (h2 : 2 ≤ b) :
    Go b (6 * e) (w0 1 :: w1 e :: l, t) (w0 1 :: w1 0 :: l, t) := by
  induction e generalizing b with
  | zero => exact Eq.refl _
  | succ e ih =>
    rw [show 6 * (e + 1) = 6 + 6 * e by omega]
    refine Go.trans (z := (w0 1 :: w1 e :: l, t)) ?_ (ih (b + 6) (by omega) (by omega))
    refine ⟨(w1 1 :: w1 (e + 1) :: l, t), ?_, (w2 0 :: w1 (e + 1) :: l, t), ?_, (w3 0 :: w1 (e + 1) :: l, t), ?_, (w0 0 :: w2 e :: l, t), ?_,
      (w1 0 :: w2 e :: l, t), ?_, (w0 1 :: w1 e :: l, t), ?_, Eq.refl _⟩
    all_goals first
      | (rw [fl_odd (by omega)]; simp [carry, pass3]; done)
      | (rw [fl_even (by omega) (by omega)]; simp [carry, pass3])

/-- What is left when both digits are used up, by the phase of the digit behind: `i` carries of that digit take `n` carries. -/
theorem stall_end {b h c n i g : Nat} {w : Nat → List Dig × Top} (hb : b % 2 = 1) (h2 : 2 ≤ b) (hh : 2 ≤ h)
    (hc : tr (pas (h + i)) + 2 ≤ c)
    (hw : ∀ d, d < pas (h + i) → carry (w d).1 (w d).2 = ok (w (d + 1)).1 (w (d + 1)).2 (fl d))
    (hk : (h % 4 = 1 ∧ n = 6 ∧ i = 0 ∧ g = 2) ∨ (h % 4 = 2 ∧ n = 6 ∧ i = 3 ∧ g = 2) ∨ (h % 4 = 3 ∧ n = 20 ∧ i = 2 ∧ g = 0) ∨
      (h % 4 = 0 ∧ n = 16 ∧ i = 1 ∧ g = 0)) :
    Go b n (w0 1 :: w1 0 :: (front c w h).1, (front c w h).2) (front (c + g) w (h + i)) := by
  rcases hk with ⟨h4, rfl, rfl, rfl⟩ | ⟨h4, rfl, rfl, rfl⟩ | ⟨h4, rfl, rfl, rfl⟩ | ⟨h4, rfl, rfl, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, h = 4 * k + 5 := ⟨h / 4 - 1, by omega⟩
    change tr (pas (4 * k + 5)) + 2 ≤ c at hc
    change Go _ _ _ (front (c + 2) w (4 * k + 5))
    unfold front; rw [Dz_five, Dz_five]
    generalize w (pas (4 * k + 5)) = v
    obtain ⟨a, ha⟩ : ∃ a, c - tr (pas (4 * k + 5)) = a := ⟨_, rfl⟩
    rw [ha, show c + 2 - tr (pas (4 * k + 5)) = a + 2 by omega]
    refine ⟨(w1 1 :: w1 0 :: w0 a :: v.1, v.2), ?_, (w2 0 :: w1 0 :: w0 a :: v.1, v.2), ?_, (w3 0 :: w1 0 :: w0 a :: v.1, v.2), ?_,
      (w0 0 :: w0 (a + 1) :: v.1, v.2), ?_, (w1 0 :: w0 (a + 1) :: v.1, v.2), ?_, (w0 (a + 2) :: v.1, v.2), ?_, Eq.refl _⟩
    all_goals first
      | (rw [fl_odd (by omega)]; simp [carry, pass3]; done)
      | (rw [fl_even (by omega) (by omega)]; simp [carry, pass3])
  · obtain ⟨k, rfl⟩ : ∃ k, h = 4 * k + 2 := ⟨h / 4, by omega⟩
    have p1 : pas (4 * k + 2) = k + 1 := by rw [pas_eq (by omega)]; omega
    have p2 : pas (4 * k + 2 + 3) = k + 1 + 1 := by rw [pas_eq (by omega)]; omega
    rw [p2] at hc hw
    have g := hw (k + 1) (by omega)
    have T := tr_succ (k + 1)
    unfold front
    rw [p1, p2, show Dz (4 * k + 2) (c - tr (k + 1)) = w1 (c - tr (k + 1)) by
      show D ((4 * k + 1) % 4) _ = _; rw [show (4 * k + 1) % 4 = 1 by omega]; rfl, show 4 * k + 2 + 3 = 4 * k + 5 from rfl, Dz_five]
    generalize w (k + 1 + 1) = v at g ⊢
    generalize w (k + 1) = y at g ⊢
    obtain ⟨a, ha⟩ : ∃ a, c - tr (k + 1 + 1) = a := ⟨_, rfl⟩
    rw [show c + 2 - tr (k + 1 + 1) = a + 2 by omega]
    refine ⟨(w1 1 :: w1 0 :: w1 (c - tr (k + 1)) :: y.1, y.2), ?_, (w2 0 :: w1 0 :: w1 (c - tr (k + 1)) :: y.1, y.2), ?_,
      (w3 0 :: w1 0 :: w1 (c - tr (k + 1)) :: y.1, y.2), ?_,
      (w0 0 :: w0 (a + 1) :: v.1, v.2), ?_, (w1 0 :: w0 (a + 1) :: v.1, v.2), ?_, (w0 (a + 2) :: v.1, v.2), ?_, Eq.refl _⟩
    rotate_left 3
    · rw [fl_even (by omega) (by omega)]; simp only [carry]; rw [g]
      cases e : fl (k + 1) <;> rw [e] at T <;> simp only [Bool.false_eq_true, ite_true, ite_false] at T <;> simp only [pass3]
      · rw [show c - tr (k + 1) = a by omega]
      · rw [show c - tr (k + 1) = a + 1 by omega]
    all_goals first
      | (rw [fl_odd (by omega)]; simp [carry, pass3]; done)
      | (rw [fl_even (by omega) (by omega)]; simp [carry, pass3])
  · obtain ⟨k, rfl⟩ : ∃ k, h = 4 * k + 3 := ⟨h / 4, by omega⟩
    have p1 : pas (4 * k + 3) = k + 1 := by rw [pas_eq (by omega)]; omega
    have p2 : pas (4 * k + 3 + 2) = k + 1 + 1 := by rw [pas_eq (by omega)]; omega
    rw [p2] at hc hw
    have g := hw (k + 1) (by omega)
    have T := tr_succ (k + 1)
    have T' : tr (k + 1) ≤ tr (k + 1 + 1) := by omega
    obtain ⟨j, hj⟩ : ∃ j, c - tr (k + 1) - 1 = j + 1 := ⟨c - tr (k + 1) - 2, by
      cases e : fl (k + 1) <;> rw [e] at T <;> simp only [Bool.false_eq_true, ite_true, ite_false] at T <;> omega⟩
    obtain ⟨a, ha⟩ : ∃ a, c - tr (k + 1 + 1) = a + 1 := ⟨c - tr (k + 1 + 1) - 1, by omega⟩
    change Go _ _ _ (front c w (4 * k + 5))
    change pas (4 * k + 5) = _ at p2
    unfold front
    rw [p1, p2, show Dz (4 * k + 3) (c - tr (k + 1)) = w2 (j + 1) by
      show D ((4 * k + 2) % 4) _ = _; rw [show (4 * k + 2) % 4 = 2 by omega, ← hj]; rfl, Dz_five, ha]
    generalize w (k + 1 + 1) = v at g ⊢
    generalize w (k + 1) = y at g ⊢
    refine ⟨(w1 1 :: w1 0 :: w2 (j + 1) :: y.1, y.2), ?_,
      (w2 0 :: w1 0 :: w2 (j + 1) :: y.1, y.2), ?_,
      (w3 0 :: w1 0 :: w2 (j + 1) :: y.1, y.2), ?_,
      (w0 0 :: w0 1 :: w1 (j + 1) :: y.1, y.2), ?_,
      (w1 0 :: w0 1 :: w1 (j + 1) :: y.1, y.2), ?_,
      (w0 2 :: w1 (j + 1) :: y.1, y.2), ?_,
      (w1 2 :: w1 (j + 1) :: y.1, y.2), ?_,
      (w2 1 :: w1 (j + 1) :: y.1, y.2), ?_,
      (w3 1 :: w1 (j + 1) :: y.1, y.2), ?_,
      (w0 1 :: w2 j :: y.1, y.2), ?_,
      (w1 1 :: w2 j :: y.1, y.2), ?_,
      (w2 0 :: w2 j :: y.1, y.2), ?_,
      (w3 0 :: w2 j :: y.1, y.2), ?_,
      (w0 1 :: w3 j :: y.1, y.2), ?_,
      (w1 1 :: w3 j :: y.1, y.2), ?_,
      (w2 0 :: w3 j :: y.1, y.2), ?_,
      (w3 0 :: w3 j :: y.1, y.2), ?_,
      (w0 0 :: w0 a :: v.1, v.2), ?_,
      (w1 0 :: w0 a :: v.1, v.2), ?_,
      (w0 (a + 1) :: v.1, v.2), ?_, Eq.refl _⟩
    rotate_left 17
    · rw [fl_even (by omega) (by omega)]; simp only [carry]; rw [g]
      cases e : fl (k + 1) <;> rw [e] at T <;> simp only [Bool.false_eq_true, ite_true, ite_false] at T <;> simp only [pass3]
      · rw [show a = j + 1 by omega]
      · rw [show a = j by omega]
    all_goals first
      | (rw [fl_odd (by omega)]; simp [carry, pass3]; done)
      | (rw [fl_even (by omega) (by omega)]; simp [carry, pass3])
  · obtain ⟨k, rfl⟩ : ∃ k, h = 4 * k + 4 := ⟨h / 4 - 1, by omega⟩
    have p1 : pas (4 * k + 4) = k + 1 := by rw [pas_eq (by omega)]; omega
    have p2 : pas (4 * k + 4 + 1) = k + 1 + 1 := by rw [pas_eq (by omega)]; omega
    rw [p2] at hc hw
    have g := hw (k + 1) (by omega)
    have T := tr_succ (k + 1)
    have T' : tr (k + 1) ≤ tr (k + 1 + 1) := by omega
    obtain ⟨j, hj⟩ : ∃ j, c - tr (k + 1) - 1 = j + 1 := ⟨c - tr (k + 1) - 2, by
      cases e : fl (k + 1) <;> rw [e] at T <;> simp only [Bool.false_eq_true, ite_true, ite_false] at T <;> omega⟩
    obtain ⟨a, ha⟩ : ∃ a, c - tr (k + 1 + 1) = a + 1 := ⟨c - tr (k + 1 + 1) - 1, by omega⟩
    change Go _ _ _ (front c w (4 * k + 5))
    change pas (4 * k + 5) = _ at p2
    unfold front
    rw [p1, p2, show Dz (4 * k + 4) (c - tr (k + 1)) = w3 (j + 1) by
      rw [Dz_four, hj], Dz_five, ha]
    generalize w (k + 1 + 1) = v at g ⊢
    generalize w (k + 1) = y at g ⊢
    refine ⟨(w1 1 :: w1 0 :: w3 (j + 1) :: y.1, y.2), ?_,
      (w2 0 :: w1 0 :: w3 (j + 1) :: y.1, y.2), ?_,
      (w3 0 :: w1 0 :: w3 (j + 1) :: y.1, y.2), ?_,
      (w0 0 :: w0 0 :: w2 j :: y.1, y.2), ?_,
      (w1 0 :: w0 0 :: w2 j :: y.1, y.2), ?_,
      (w0 1 :: w2 j :: y.1, y.2), ?_,
      (w1 1 :: w2 j :: y.1, y.2), ?_,
      (w2 0 :: w2 j :: y.1, y.2), ?_,
      (w3 0 :: w2 j :: y.1, y.2), ?_,
      (w0 1 :: w3 j :: y.1, y.2), ?_,
      (w1 1 :: w3 j :: y.1, y.2), ?_,
      (w2 0 :: w3 j :: y.1, y.2), ?_,
      (w3 0 :: w3 j :: y.1, y.2), ?_,
      (w0 0 :: w0 a :: v.1, v.2), ?_,
      (w1 0 :: w0 a :: v.1, v.2), ?_,
      (w0 (a + 1) :: v.1, v.2), ?_, Eq.refl _⟩
    rotate_left 13
    · rw [fl_even (by omega) (by omega)]; simp only [carry]; rw [g]
      cases e : fl (k + 1) <;> rw [e] at T <;> simp only [Bool.false_eq_true, ite_true, ite_false] at T <;> simp only [pass3]
      · rw [show a = j + 1 by omega]
      · rw [show a = j by omega]
    all_goals first
      | (rw [fl_odd (by omega)]; simp [carry, pass3]; done)
      | (rw [fl_even (by omega) (by omega)]; simp [carry, pass3])

/-- **The second kind of change.**  The odd run `r` is used up in front of a W2; the digit stalls and uses up the run `c` as well.
Both digits disappear.  `h = (r + 1) / 2` is the count of the digit with run `c` that has got through to the digit with run `d`; what
that digit gains (`g`) and how long the end of the stall takes (`n`, `i`) depends on `h` modulo 4 only. -/
theorem Sys.stall {m p : Nat} {w : Nat → List Dig × Top} {l : List Dig} {t : Top} (S : Sys m w p l t) {r c d h e n i g : Nat}
    (hr : r + 1 = 2 * h) (h2 : 2 ≤ h) (hm : h + i ≤ 4 * m) (hc : c = tr h + 1 + e) (hd : m / 2 + 1 ≤ d)
    (hk : (h % 4 = 1 ∧ n = 6 ∧ i = 0 ∧ g = 2) ∨ (h % 4 = 2 ∧ n = 6 ∧ i = 3 ∧ g = 2) ∨ (h % 4 = 3 ∧ n = 20 ∧ i = 2 ∧ g = 0) ∨
      (h % 4 = 0 ∧ n = 16 ∧ i = 1 ∧ g = 0)) :
    ∃ x, Sys (8 * r + 3 + 6 * e + n + (4 * m - (h + i))) x (d + g - m / 2) (U p :: l) t ∧
      x 0 = (U r :: U c :: U d :: (w 0).1, (w 0).2) := by
  have ev := S.even; have fo := S.four
  have Y := S.cons (ρ := d) (by omega)
  have Y' := S.cons (ρ := d + g) (by omega)
  -- until the run is used up
  have A : Go 0 (8 * r + 1) (front r (front c (front d w)) 0) (front r (front c (front d w)) (8 * r + 1)) := by
    refine Go.of fun b hb => ?_
    rw [Nat.zero_add]
    refine front_step (Or.inl ?_) fun a _ ha => front_step (Or.inl ?_) fun a' _ ha' => Y.step a' ?_
    · unfold tr pas; split <;> omega
    · have : a ≤ 2 * r := by unfold pas at ha; split at ha <;> omega
      have : pas a ≤ h := by unfold pas; split <;> omega
      have := tr_mono this; omega
    · have : a ≤ 2 * r := by unfold pas at ha; split at ha <;> omega
      unfold pas at ha'; split at ha' <;> omega
  have q1 : pas (8 * r + 1) = 2 * r + 1 := by rw [pas_eq (by omega)]; omega
  have q2 : pas (2 * r + 1) = h := by rw [pas_eq (by omega)]; omega
  have A' : front r (front c (front d w)) (8 * r + 1) = (w0 0 :: w2 e :: (front d w h).1, (front d w h).2) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 3 := ⟨(r - 3) / 2, by omega⟩
    show (Dz (8 * (2 * k + 3) + 1) (2 * k + 3 - tr (pas (8 * (2 * k + 3) + 1))) ::
      Dz (pas (8 * (2 * k + 3) + 1)) (c - tr (pas (pas (8 * (2 * k + 3) + 1)))) :: (front d w (pas (pas (8 * (2 * k + 3) + 1)))).1, _) = _
    rw [q1, q2, show 8 * (2 * k + 3) + 1 = 4 * (4 * k + 5) + 5 by omega, Dz_five,
      show 2 * k + 3 - tr (2 * (2 * k + 3) + 1) = 0 by unfold tr; omega, show c - tr h = e + 1 by omega]
    have : Dz (2 * (2 * k + 3) + 1) (e + 1) = w2 e := by
      show D ((2 * (2 * k + 3) - 1 + 1) % 4) (e + 1) = _; rw [show (2 * (2 * k + 3) - 1 + 1) % 4 = 2 by omega]; rfl
    rw [this]
    show (_, (front d w (pas (2 * (2 * k + 3) + 1))).2) = _
    rw [q2]
  have B : Go (0 + (8 * r + 1)) 2 (w0 0 :: w2 e :: (front d w h).1, (front d w h).2)
      (w0 1 :: w1 e :: (front d w h).1, (front d w h).2) := by
    refine ⟨(w1 0 :: w2 e :: (front d w h).1, (front d w h).2), ?_, (w0 1 :: w1 e :: (front d w h).1, (front d w h).2), ?_, Eq.refl _⟩
    · rw [fl_odd (by omega)]; simp [carry]
    · rw [fl_even (by omega) (by omega)]; simp [carry]
  have pi : pas (h + i) ≤ m := by rw [pas_eq (by omega)]; omega
  have E := stall_end (b := 8 * r + 3 + 6 * e) (h := h) (c := d) (n := n) (i := i) (g := g) (w := w) (by omega) (by omega) h2
    (by have := tr_mono pi; unfold tr at this ⊢; omega) (fun a ha => S.step a (by omega)) hk
  have F := Y'.go (a := h + i) (b := 8 * r + 3 + 6 * e + n) (n := 4 * m - (h + i)) (by omega) (by omega) (by omega) (by omega)
  rw [A'] at A
  have G := (((A.trans B).trans (stall_go e _ _ _ (by omega) (by omega))).trans
    (by rw [show 0 + (8 * r + 1 + 2 + 6 * e) = 8 * r + 3 + 6 * e by omega]; exact E)).trans
    (by rw [show 0 + (8 * r + 1 + 2 + 6 * e + n) = 8 * r + 3 + 6 * e + n by omega]; exact F)
  obtain ⟨x, x0, xm, hx⟩ := G.fn
  rw [show 8 * r + 1 + 2 + 6 * e + n + (4 * m - (h + i)) = 8 * r + 3 + 6 * e + n + (4 * m - (h + i)) by omega] at xm hx
  refine ⟨x, ⟨fun b hb => ?_, ?_, by omega, by omega⟩, ?_⟩
  · have := hx b hb; rwa [Nat.zero_add] at this
  · rw [xm]; exact Y'.over
  · rw [x0]; rfl

/-- **The second kind of change, on the whole tape.**  The runs `r` (odd, at least 3) and `c` are used up before the next overflow;
every other run lasts.  Both digits are gone at the next overflow, and the digits `ρs` in front have lost what they would lose in
front of a row that takes `N` carries. -/
theorem stall_cycle (Z r c d h e n i g : Nat) (ρs σs : List Nat) (m N M : Nat) (hm : m = 4 * 4 ^ σs.length)
    (hN : N = 8 * r + 3 + 6 * e + n + (4 * m - (h + i))) (hM : M = N * 4 ^ ρs.length)
    (hr : r + 1 = 2 * h) (h2 : 2 ≤ h) (hh : h + i ≤ 4 * m) (hc : c = tr h + 1 + e) (hd : m / 2 + 1 ≤ d) (hσ : Long 4 σs)
    (hk : (h % 4 = 1 ∧ n = 6 ∧ i = 0 ∧ g = 2) ∨ (h % 4 = 2 ∧ n = 6 ∧ i = 3 ∧ g = 2) ∨ (h % 4 = 3 ∧ n = 20 ∧ i = 2 ∧ g = 0) ∨
      (h % 4 = 0 ∧ n = 16 ∧ i = 1 ∧ g = 0)) (hρ : Long N ρs) (hZ : M / 2 ≤ Z + 1) :
    iter (4 * M + 1) (After Z (ρs ++ r :: c :: d :: σs)) =
      some (After (2 * M - 1) ((Z + 1 - M / 2) :: lose N ρs ++ (d + g - m / 2) :: lose 4 σs)) := by
  subst hM
  obtain ⟨y, q, k, s, e1, v⟩ := sys_last.many σs hσ
  rw [← hm] at s
  obtain ⟨x, a, x0⟩ := s.stall hr h2 hh hc hd hk
  rw [← hN] at a
  obtain ⟨y', q', k', s', e', v'⟩ := a.many ρs hρ
  have G := s'.whole Z hZ
  rw [e', v', x0, e1, v] at G
  unfold After
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  exact G

#print axioms stall_cycle

end H153488
