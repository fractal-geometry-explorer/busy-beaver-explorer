import GrownUsedCells

/-!
# A real gap where the packets use up a run of ones: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  At the gap of 3334772781347271668133484410895423 cells the string in front of the gap ends at a run of 833693195336817917033371102723849 ones.  A packet hits the run but does not erase it.
Six packets take seven words `10` from it, so after about 43% of the gap nothing is left of the run.  Then the string behind the run turns the next block, of 3 * 10^31 words, into a stock.

* `one_used`: the packets until the run is used up.
* `slow_at`: `slow_answers` (GrownEnds.lean) for a digit whose words and packets are known exactly.  Then only one digit can stand left of the new stock, and only its crossings have to be answered (`HandsAt`).
* `link`: the same from one digit to the next.  Four digits are enough here; the last one takes 124 crossings alone, and the 59 rounds of the new stock need 125 together.
* `second_word`: behind the seventh digit stand copies of an inert word, then copies of a word of 16 cells.  Five packets take two of these and send one packet on.
* `used_gap`: all packets of the gap come back, and nothing is assumed about the tape further left than the 46 digits behind these words.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## Digits that are known exactly -/

/-- `Hands` for one state of the digit only: k and n as in `Own`. -/
def HandsAt (M : Mark) (W : Tape) (k n J C : Nat) : Prop :=
  ∀ u i X t, i < 4 → 2 * u + i % 2 = k → 4 * t + i = n → t + J + 1 ≤ C → Trips t W X → ∃ A B, Ends (rep u uL (app (M.dig i) X)) A ∧ Fars J A B

theorem own_stock_at {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C J m : Nat} (h : Own M W (k + 3 * m) n Y) (hC : Long C W) (hk : 4 ≤ k) (hX : HandsAt M W k (n + m) J C)
    (hn : n + m + 4 * J + 4 ≤ 4 * C) : ∃ L A B, ConvT m Y L ∧ Ends L A ∧ Fars J A B := by
  obtain ⟨Y', c, u, i, X, t, rfl, hi, hk, hn, ht⟩ := own_conv hM m h hC (by omega) hk
  obtain ⟨A, B, w1, w2⟩ := hX u i X t hi (by omega) (by omega) (by omega) ht
  exact ⟨_, A, B, c, w1, w2⟩

/-- `slow_answers` for a digit that is known exactly: m words become the stock. -/
theorem slow_at {A : SlowC} (h : A.ok = true) {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n k' m C r N : Nat} (hY : Own M W k n Y) (hC : Long C W)
    (e : k + 3 * (sends A.q + A.as.length) = k' + 3 * m + 2 * (takes A.q + A.as.sum)) (hk : 4 ≤ k') (hX : HandsAt M W k' (n + sends A.q + A.as.length + m) (cross r) C)
    (hm : 7 * r + 2000 ≤ m) (hn : n + sends A.q + A.as.length + m + 4 * cross r + 4 ≤ 4 * C) (hN : 256 * N + 1 ≤ 4 ^ r) : Long N (app A.S Y) := by
  simp only [SlowC.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM hY hC A.q (by omega) (by omega)
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_resp hM (b := 0) b1 hC A.as (by omega) (by omega)
  obtain ⟨m, rfl⟩ : ∃ x, m = x + A.j := ⟨m - A.j, by omega⟩
  obtain rfl : k2 = k' + 3 * (m + A.j) := by omega
  obtain ⟨L, A1, B, c3, w1, w3⟩ := own_stock_at hM b2 hC hk hX hn
  obtain ⟨f, r3, t1⟩ := any_stock' h1 rfl r1 r2 c3 w1
  obtain ⟨B, w3⟩ := fars_less w3 (j := lfars A.l + (5 * (r / 4) + 5)) (by unfold cross; omega)
  obtain ⟨Z, t2⟩ := stock_answers h2 w3 (m := m) (by omega) hN
  obtain ⟨f3, r5, t3⟩ := r3.trips t2
  have g4 : N ≤ 4 ^ levs A.q * N := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact trips_less (Trips.add t1 t3) (by simp only at g4 ⊢; omega)

/-- The words that a cell takes from the next digit before this becomes a stock, and the packets that it sends. -/
def Cell.words (c : Cell) : Nat := c.as.sum + c.b + takes c.sp + match c.fin with
  | .turn _ _ q as .. => takes q + as.sum
  | .turn2 _ _ P _ => takes P.prog + P.as.sum
  | _ => 0
def Cell.asks (c : Cell) : Nat := c.as.length + sends c.sp + match c.fin with
  | .turn _ _ q as .. => sends q + as.length
  | .turn2 _ _ P _ => sends P.prog + P.as.length
  | _ => 0
def Cell.turns (c : Cell) : Bool := match c.fin with
  | .turn .. => true
  | .turn2 .. => true
  | _ => false

/-- `Cell.fars` for a digit that is known exactly. -/
theorem Cell.fars_at {c : Cell} {l : List Bool} (h : c.ok l = true) (hc : c.turns = true) {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n k' m C J : Nat} (hY : Own M W k n Y) (hC : Long C W)
    (e : k + 3 * c.asks = k' + 3 * m + 2 * c.words) (hk' : 4 ≤ k') (hH : c.red ≤ J → HandsAt M W k' (n + c.asks + m) (J + c.ex - c.red) C)
    (hk : 5000 ≤ k) (hm : 6 * J + 5000 ≤ m) (hR : n + 1500 ≤ 4 * C) (hR2 : c.red ≤ J → n + c.asks + m + 4 * (J + c.ex) + 4 ≤ 4 * C) :
    ∃ A B, Ends (app l Y) A ∧ Fars J A B := by
  simp only [Cell.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  split at h2
  rotate_left
  · cases h2
  rename_i S hS
  obtain ⟨Y1, k1, r1, b1, e1⟩ := own_resp hM (b := c.b) hY hC c.as (by omega) (by omega)
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_respP hM b1 hC c.sp (by omega) (by omega)
  have f := crs_fars _ hS r2
  suffices H : ∃ B, Fars J (app c.e Y1) B by obtain ⟨B, H⟩ := H; exact ⟨_, B, ends_of h1 r1, H⟩
  cases hf : c.fin with
  | turn p E1 q as s F j C1 K =>
    simp only [Cell.ex, Cell.red, Cell.asks, hf] at hH hR2
    simp only [Cell.asks, Cell.words, hf] at e
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := h2
    refine fars_long w1 w2 f ?_
    obtain ⟨Y3, k3, r3, b3, e3⟩ := own_respP hM b2 hC q (by omega) (by omega)
    by_cases hJ : cost c.sp + cost q + 1 ≤ J
    · obtain ⟨Y4, k4, r4, b4, e4⟩ := own_resp hM (b := 0) b3 hC as (by omega) (by omega)
      obtain ⟨m, rfl⟩ : ∃ x, m = x + j := ⟨m - j, by omega⟩
      obtain rfl : k4 = k' + 3 * (m + j) := by omega
      have hH := hH hJ
      have hR2 := hR2 hJ
      obtain ⟨L, A, B, c5, w6, w7⟩ := own_stock_at hM b4 hC hk' (by rwa [show n + c.as.length + sends c.sp + sends q + as.length + (m + j) = n + (c.as.length + sends c.sp + (sends q + as.length)) + (m + j) by omega]) (by omega)
      obtain ⟨g, r5, t1⟩ := any_stock' w3 rfl r3 r4 c5 w6
      obtain ⟨Z, t2⟩ := kind_trips w4 w5 (N := J - (cost c.sp + cost q + 1)) (m := m) (by omega) (by rwa [show K.ex + (J - (cost c.sp + cost q + 1)) = J + K.ex - (cost c.sp + cost q + 1) by omega])
      obtain ⟨g2, r6, t3⟩ := r5.trips t2
      have a1 := Nat.pow_pos (n := levs q) (show 0 < 4 by omega)
      have a2 := Nat.le_mul_of_pos_left (J - (cost c.sp + cost q + 1)) a1
      exact trips_less (Trips.add t1 t3) (by simp only [Plan.packets]; omega)
    · obtain ⟨g, -, t⟩ := exec_cost _ _ _ (exec_of w3) r3
      exact trips_less t (by omega)
  | turn2 p E1 P K =>
    simp only [Cell.ex, Cell.red, Cell.asks, hf] at hH hR2
    simp only [Cell.asks, Cell.words, hf] at e
    simp only [hf, Close2.ok, Close2.nums, Bool.and_eq_true, beq_iff_eq] at h2 h3 h4
    obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := h2
    refine fars_long w1 w2 f ?_
    obtain ⟨Y3, k3, r3, b3, e3⟩ := own_respP hM b2 hC P.prog (by omega) (by omega)
    by_cases hJ : cost c.sp + cost P.prog + 1 ≤ J
    · obtain ⟨Y4, k4, r4, b4, e4⟩ := own_resp hM (b := 0) b3 hC P.as (by omega) (by omega)
      obtain ⟨m, rfl⟩ : ∃ x, m = P.ks.sum + x + P.j := ⟨m - P.j - P.ks.sum, by omega⟩
      obtain rfl : k4 = k' + 3 * (P.ks.sum + m + P.j) := by omega
      have hH := hH hJ
      have hR2 := hR2 hJ
      obtain ⟨L, A, B, c5, w6, w7⟩ := own_stock_at hM b4 hC hk'
        (by rwa [show n + c.as.length + sends c.sp + sends P.prog + P.as.length + (P.ks.sum + m + P.j) = n + (c.as.length + sends c.sp + (sends P.prog + P.as.length)) + (P.ks.sum + m + P.j) by omega]) (by omega)
      rw [show J + (P.ks.length + K.ex) - (cost c.sp + cost P.prog + 1) = P.ks.length + (K.ex + (J - (cost c.sp + cost P.prog + 1))) by omega] at w7
      obtain ⟨B1, w8, w9⟩ := Fars.split w7
      obtain ⟨g, r5, t1⟩ := any_stock2' w3 r3 r4 c5 w6 w8
      obtain ⟨Z, t2⟩ := kind_trips w4 w5 (N := J - (cost c.sp + cost P.prog + 1)) (m := m + P.ks.length) (by omega) w9
      obtain ⟨g2, r6, t3⟩ := r5.trips t2
      have a1 := Nat.pow_pos (n := levs P.prog) (show 0 < 4 by omega)
      have a2 := Nat.le_mul_of_pos_left (J - (cost c.sp + cost P.prog + 1)) a1
      exact trips_less (Trips.add t1 t3) (by omega)
    · have w3' := w3
      simp only [End2.ok, Bool.and_eq_true, beq_iff_eq] at w3'
      obtain ⟨g, -, t⟩ := exec_cost _ _ _ w3'.1.1.1 r3
      exact trips_less t (by omega)
  | calm => simp [Cell.turns, hf] at hc
  | cross => simp [Cell.turns, hf] at hc
  | loop => simp [Cell.turns, hf] at hc

/-- **From one digit to the next.**  t0 packets have come through the first digit, and it shows i1 with two words left.  Behind it stand inert strings and the next digit, i0 with u words. -/
theorem link {c : Cell} {M1 M : Mark} {I : List (List Bool × Nat)} {i1 : Nat} (h : c.ok (U 2 ++ (M1.dig i1 ++ inkS I)) = true) (hc : c.turns = true) (hI : (I.all fun x => inkOk x.1) = true) (hM : M.ok = true)
    {W : Tape} {u i0 t0 k' m C C' J : Nat} (h1 : i1 < 4) (h0 : i0 < 4) (hC : Long C' W) (e : 2 * u + i0 % 2 + t0 + 3 * c.asks = k' + 3 * m + 2 * c.words) (hk' : 4 ≤ k')
    (hH : c.red ≤ J → HandsAt M W k' (i0 + t0 + c.asks + m) (J + c.ex - c.red) C') (hk : 5000 ≤ u) (hm : 6 * J + 5000 ≤ m) (hR : i0 + t0 + 1500 ≤ 4 * C')
    (hR2 : c.red ≤ J → i0 + t0 + c.asks + m + 4 * (J + c.ex) + 4 ≤ 4 * C') :
    HandsAt M1 (app (inkS I) (rep u uL (app (M.dig i0) W))) (4 + i1 % 2) (4 * t0 + i1) J C := by
  intro u1 i X t hi a1 a2 _ a4
  obtain rfl : i = i1 := by omega
  obtain rfl : t = t0 := by omega
  obtain rfl : u1 = 2 := by omega
  have own : Own M W (2 * u + i0 % 2) i0 (rep u uL (app (M.dig i0) W)) := ⟨u, i0, W, 0, rfl, h0, rfl, by omega, rfl⟩
  obtain ⟨Y, c1, c2⟩ := own_trips hM own hC t (by omega) (by omega)
  obtain rfl := Trips_det a4 (inkS_inert _ hI c1)
  have := Cell.fars_at h hc hM c2 hC e hk' hH (by omega) hm hR hR2
  rwa [← app_app, ← app_app, app_U] at this

/-! ## The two repeated words -/

theorem second_word_ok : exS [g0, .ink 1 usI] usK = some in1 ∧ costS [g0, .ink 1 usI] = 1 ∧ levS [g0, .ink 1 usI] = 0 ∧ evP [g0, .ink 1 usI] = sc (List.replicate 0 1) 0 := by decide +kernel

/-- Five packets take two copies of the word and send one packet to the tape Y behind it. -/
theorem second_word {j k : Nat} (hk : 40 + 2 * j ≤ k) {Y : Tape} (hY : Long j Y) : Long (5 * j) (den k usK Y) := by
  obtain ⟨Z, hY⟩ := hY
  obtain ⟨a1, a2, a3, a4⟩ := second_word_ok
  obtain ⟨c3, c4⟩ := cost1.2.2
  obtain ⟨f1, r1, t1⟩ := exS_ones a1 a4 (k := k) (by unfold kMin; omega) (Y := Y) rfl
  obtain ⟨f2, r2, t2⟩ := loop_iter loop1_ok ev1.2 j (k := k) (by unfold kMin; omega) (Y := Y) (Y' := Z) (by rwa [Nat.one_mul])
  rw [c3, c4, loopCost_zero] at t2
  obtain ⟨f3, r3, t3⟩ := r1.trips t2
  rw [a3, Nat.pow_zero, Nat.one_mul] at t3
  exact trips_less (Trips.add t1 t3) (by omega)

/-- Copies of an inert word hand every packet on. -/
theorem copies_long {I : List Bool} (hI : inkOk I = true) (n : Nat) : ∀ {C : Nat} {X : Tape}, Long C X → Long C (rep n (uL ++ I) X)
  | 0, X, _ => ⟨_, rfl⟩
  | C + 1, X, ⟨Z, Y, h1, h2⟩ => by
    obtain ⟨Z', h3⟩ := copies_long hI n (C := C) (X := Y) ⟨Z, h2⟩
    exact ⟨Z', _, W.copies hI n h1, h3⟩

/-! ## The run -/

/-- **The run is used up.**  Six packets take seven words `10`; r rounds of this, and the packets before them.  Behind the run stand the cells 010. -/
theorem one_used {C : OneC} (h : C.ok = true) {n r j N : Nat} (hn : n = C.e + (2 * (C.b + (C.T.a + r * C.T.c + j)) + 3)) {Y : Tape} (hY : Long N (app (C.T.A ++ (tens j ++ Os 6)) Y)) :
    Long (C.packets r + N) (app C.F (rep n [true] (app [false, true, false] Y))) := by
  subst hn
  obtain ⟨v, f, r1, t1⟩ := one_life h r j Y
  obtain ⟨Z, t2⟩ := hY
  rw [← app_app, ← app_app, app_tens] at t2
  obtain ⟨f2, r2, t3⟩ := r1.trips t2
  exact trips_less (Trips.add t1 t3) (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))) _)

/-! ## The tape -/

/-- Behind the seven digits: the copies of the two words, 45 digits, a last one, and any tape. -/
def usW7 (T : Tape) : Tape := rep (usIn - 1) (uL ++ usI) (den usKn usK (encG usMore (rep usLn uL (app (usLm.dig 0) T))))
def usW6 (T : Tape) : Tape := app (inkS usI6) (rep (usN7 + 1) uL (app (usM7.dig 3) (usW7 T)))
def usW5 (T : Tape) : Tape := app (inkS usI5) (rep (usN6 + 1) uL (app (usM6.dig 2) (usW6 T)))
def usW4 (T : Tape) : Tape := app (inkS usI4) (rep (usN5 + 1) uL (app (usM5.dig 3) (usW5 T)))
def usW3 (T : Tape) : Tape := app (inkS usI3) (rep (usN4 + 1) uL (app (usM4.dig 3) (usW4 T)))
def usW2 (T : Tape) : Tape := app (inkS usI2) (rep (usN3 + 1) uL (app (usM3.dig 3) (usW3 T)))
def usW1 (T : Tape) : Tape := app (inkS usI1) (rep (usN2 + 1) uL (app (usM2.dig 2) (usW2 T)))
/-- The tape behind the run, without the cells 010 and the string `usG`. -/
def usTop (T : Tape) : Tape := rep (usN1 + 1) uL (app (usM1.dig 3) (usW1 T))

theorem us_marks : usM1.ok = true ∧ usM2.ok = true ∧ usM3.ok = true ∧ usM4.ok = true ∧ usM5.ok = true ∧ usM6.ok = true ∧ usM7.ok = true := by decide +kernel

theorem us_inks : (usI1.all fun x => inkOk x.1) = true ∧ (usI2.all fun x => inkOk x.1) = true ∧ (usI3.all fun x => inkOk x.1) = true ∧ (usI4.all fun x => inkOk x.1) = true ∧ (usI5.all fun x => inkOk x.1) = true ∧
    (usI6.all fun x => inkOk x.1) = true ∧ inkOk usI = true := by decide +kernel

/-- What a digit and the inert strings in front of it let through. -/
theorem digit_long {M : Mark} (hM : M.ok = true) {I : List (List Bool × Nat)} (hI : (I.all fun x => inkOk x.1) = true) {W : Tape} {u i C C' : Nat} (hi : i < 4) (hu : 2 ≤ u) (hC : Long C' W) (h : i + C ≤ 4 * C' + 3) :
    Long C (app (inkS I) (rep u uL (app (M.dig i) W))) := by
  have own : Own M W (2 * u + i % 2) i (rep u uL (app (M.dig i) W)) := ⟨u, i, W, 0, rfl, hi, rfl, by omega, rfl⟩
  obtain ⟨Y, c1, -⟩ := own_trips hM own hC C h (by omega)
  exact ⟨_, inkS_inert _ hI c1⟩

theorem us_last : usLm.ok = true := by decide +kernel

theorem us_more : usMore.all Piece.ok = true ∧ lvs usMore = 45 := by decide +kernel

/-! ## What the digits let through -/

theorem us_long7 (T : Tape) : Long (13 * 10 ^ 27) (usW7 T) := by
  have h2 : Long 3 (rep usLn uL (app (usLm.dig 0) T)) := by
    obtain ⟨Y, h, -⟩ := own_trips us_last (C := 0) (Own.new (M := usLm) (W := T) usLn) ⟨T, rfl⟩ 3 (by omega) (by unfold usLn; omega)
    exact ⟨Y, h⟩
  have h3 : Long (26 * 10 ^ 26) (encG usMore (rep usLn uL (app (usLm.dig 0) T))) := count_long us_more.1 (h2.less (by rw [us_more.2]; decide))
  exact copies_long us_inks.2.2.2.2.2.2 _ (second_word (j := 26 * 10 ^ 26) (by unfold usKn; omega) h3)

theorem us_long6 (T : Tape) : Long (52 * 10 ^ 27) (usW6 T) := digit_long us_marks.2.2.2.2.2.2 us_inks.2.2.2.2.2.1 (by omega) (by unfold usN7; omega) (us_long7 T) (by omega)
theorem us_long5 (T : Tape) : Long (205 * 10 ^ 27) (usW5 T) := digit_long us_marks.2.2.2.2.2.1 us_inks.2.2.2.2.1 (by omega) (by unfold usN6; omega) (us_long6 T) (by omega)
theorem us_long4 (T : Tape) : Long (55 * 10 ^ 28) (usW4 T) := digit_long us_marks.2.2.2.2.1 us_inks.2.2.2.1 (by omega) (by unfold usN5; omega) (us_long5 T) (by omega)
theorem us_long3 (T : Tape) : Long (14 * 10 ^ 29) (usW3 T) := digit_long us_marks.2.2.2.1 us_inks.2.2.1 (by omega) (by unfold usN4; omega) (us_long4 T) (by omega)
theorem us_long2 (T : Tape) : Long (317 * 10 ^ 28) (usW2 T) := digit_long us_marks.2.2.1 us_inks.2.1 (by omega) (by unfold usN3; omega) (us_long3 T) (by omega)
theorem us_long1 (T : Tape) : Long (543 * 10 ^ 28) (usW1 T) := digit_long us_marks.2.1 us_inks.1 (by omega) (by unfold usN2; omega) (us_long2 T) (by omega)

/-! ## The four digits that stand left of the new stock one after the other -/

theorem usC1_ok : usC1.ok (U 2 ++ (usM1.dig 3 ++ inkS usI1)) = true ∧ usC1.turns = true ∧ usC1.words = 6 ∧ usC1.asks = 3 ∧ usC1.ex = 1 ∧ usC1.red = 7 := by decide +kernel
theorem usC2_ok : usC2.ok (U 2 ++ (usM2.dig 0 ++ inkS usI2)) = true ∧ usC2.turns = true ∧ usC2.words = 6 ∧ usC2.asks = 4 ∧ usC2.ex = 0 ∧ usC2.red = 18 := by decide +kernel
theorem usC3_ok : usC3.ok (U 2 ++ (usM3.dig 2 ++ inkS usI3)) = true ∧ usC3.turns = true ∧ usC3.words = 7 ∧ usC3.asks = 4 ∧ usC3.ex = 2 ∧ usC3.red = 11 := by decide +kernel
theorem usC4_ok : usC4.ok (U 2 ++ (usM4.dig 1 ++ inkS usI4)) = true ∧ usC4.turns = true ∧ usC4.words = 10 ∧ usC4.asks = 5 ∧ usC4.ex = 1 ∧ usC4.red = 124 := by decide +kernel

theorem us_hands4 (T : Tape) : HandsAt usM4 (usW4 T) 5 2198717043787723275355057975513 92 (55 * 10 ^ 28) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := usC4_ok
  exact link (i1 := 1) (i0 := 3) (t0 := 549679260946930818838764493878) (k' := 5) (m := 268034077718884361186140400815) h1 h2 us_inks.2.2.2.1 us_marks.2.2.2.2.1 (by omega) (by omega) (us_long5 T) (by rw [h3, h4]; decide) (by omega)
    (by rw [h6]; omega) (by decide) (by omega) (by omega) (by rw [h6]; omega)

theorem us_hands3 (T : Tape) : HandsAt usM3 (usW3 T) 4 5578459242524280767186547092158 101 (14 * 10 ^ 29) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := usC3_ok
  exact link (i1 := 2) (i0 := 3) (t0 := 1394614810631070191796636773039) (k' := 5) (m := 804102233156653083558421202467) h1 h2 us_inks.2.2.1 us_marks.2.2.2.1 (by omega) (by omega) (us_long4 T) (by rw [h3, h4]; decide) (by omega)
    (by rw [h4, h5, h6]; exact fun _ => us_hands4 T) (by decide) (by omega) (by omega) (by rw [h4, h5]; omega)

theorem us_hands2 (T : Tape) : HandsAt usM2 (usW2 T) 4 12664610172217286066045133938944 119 (317 * 10 ^ 28) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := usC2_ok
  exact link (i1 := 0) (i0 := 3) (t0 := 3166152543054321516511283484736) (k' := 4) (m := 2412306699469959250675263607415) h1 h2 us_inks.2.1 us_marks.2.2.1 (by omega) (by omega) (us_long3 T) (by rw [h3, h4]; decide) (by omega)
    (by rw [h4, h5, h6]; exact fun _ => us_hands3 T) (by decide) (by omega) (by omega) (by rw [h4, h5]; omega)

theorem us_hands1 (T : Tape) : HandsAt usM1 (usW1 T) 5 21710760295229633256077372466763 125 (543 * 10 ^ 28) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := usC1_ok
  exact link (i1 := 3) (i0 := 2) (t0 := 5427690073807408314019343116690) (k' := 4) (m := 7236920098409877752025790822249) h1 h2 us_inks.1 us_marks.2.1 (by omega) (by omega) (us_long2 T) (by rw [h3, h4]; decide) (by omega)
    (by rw [h4, h5, h6]; exact fun _ => us_hands2 T) (by decide) (by omega) (by omega) (by rw [h4, h5]; omega)

/-! ## The gap -/

theorem usQ_ok : usQ.ok = true ∧ sends usQ.q = 9 ∧ usQ.as = [1] ∧ takes usQ.q = 16 := by decide +kernel

/-- When the run is used up, the string behind it turns the first block into a stock, and this answers all packets that the gap still has. -/
theorem us_stock (T : Tape) : Long (10 ^ 33) (app usQ.S (usTop T)) := by
  obtain ⟨h1, h2, h3, h4⟩ := usQ_ok
  have own : Own usM1 (usW1 T) (2 * (usN1 + 1) + 1) 3 (usTop T) := ⟨usN1 + 1, 3, _, 0, rfl, by omega, by omega, by omega, rfl⟩
  exact slow_at (r := 59) (k' := 5) (m := 21710760295229633256077372466750) h1 us_marks.1 own (us_long1 T) (by rw [h2, h3, h4]; decide) (by omega) (by rw [h2, h3]; exact us_hands1 T) (by omega) (by rw [h2, h3]; decide) (by decide +kernel)

theorem usO_ok : usO.ok = true ∧ usQ.S = usO.T.A ++ (tens usJ ++ Os 6) ++ usG ∧ usN = usO.e + (2 * (usO.b + (usO.T.a + usR * usO.T.c + usJ)) + 3) ∧ cost usO.T.q = 6 ∧ levs usO.T.q = 0 := by decide +kernel

theorem per_flat {C : TenC} (h : levs C.q = 0) : ∀ r, C.per r = cost C.q * r
  | 0 => rfl
  | r + 1 => by rw [TenC.per, per_flat h r, h, Nat.pow_zero, Nat.one_mul, Nat.mul_succ, Nat.add_comm]

/-- **All packets of this gap come back.**  In front of the gap stand the string `usO.F`, the run of ones, the cells 010, the string `usG`, seven digits, copies of two words and 46 more digits, as in the real run.
T is the rest of the row, and nothing is assumed about it.  The gap has room for fewer packets than the theorem counts. -/
theorem used_gap (T : Tape) : Long 833693195336817917033371102723855 (app usO.F (rep usN [true] (app [false, true, false] (app usG (usTop T))))) := by
  obtain ⟨h1, h2, h3, -, -⟩ := usO_ok
  have h := us_stock T
  rw [h2, ← app_app, ← app_app] at h
  rw [app_app] at h
  exact (one_used h1 h3 h).less (Nat.le_trans (by decide) (Nat.le_add_left _ _))

theorem flat_packets {C : OneC} {a b c : Nat} (h1 : cost C.p = a) (h2 : levs C.p = 0) (h3 : cost C.T.p = b) (h4 : levs C.T.p = 0) (h5 : cost C.T.q = c) (h6 : levs C.T.q = 0) (r : Nat) :
    C.packets r = a + b + 1 + c * r := by
  unfold OneC.packets TenC.packets
  rw [per_flat h6, h1, h2, h3, h4, h5, Nat.pow_zero, Nat.one_mul, Nat.one_mul]
  omega

theorem usO_nums : cost usO.p = 0 ∧ levs usO.p = 0 ∧ cost usO.T.p = 13 ∧ levs usO.T.p = 0 := by decide +kernel

/-- The run is gone after 6 * usR packets and 14 more, about 43% of the gap. -/
theorem used_when : usO.packets usR = 14 + 6 * usR ∧ 42 * 833693195336817917033371102723855 < 100 * (14 + 6 * usR) ∧ 100 * (14 + 6 * usR) < 43 * 833693195336817917033371102723855 := by
  obtain ⟨a1, a2, a3, a4⟩ := usO_nums
  obtain ⟨-, -, -, h1, h2⟩ := usO_ok
  exact ⟨flat_packets a1 a2 a3 a4 h1 h2 usR, by unfold usR; omega, by unfold usR; omega⟩

/-- In the gap of 3334772781347271668133484410895423 cells the head comes back after each packet, up to the last three cells. -/
theorem used_steps (T R : Tape) : ∃ s f, 833693195336817917033371102723854 ≤ s ∧ steps s ⟨app tailD (app usO.F (rep usN [true] (app [false, true, false] (app usG (usTop T))))), z1 3334772781347271668133484410895423 R, .D⟩ =
    some ⟨app tailD f, z1 7 R, .D⟩ := by
  obtain ⟨Z, h⟩ := (used_gap T).less (n := 833693195336817917033371102723854) (by decide)
  obtain ⟨s, h1, h2⟩ := gap_trips h 3 R
  exact ⟨s, Z, h1, h2⟩

end H60438

#print axioms H60438.used_steps
#print axioms H60438.used_when
