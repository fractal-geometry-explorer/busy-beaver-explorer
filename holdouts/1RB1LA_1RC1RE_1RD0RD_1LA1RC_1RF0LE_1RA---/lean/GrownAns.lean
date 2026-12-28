import GrownLevels

/-!
# The tape behind answers: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## The trees of GrownMore.lean -/

/-- The level with the marker M in front of the string S is in the list G.  b: a stock stands behind S, not a digit. -/
def seen (G : List Node) (b : Bool) (M : Mark) (S : List Bool) : Bool := G.any fun N => N.K.b == b && N.K.M == M && N.K.S == S

/-- The new level of a node of the tree is in the list. -/
def Tail.deep (L : List Node) : Tail → Bool
  | .calm => true
  | .lev _ M S1 => seen L false M S1
  | .conv _ _ _ _ _ _ _ _ M S1 => seen L true M S1
  | _ => false

/-- rest: the cells between the certificate and the next digit. -/
def B.deep (L : List Node) (rest : List Bool) : B → Bool
  | .lev _ _ _ _ q _ M S1 => seen L false M (S1 ++ rest) && (q.all quiet || rest.isEmpty) && decide (takes q ≤ 300 ∧ sends q ≤ 300)
  | .run _ _ _ _ _ _ _ _ x e => e.t.deep L && decide (takes e.q ≤ 100 ∧ sends e.q ≤ 100) && x.deep L rest
  | .sep _ _ _ _ _ _ x e => e.t.deep L && decide (takes e.q ≤ 100 ∧ sends e.q ≤ 100) && x.deep L rest
  | _ => false

/-- The numbers.  C: the packets that every level answers, 4^r / 256 or less.  J: the crossings that the end of a digit lets through, after 2^E packets.  v: the largest weight in the list.  T: a digit that makes a
stock has T / 2 words or more. -/
structure Sizes (r J E v T C : Nat) : Prop where
  hJ : 6 * cross r + J + v ≤ 6 * J
  hE : J + v ≤ 6 * E
  hT : 21 * r + 20000 + 200 * (J + v) + 16 * 2 ^ E ≤ T
  hN : 256 * C + 1 ≤ 4 ^ r

theorem Sizes.fits {r J E v T C : Nat} (z : Sizes r J E v T C) {n k : Nat} (h : 3 * n + k + 2 * T ≤ 12 * C) : 3 * n + k + 8000 + 12 * J + T ≤ 12 * C := by
  have := z.hT; omega

theorem pow_up (a n : Nat) : 2 ^ (n + a) = 2 ^ a * 2 ^ n := by rw [Nat.pow_add, Nat.mul_comm]

theorem pow_room : ∀ x : Nat, 1284 * x + 75263 ≤ 2 ^ (x + 20)
  | 0 => by decide +kernel
  | x + 1 => by
    have h := pow_room x
    rw [show x + 1 + 20 = x + 20 + 1 by omega, Nat.pow_succ]
    generalize 2 ^ (x + 20) = p at *
    omega

/-- Numbers that fit, for weights up to 175. -/
theorem sizes {r C : Nat} (hN : 256 * C + 1 ≤ 4 ^ r) : Sizes r (6 * (r / 4) + 101) (r / 4 + 46) 175 (2 ^ (r / 4 + 51)) C where
  hJ := by unfold cross; omega
  hE := by omega
  hT := by
    have h1 := pow_room (r / 4)
    have h2 := Nat.pow_le_pow_right (n := 2) (by omega) (show r / 4 + 20 ≤ r / 4 + 46 by omega)
    have h3 : 2 ^ (r / 4 + 51) = 2 ^ 5 * 2 ^ (r / 4 + 46) := pow_up 5 (r / 4 + 46)
    rw [h3]; clear h3
    generalize 2 ^ (r / 4 + 46) = p at *
    generalize 2 ^ (r / 4 + 20) = p1 at *
    omega
  hN := hN

/-- **The end of every new digit lets J packets through**, and the tape behind it answers. -/
theorem stand_hands {L : List Node} (hL : Closed L) {r J E v T C : Nat} (z : Sizes r J E v T C) (hv : L.all (fun N => decide (N.K.w ≤ v)) = true) {b : Bool} {M : Mark} {S : List Bool}
    (h : seen L b M S = true) {W : Tape} (hW : ∀ w, w ≤ J + v → Stands b S W r w C) : Long C W ∧ Hands M W J C E := by
  obtain ⟨N, hN, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  have hw := of_decide_eq_true (List.all_eq_true.mp hv N hN)
  have hS := hW (J + N.K.w) (by omega)
  have := z.hE
  exact ⟨hS.long (hL N hN).1 z.hN, hands_levels hL z.hN _ N hN (Nat.le_refl _) (by omega) hS⟩

/-- The blocks are long enough, and even or odd as the certificate says.  C: the packets that every new level can hand on. -/
def B.room (T C : Nat) : B → List Nat → Prop
  | .run _ _ _ _ _ _ _ o x _, ms => T ≤ fill (ms.headD 0) ∧ ms.headD 0 % 2 = o.toNat ∧ 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C ∧ x.room T C ms.tail
  | .sep _ _ _ _ _ o x _, ms => T ≤ fill (ms.headD 0) ∧ ms.headD 0 % 2 = o.toNat ∧ 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C ∧ x.room T C ms.tail
  | _, _ => True

/-- The packets for the inner parts of the tree. -/
def B.slack : B → List Nat → Nat
  | .run _ _ _ _ _ _ _ _ x _, ms => x.slack ms.tail + 2 * (x.top ms.tail + fill (ms.headD 0) + 7000)
  | .sep _ _ _ _ _ _ x _, ms => x.slack ms.tail + 2 * (x.top ms.tail + fill (ms.headD 0) + 7000)
  | _, _ => 0

/-- As `Cnt`. -/
def Runs (M : Mark) (W X : Tape) (c k n C : Nat) (I : List Bool) : Prop := ∀ t, n + t ≤ 4 * C + 3 → ∃ Y, Trips (c + t) X (app I Y) ∧ Own M W (k + t) (n + t) Y

theorem Own.runs {M : Mark} (hM : M.ok = true) {W X Y : Tape} {q : List Op} {s s' : List Bool} (hq : exec q s = some s') {c k n C : Nat} (h0 : Trips c X (app (front q) Y)) (h : Own M W k n Y) (hC : Long C W)
    (hk : 3 ≤ k) : Runs M W X c k n C (front q) := by
  intro t ht
  obtain ⟨Y', h1, h2⟩ := own_trips hM h hC t ht hk
  exact ⟨Y', Trips.add h0 (front_trips q hq h1), h2⟩

theorem lev_own {q : List Op} {S S1 : List Bool} {k : Nat} {M : Mark} (h : (Tail.lev k M S1).ok q S = true) {A X Y Y1 : Tape} {a c C J E : Nat} (hA : Arr A X a) (h0 : Trips c X (app S Y))
    (hr : RespP q Y Y1) (hC : Long C (app S1 Y1)) (hH : Hands M (app S1 Y1) J C E) :
    (∀ r, r ≤ 4 * C + 3 → Behind A a (c + cost q) (front q) k M r) ∧ ∃ W, Long C W ∧ Hands M W J C E ∧ Runs M W X (c + cost q) (2 * k) 0 C (front q) := by
  simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hM⟩, hk⟩ := h
  have a1 := exec_flat _ _ _ h2 h1 hr
  rw [← app_app, ← app_app, app_U] at a1
  have a2 := Trips.add h0 a1
  refine ⟨fun r hr => Behind.of hA a2 ?_, _, hC, hH, Own.runs hM h2 a2 (Own.new k) hC (by omega)⟩
  obtain ⟨Z, hZ⟩ := hC
  exact ⟨C, Z, hr, hZ⟩

/-- As `close_cnt`. -/
theorem close_own {q : List Op} {S : List Bool} {T : Tail} {L : List Node} (h : T.ok q S = true) (hd : T.deep L = true) {r J E v K0 C : Nat} (z : Sizes r J E v K0 C) (hL : Closed L) (hv : L.all (fun N => decide (N.K.w ≤ v)) = true)
    {M : Mark} (hM : M.ok = true) {A X W Y : Tape} {a c k n K : Nat} (hA : Arr A X a) (h0 : Trips c X (app S Y)) (hY : Own M W k n Y) (hC : Long C W) (hH : Hands M W J C E) (hk : K0 ≤ k + 3000)
    (hq : takes q ≤ 100 ∧ sends q ≤ 100) (hR : 2 * K ≤ C) (hK : k + 3 * sends q + 3000 ≤ K) (hK2 : n + sends q + 3000 ≤ K) :
    (∀ r0, r0 ≤ 4 * C + 3 → T.behind A a c q r0) ∧ ∃ W' k' n', Long C W' ∧ Hands (T.M M) W' J C E ∧ (T.M M).ok = true ∧ 4 ≤ k' ∧ k' ≤ T.top K ∧ n' ≤ T.top K ∧
      Runs (T.M M) W' X (c + T.c q) k' n' C (T.I q) := by
  have z1 := z.hT
  have z2 := z.hJ
  cases T with
  | calm =>
    simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM hY hC q (by omega) (by omega)
    have t1 := Trips.add h0 (exec_flat _ _ _ h.2 h.1 r1)
    exact ⟨fun _ _ => trivial, W, k1, n + sends q, hC, hH, hM, by omega, by simp only [Tail.top]; omega, by simp only [Tail.top]; omega, Own.runs hM h.2 t1 b1 hC (by omega)⟩
  | lev k1 M1 S1 =>
    simp only [Tail.deep] at hd
    obtain ⟨Y1, k2, r1, b1, e1⟩ := own_respP hM hY hC q (by omega) (by omega)
    obtain ⟨l1, l2⟩ := stand_hands hL z hv hd (W := app S1 Y1) fun w hw => ⟨M, W, Y1, k2, _, J, E, rfl, hM, b1, hC, hH, by omega, by omega, by omega⟩
    obtain ⟨h1, W', h2, h3, h4⟩ := lev_own h hA h0 r1 l1 l2
    simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h1, W', 2 * k1, 0, h2, h3, h.1.2, by have := h.2; omega, Nat.le_refl _, Nat.zero_le _, h4⟩
  | conv as s D j C1 w q2 k1 M1 S1 =>
    simp only [Tail.deep] at hd
    simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4, l5, l6, l7⟩, l8⟩ := h
    obtain ⟨Y1, k2, r1, b1, e1⟩ := own_respP hM hY hC q (by omega) (by omega)
    obtain ⟨Y2, k3, r2, b2, e2⟩ := own_resp hM (b := 0) b1 hC as (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, (k3 - 4) / 3 = w + m + j := ⟨(k3 - 4) / 3 - w - j, by omega⟩
    obtain ⟨lit, A1, B, c3, w1, w3⟩ := own_stock hM b2 hC hH (w + m + j) (by omega) (by omega) (by omega) (by omega)
    have t1 := Trips.add h0 (flat_stock' l2 l1 r1 r2 c3 w1)
    have e3 : app (front q) (app C1 (rep (w + m) wL A1)) = app (front q ++ (C1 ++ Wn w)) (rep m wL A1) := by rw [← app_app, ← app_app, app_Wn, rep_add]
    rw [e3] at t1
    have l9 : (Tail.lev k1 M1 S1).ok q2 (front q ++ (C1 ++ Wn w)) = true := by simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact l8
    obtain ⟨l10, l11⟩ := stand_hands hL z hv hd (W := app S1 (rep m wL A1)) fun w hw => ⟨m, J, A1, B, rfl, w3, by omega, by omega⟩
    simp only [Tail.behind, Tail.c, Tail.I]
    rw [show c + (cost q + 1 + cost q2) = c + (cost q + 1) + cost q2 by omega]
    obtain ⟨h1, W', h2, h3, h4⟩ := lev_own l9 hA t1 (quiet_resp q2 l3 _) l10 l11
    exact ⟨h1, W', 2 * k1, 0, h2, h3, l8.1.2, by have := l8.2; omega, Nat.le_refl _, Nat.zero_le _, h4⟩
  | over => cases hd

theorem cells_run {m : Nat} {o : Bool} (hm : 3000 ≤ m) (ho : m % 2 = o.toNat) : 6 * m - 1 = 20 + (4 * fill m + 4 + zOf o) := by
  cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega

theorem cells_sep {m : Nat} {o : Bool} (hm : 3000 ≤ m) (ho : m % 2 = o.toNat) : 6 * m + 7 = 20 + (4 * (fill m + 2) + 4 + zOf o) := by
  cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega

/-- The tape of the tree b in front of Y answers, and counts on one digit. -/
def B.Sure (b : B) (ms : List Nat) (Y : Tape) (J E C : Nat) : Prop :=
  (∀ r0, r0 + b.slack ms ≤ 4 * C + 3 → b.ans ms Y r0) ∧ ∃ X W k n, Arr (b.tape ms Y) X b.a ∧ Long C W ∧ Hands b.M W J C E ∧ b.M.ok = true ∧ 4 ≤ k ∧ k ≤ b.top ms ∧ n ≤ b.top ms ∧
    Runs b.M W X b.c k n C b.I

theorem sure_lev {c : Bool} {G X : List Bool} {a k : Nat} {q : List Op} {M : Mark} {S1 rest : List Bool} {L : List Node} (h : (B.lev c G X a q k M S1).ok = true)
    (hd : (B.lev c G X a q k M S1).deep L rest = true) {r J E v K0 C : Nat} (z : Sizes r J E v K0 C) (hL : Closed L) (hv : L.all (fun N => decide (N.K.w ≤ v)) = true)
    {M0 : Mark} (hM0 : M0.ok = true) {W0 Y0 : Tape} {k0 n0 : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0) (hH : Hands M0 W0 J C E) (hk : K0 ≤ k0) (hR : 3 * n0 + k0 + 8000 + 12 * J + K0 ≤ 12 * C) {ms : List Nat} :
    (B.lev c G X a q k M S1).Sure ms (app rest Y0) J E C := by
  simp only [B.ok, B.here, Bool.and_eq_true, beq_iff_eq] at h
  simp only [B.deep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hd, hq⟩, hq1, hq2⟩ := hd
  have z1 := z.hT
  have z2 := z.hJ
  have hA := arr_turn h.1 (app rest Y0)
  obtain ⟨Y1, k1, n1, r1, b1, e1, e2⟩ : ∃ Y1 k1 n1, RespP q (app rest Y0) (app rest Y1) ∧ Own M0 W0 k1 n1 Y1 ∧ K0 ≤ k1 + 600 ∧ 3 * n1 + k1 + 6000 + 12 * J + K0 ≤ 12 * C := by
    rcases hq with hq | hq
    · exact ⟨Y0, k0, n0, quiet_resp q hq _, hY, by omega, by omega⟩
    · rw [List.isEmpty_iff] at hq; subst hq
      obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM0 hY hC q (by omega) (by omega)
      exact ⟨Y1, k1, _, r1, b1, by omega, by omega⟩
  obtain ⟨l1, l2⟩ := stand_hands hL z hv hd (W := app (S1 ++ rest) Y1) fun w hw => ⟨M0, W0, Y1, k1, n1, J, E, rfl, hM0, b1, hC, hH, by omega, by omega, by omega⟩
  rw [← app_app] at l1 l2
  obtain ⟨h1, W', h2, h3, h4⟩ := lev_own (c := 0) h.2 hA rfl r1 l1 l2
  rw [Nat.zero_add] at h1 h4
  have h5 := h.2
  simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h5
  exact ⟨fun r0 hr => ⟨⟨_, r1⟩, h1 r0 (by simp only [B.slack] at hr; omega)⟩, _, W', 2 * k, 0, hA, h2, h3, h5.1.2, by have := h5.2; omega, Nat.le_refl _, Nat.zero_le _, h4⟩

theorem sure_run {c : Bool} {G X S R1 : List Bool} {a : Nat} {p : List Op} {o : Bool} {x : B} {e : Close} {L : List Node} (h : (B.run c G X a p S R1 o x e).here = true) (d1 : e.t.deep L = true)
    (d2 : takes e.q ≤ 100 ∧ sends e.q ≤ 100) {r J E v K0 C : Nat} (z : Sizes r J E v K0 C) (hL : Closed L) (hv : L.all (fun N => decide (N.K.w ≤ v)) = true) {ms : List Nat} {Y : Tape} (f1 : K0 ≤ fill (ms.headD 0)) (f2 : ms.headD 0 % 2 = o.toNat)
    (f3 : 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C) (hx : x.Sure ms.tail Y J E C) :
    (B.run c G X a p S R1 o x e).Sure ms Y J E C := by
  simp only [B.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8, p9⟩, p10⟩ := h
  have hs := p6
  simp only [Close.small, decide_eq_true_eq] at hs
  have z1 := z.hT
  have f0 : 3000 ≤ ms.headD 0 := by unfold fill at f1; omega
  obtain ⟨ha, X1, W, k, n, i4, i1, i2, i3, j1, j2, j3, i5⟩ := hx
  rw [p8] at i4
  have hf := cells_run f0 f2
  obtain ⟨Y1, t1, b1⟩ := i5 (fill (ms.headD 0) - x.c) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at t1
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_resp i3 (b := e.b) b1 i1 e.as (by omega) (by omega)
  have v : V (app S (rep (6 * ms.headD 0 - 1) [true] (x.tape ms.tail Y))) (app e.F Y2) := by rw [hf]; exact erase_pack p4 p5 i4 t1 r2
  have hA := arr_turn h1 (rep (6 * ms.headD 0 + 7) [true] (x.tape ms.tail Y))
  have t2 := run_front (e := 8) p1 p2 p3 v
  rw [show 8 + (6 * ms.headD 0 - 1) = 6 * ms.headD 0 + 7 by omega] at t2
  obtain ⟨g1, W', k', n', g2, g3, g4, g5, g6, g7, g8⟩ := close_own (K := x.top ms.tail + fill (ms.headD 0) + 7000) p7 d1 z hL hv i3 hA t2 b2 i1 i2 (by omega) d2 f3 (by omega) (by omega)
  refine ⟨fun r0 hr => ⟨ha _ ?_, g1 r0 (by omega)⟩, _, W', k', n', hA, g2, g3, g4, g5, g6, g7, g8⟩
  simp only [B.slack] at hr
  cases h : e.t <;> simp only [Tail.want] <;> omega

theorem sure_sep {c : Bool} {G R1 : List Bool} {a1 a3 : Nat} {o : Bool} {x : B} {e : Close} {L : List Node} (h : (B.sep c G a1 a3 R1 o x e).here = true) (d1 : e.t.deep L = true)
    (d2 : takes e.q ≤ 100 ∧ sends e.q ≤ 100) {r J E v K0 C : Nat} (z : Sizes r J E v K0 C) (hL : Closed L) (hv : L.all (fun N => decide (N.K.w ≤ v)) = true) {ms : List Nat} {Y : Tape} (f1 : K0 ≤ fill (ms.headD 0)) (f2 : ms.headD 0 % 2 = o.toNat)
    (f3 : 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C) (hx : x.Sure ms.tail Y J E C) :
    (B.sep c G a1 a3 R1 o x e).Sure ms Y J E C := by
  simp only [B.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨p4, p5⟩, p6⟩, p7⟩, p8, p9⟩, p10⟩ := h
  have hs := p6
  simp only [Close.small, decide_eq_true_eq] at hs
  have z1 := z.hT
  have f0 : 3000 ≤ ms.headD 0 := by unfold fill at f1; omega
  obtain ⟨ha, X1, W, k, n, i4, i1, i2, i3, j1, j2, j3, i5⟩ := hx
  rw [p8] at i4
  have hf := cells_sep f0 f2
  obtain ⟨Y1, t1, b1⟩ := i5 (fill (ms.headD 0) + 2 - x.c) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at t1
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_resp i3 (b := e.b) b1 i1 e.as (by omega) (by omega)
  have hA : Arr (app (c :: G) (rep (6 * ms.headD 0 + 7) [true] (x.tape ms.tail Y))) (app e.F Y2) (a1 + a3) := by rw [hf]; exact arr_sep p4 p5 i4 t1 r2
  obtain ⟨g1, W', k', n', g2, g3, g4, g5, g6, g7, g8⟩ := close_own (c := 0) (K := x.top ms.tail + fill (ms.headD 0) + 7000) p7 d1 z hL hv i3 hA rfl b2 i1 i2 (by omega) d2 f3 (by omega) (by omega)
  refine ⟨fun r0 hr => ⟨ha _ ?_, g1 r0 (by omega)⟩, _, W', k', n', hA, g2, g3, g4, g5, g6, g7, g8⟩
  simp only [B.slack] at hr
  cases h : e.t <;> simp only [Tail.want] <;> omega

/-- **The tape behind an erased run answers**, if a digit of k0 / 2 words stands behind the last cells of the certificate, and if the end of this digit hands J crossings on (`Hands`). -/
theorem B.sure {L : List Node} {rest : List Bool} {r J E v K0 C : Nat} (z : Sizes r J E v K0 C) (hL : Closed L) (hv : L.all (fun N => decide (N.K.w ≤ v)) = true) {M0 : Mark} (hM0 : M0.ok = true) {W0 Y0 : Tape}
    {k0 n0 : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0) (hH : Hands M0 W0 J C E) (hk : K0 ≤ k0) (hR : 3 * n0 + k0 + 8000 + 12 * J + K0 ≤ 12 * C) (b : B) :
    b.ok = true → b.deep L rest = true → ∀ (ms : List Nat), b.room K0 C ms → b.Sure ms (app rest Y0) J E C := by
  induction b with
  | lev c G X a q k M S1 => exact fun h hd ms _ => sure_lev h hd z hL hv hM0 hY hC hH hk hR
  | run c G X a p S R1 o x e ih =>
    intro h hd ms hr
    simp only [B.deep, Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [B.ok, Bool.and_eq_true] at h
    exact sure_run h.1 hd.1.1 hd.1.2 z hL hv hr.1 hr.2.1 hr.2.2.1 (ih h.2 hd.2 _ hr.2.2.2)
  | sep c G a1 a3 R1 o x e ih =>
    intro h hd ms hr
    simp only [B.deep, Bool.and_eq_true, decide_eq_true_eq] at hd
    simp only [B.ok, Bool.and_eq_true] at h
    exact sure_sep h.1 hd.1.1 hd.1.2 z hL hv hr.1 hr.2.1 hr.2.2.1 (ih h.2 hd.2 _ hr.2.2.2)
  | ask => intro _ hd; cases hd
  | hit => intro _ hd; cases hd

/-- **The whole string in front of the gap answers.**  F, the erased run of a block of n words, the tree x and the tape Y behind it: N packets come back, for every N up to 4^r / 256. -/
theorem more_sure {C : MoreC} {l : List LOp} (h : C.ok = true) (hl : slowP l C.v.C = true) (hl2 : lfars l ≤ 50) {r J E v K0 K n N : Nat} (z : Sizes r J E v K0 K) (f1 : K0 ≤ fill n) (ho : n % 2 = C.o.toNat) {ms : List Nat} {Y : Tape}
    (hK : 2 * (C.x.top ms + fill n + 7000) ≤ K) (hx : C.x.Sure ms Y J E K) (hN : 256 * N + 1 ≤ 4 ^ r) : Long N (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) := by
  simp only [MoreC.ok, MoreC.here, Turn.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, v1, v2⟩, w1, w2, w3, w4, w5⟩, -⟩ := h
  obtain ⟨-, X, W, k0, n0, i4, i1, i2, i3, j1, j2, j3, i5⟩ := hx
  rw [w4] at i4
  generalize C.v = v at *
  simp only [Turn.words, Turn.sent] at w1 w2
  have z1 := z.hT
  have z2 := z.hJ
  unfold cross at z2
  have hn : 3000 ≤ n := by unfold fill at f1; omega
  have hf := gap_cells hn ho
  obtain ⟨t, ht⟩ : ∃ t, fill n = C.x.c + t := ⟨fill n - C.x.c, by omega⟩
  obtain ⟨Y1, c1, b1⟩ := i5 t (by omega)
  obtain ⟨Y2, k2, c2, b2, e2⟩ := own_resp i3 (b := v.b) b1 i1 v.as (by omega) (by omega)
  obtain ⟨Y3, k3, c3, b3, e3⟩ := own_respP i3 b2 i1 v.prog (by omega) (by omega)
  obtain ⟨Y4, k4, c4, b4, e4⟩ := own_resp i3 (b := 0) b3 i1 v.at' (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (k4 - 4) / 3 = m + v.j := ⟨(k4 - 4) / 3 - v.j, by omega⟩
  obtain ⟨lit, A1, B, c5, d1, d3⟩ := own_stock i3 b4 i1 i2 (m + v.j) (by omega) (by omega) (by omega) (by omega)
  rw [← ht] at c1
  have a3 := erase_pack h3 v1 i4 c1 c2
  obtain ⟨f1, r3, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + zOf C.o)) [true] (C.x.tape ms Y)))
  obtain ⟨f2, r4, k3⟩ := any_stock' (P := v.plan) v2 rfl c3 c4 c5 d1
  obtain ⟨B, d3⟩ := fars_less d3 (j := lfars l + (5 * (r / 4) + 5)) (by omega)
  obtain ⟨Z, hZ⟩ := stock_answers hl d3 (m := m) (by omega) hN
  obtain ⟨f4, r6, k6⟩ := r4.trips hZ
  obtain ⟨f3, r5, k4⟩ := r3.trips (Trips.add (Trips.one ⟨_, (app_app ..).symm, a3⟩) (Trips.add k3 k6))
  rw [hf, rep_add, ← app_ones, app_app]
  have g : N ≤ 4 ^ levs v.prog * N := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have g' : 4 ^ levs v.prog * N ≤ 4 ^ levs C.p * (4 ^ levs v.prog * N) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact trips_less (Trips.add k1 k4) (by
    simp only [Turn.plan] at *
    refine Nat.le_trans (Nat.le_trans g g') (Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _))
    omega)

/-! ## For the lists of certificates -/

/-- Slow rounds, and few crossings before they start. -/
def Kind.short : Kind → Bool
  | .slow l => decide (lfars l ≤ 50)
  | _ => false

def Kind.last (K : Kind) (S : List Bool) : Bool := K.ok S && K.short

theorem Kind.last_slow {K : Kind} {S : List Bool} (h : K.last S = true) : ∃ l, K = .slow l ∧ slowP l S = true ∧ lfars l ≤ 50 := by
  simp only [Kind.last, Bool.and_eq_true] at h
  cases K with
  | slow l => exact ⟨l, rfl, h.1, of_decide_eq_true h.2⟩
  | _ => cases h.2

theorem sure_step {C : MoreC} {K : Kind} {L : List Node} {R : List Bool} (h : (C.ok && C.fine && K.ok C.v.C && C.x.never) = true) (h1 : K.short = true) (h2 : C.x.deep L R = true) :
    (C.ok && K.last C.v.C && C.x.deep L R) = true := by
  simp only [Kind.last, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1, h.1.2, h1⟩, h2⟩

end H60438

#print axioms H60438.B.sure
#print axioms H60438.more_sure
