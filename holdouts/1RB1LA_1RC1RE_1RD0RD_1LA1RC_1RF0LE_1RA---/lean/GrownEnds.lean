import GrownMore
import Shield

/-!
# What is left of a digit that has become a stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.

* `Trips_det`: a packet has only one answer.
* `Long C W`: the tape W answers C packets.  `Own M W k n Y`: a digit after n packets, W the tape behind it when it was new.
* `Ends L A`: the conversion of a digit ends at the tape L and leaves A left of the new stock.  `Hands M W J C E`: what is left of a digit in front of W lets J packets through that cross the stock.
* `any_stock'`, `flat_stock'`, `any_stock2'`: a string turns the digit behind it into a stock.
* `slow_answers`, `stock_answers`: a string whose stock has slow rounds answers 4^r / 256 packets.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## A packet has only one answer -/

theorem app_inj : ∀ (l : List Bool) {X Y : Tape}, app l X = app l Y → X = Y
  | [], _, _, h => h
  | a :: l, X, Y, h => app_inj l (by
      have h' : cons a (app l X) = cons a (app l Y) := h
      funext n; exact congrFun h' (n + 1))

theorem rep_inj (n : Nat) (l : List Bool) {X Y : Tape} (h : rep n l X = rep n l Y) : X = Y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (app_inj l h)

theorem steps_bind {c d : Config} : ∀ {a b : Nat}, steps a c = some d → steps (a + b) c = steps b d := by
  intro a b h
  cases h2 : steps b d with
  | some e => exact steps_seq trans h h2
  | none =>
    induction a generalizing c with
    | zero => rw [Nat.zero_add]; cases h; exact h2
    | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      unfold steps TM.steps at h ⊢
      split at h
      · cases h
      · exact ih h

def endR : List Bool := [true, true, false, false, true]

/-- Right of the head these cells are never seen again in state D: the machine would halt. -/
theorem end_once {X1 X2 : Tape} : ∀ {n : Nat}, steps n ⟨X1, app endR blank, .D⟩ = some ⟨X2, app endR blank, .D⟩ → X1 = X2
  | 0, h => by cases h; rfl
  | 1, h => by have := congrArg (Option.map Cfg.st) h; revert this; intro h; cases h
  | 2, h => by have := congrArg (Option.map fun c => c.r 0) h; cases this
  | 3, h => by have := congrArg (Option.map Cfg.st) h; cases this
  | 4, h => by have := congrArg (Option.map Cfg.st) h; cases this
  | 5, h => by have := congrArg (Option.map Cfg.st) h; cases this
  | 6, h => by have := congrArg (Option.map Cfg.st) h; cases this
  | n + 7, h => by cases h

theorem same_end {c : Config} {X1 X2 : Tape} {a b : Nat} (h1 : steps a c = some ⟨X1, app endR blank, .D⟩) (h2 : steps b c = some ⟨X2, app endR blank, .D⟩) : X1 = X2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [steps_bind h1] at h2; exact end_once h2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [steps_bind h2] at h1; exact (end_once h1).symm

theorem V_det {X X1 X2 : Tape} (h1 : V X X1) (h2 : V X X2) : X1 = X2 := by
  obtain ⟨_, a⟩ := h1 (app endR blank); obtain ⟨_, b⟩ := h2 (app endR blank); exact same_end a b

theorem Arr_det {A X1 X2 : Tape} {a : Nat} (h1 : Arr A X1 a) (h2 : Arr A X2 a) : X1 = X2 := by
  obtain ⟨_, x⟩ := h1 (app endR blank); obtain ⟨_, y⟩ := h2 (app endR blank); exact app_inj tailD (same_end x y)

theorem Trips_det : ∀ {t : Nat} {X Y1 Y2 : Tape}, Trips t X Y1 → Trips t X Y2 → Y1 = Y2
  | 0, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | t + 1, _, _, _, ⟨A, ⟨A1, e1, v1⟩, h1⟩, ⟨B, ⟨B1, e2, v2⟩, h2⟩ => by
    obtain rfl := app_inj uL (e1.symm.trans e2)
    obtain rfl := V_det v1 v2
    exact Trips_det h1 h2

/-- `Behind`, for the tape that really stands there. -/
theorem Behind.of {A X W : Tape} {a c k r : Nat} {I : List Bool} {M : Mark} (h1 : Arr A X a) (h2 : Trips c X (app I (rep k uL (app M.m0 W)))) (h : ∃ N Z, r ≤ 4 * N + 3 ∧ Trips N W Z) :
    Behind A a c I k M r := by
  intro X' W' h3 h4
  obtain rfl := Arr_det h1 h3
  obtain rfl := app_inj _ (rep_inj _ _ (app_inj _ (Trips_det h2 h4)))
  exact h

/-! ## A string whose stock lasts, in front of a digit -/

theorem trips_less {n : Nat} : ∀ {t : Nat} {X Y : Tape}, Trips t X Y → n ≤ t → ∃ Z, Trips n X Z := by
  intro t X Y h hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction n generalizing X with
  | zero => exact ⟨X, rfl⟩
  | succ n ih =>
    rw [show n + 1 + d = (n + d) + 1 by omega] at h
    obtain ⟨X1, w, h⟩ := h
    obtain ⟨Z, h⟩ := ih h
    exact ⟨Z, X1, w, h⟩

/-! ## A digit, and the tape W that stood behind it when its block was new -/

/-- W answers C packets. -/
def Long (C : Nat) (W : Tape) : Prop := ∃ Z, Trips C W Z

/-- n packets have come to the digit since then, so n / 4 of them have come to W.  k: as in `Has`. -/
def Own (M : Mark) (W : Tape) (k n : Nat) (Y : Tape) : Prop := ∃ u i X t, Y = rep u uL (app (M.dig i) X) ∧ i < 4 ∧ k = 2 * u + i % 2 ∧ n = 4 * t + i ∧ Trips t W X

theorem Own.new {M : Mark} {W : Tape} (u : Nat) : Own M W (2 * u) 0 (rep u uL (app M.m0 W)) := ⟨u, 0, W, 0, rfl, by omega, by omega, rfl, rfl⟩

theorem Own.has {M : Mark} {W Y Z : Tape} {k n C : Nat} (h : Own M W k n Y) (hZ : Trips C W Z) (hn : n ≤ 4 * C + 3) : Has M Z k (4 * C + 3 - n) Y := by
  obtain ⟨u, i, X, t, rfl, hi, hk, hn', ht⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d, C = t + d := ⟨C - t, by omega⟩
  obtain ⟨X1, h1, h2⟩ := Trips.split hZ
  obtain rfl := Trips_det ht h1
  exact ⟨u, i, X, d, rfl, hi, hk, by omega, h2⟩

theorem Has.own {M : Mark} {W Y Z : Tape} {k n : Nat} (h : Has M Z k (4 * (n / 4) + 3 - n) Y) (hZ : Trips (n / 4) W Z) : Own M W k n Y := by
  obtain ⟨u, i, X, N, rfl, hi, hk, hR, hX⟩ := h
  obtain rfl : N = 0 := by omega
  obtain rfl : X = Z := hX
  exact ⟨u, i, X, n / 4, rfl, hi, hk, by omega, hZ⟩

/-- What holds for `Has` after s packets holds for `Own` too. -/
theorem Own.step {M : Mark} {W Y : Tape} {k n s C : Nat} (h : Own M W k n Y) (hC : Long C W) (hn : n + s ≤ 4 * C + 3) :
    ∃ Z, Trips ((n + s) / 4) W Z ∧ Has M Z k (4 * ((n + s) / 4) + 3 - (n + s) + s) Y := by
  obtain ⟨_, hZ⟩ := hC
  obtain ⟨Z, hZ⟩ := trips_less hZ (n := (n + s) / 4) (by omega)
  refine ⟨Z, hZ, ?_⟩
  have := h.has hZ (by omega)
  rwa [show 4 * ((n + s) / 4) + 3 - n = 4 * ((n + s) / 4) + 3 - (n + s) + s by omega] at this

theorem own_trips {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C : Nat} (h : Own M W k n Y) (hC : Long C W) (t : Nat) (hn : n + t ≤ 4 * C + 3) (hk : 3 ≤ k) :
    ∃ Y', Trips t Y Y' ∧ Own M W (k + t) (n + t) Y' := by
  obtain ⟨Z, hZ, h1⟩ := h.step hC hn
  obtain ⟨Y', h2, h3⟩ := has_trips hM t h1 hk
  exact ⟨Y', h2, h3.own hZ⟩

theorem own_resp {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C b : Nat} (h : Own M W k n Y) (hC : Long C W) (as : List Nat) (hn : n + as.length ≤ 4 * C + 3) (hk : 2 * (as.sum + b) + 1 ≤ k) :
    ∃ Y' k', Resp as b Y Y' ∧ Own M W k' (n + as.length) Y' ∧ k' + 2 * (as.sum + b) = k + 3 * as.length := by
  obtain ⟨Z, hZ, h1⟩ := h.step hC hn
  obtain ⟨Y', k', h2, h3, h4⟩ := has_resp hM as h1 hk
  exact ⟨Y', k', h2, h3.own hZ, h4⟩

theorem own_respP {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C : Nat} (h : Own M W k n Y) (hC : Long C W) (p : List Op) (hn : n + sends p ≤ 4 * C + 3) (hk : 2 * takes p + 1 ≤ k) :
    ∃ Y' k', RespP p Y Y' ∧ Own M W k' (n + sends p) Y' ∧ k' + 2 * takes p = k + 3 * sends p := by
  obtain ⟨Z, hZ, h1⟩ := h.step hC hn
  obtain ⟨Y', k', h2, h3, h4⟩ := has_respP hM p h1 hk
  exact ⟨Y', k', h2, h3.own hZ, h4⟩

theorem own_conv {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C : Nat} (j : Nat) (h : Own M W (k + 3 * j) n Y) (hC : Long C W) (hn : n + j ≤ 4 * C + 3) (hk : 4 ≤ k) :
    ∃ Y', ConvT j Y Y' ∧ Own M W k (n + j) Y' := by
  obtain ⟨Z, hZ, h1⟩ := h.step hC hn
  obtain ⟨Y', h2, h3⟩ := has_conv hM j h1 hk
  exact ⟨Y', h2, h3.own hZ⟩

/-! ## The end of a conversion -/

/-- The last window of a conversion: the words and the marker L become A, left of the new stock. -/
def Ends (L A : Tape) : Prop := ∀ R, ∃ s, steps s ⟨L, app Z12 R, .D⟩ = some ⟨A, R, .D⟩

theorem ends_of {b : Nat} {as : List Nat} {lit e : List Bool} (h : runS b as lit Z12 .D = some e) {Y Y' : Tape} (hy : Resp as b Y Y') : Ends (app lit Y) (app e Y') :=
  fun R => runS_sound b as lit Z12 .D e h hy R

/-- When the digit has become a stock, two or three words and the marker are left of it, and behind them the tape W after t packets, 2^E of them or more.  This answers the last window of the conversion, and
then J packets that cross the stock. -/
def Hands (M : Mark) (W : Tape) (J C E : Nat) : Prop :=
  ∀ u i X t, i < 4 → 4 ≤ 2 * u + i % 2 → 2 * u + i % 2 ≤ 6 → 2 ^ E ≤ t → t + J + 1 ≤ C → Trips t W X → ∃ A B, Ends (rep u uL (app (M.dig i) X)) A ∧ Fars J A B

/-- If three words are left, every crossing goes on as an ordinary packet. -/
def Mark.three (M : Mark) : Bool := [0, 2].all fun i => match runS 0 [1] (U 3 ++ M.dig i) Z12 .D with | some e => passX e | none => false

/-- So only the case of two words is left. -/
theorem hands_of {M : Mark} (h : M.three = true) {W : Tape} {J C E : Nat} (hC : Long C W)
    (h2 : ∀ i X t, i < 4 → 2 ^ E ≤ t → t + J + 1 ≤ C → Trips t W X → ∃ A B, Ends (app (U 2 ++ M.dig i) X) A ∧ Fars J A B) : Hands M W J C E := by
  intro u i X t hi a1 a2 a3 a4 ht
  obtain rfl | ⟨rfl, hj⟩ : u = 2 ∨ u = 3 ∧ (i = 0 ∨ i = 2) := by omega
  · obtain ⟨A, B, h3, h4⟩ := h2 i X t hi a3 a4 ht
    exact ⟨A, B, by rwa [← app_app, app_U] at h3, h4⟩
  · have h3 := List.all_eq_true.mp h i (by rcases hj with rfl | rfl <;> simp)
    split at h3
    · rename_i e he
      obtain ⟨Z, hZ⟩ := hC
      obtain ⟨d, rfl⟩ : ∃ d, C = t + ((J + 1) + d) := ⟨C - t - J - 1, by omega⟩
      obtain ⟨X1, h4, h5⟩ := Trips.split hZ
      obtain rfl := Trips_det ht h4
      obtain ⟨X2, ⟨X3, ⟨X4, e4, v4⟩, h6⟩, -⟩ := Trips.split (a := J + 1) h5
      have h7 := ends_of he (Y := X) (Y' := X3) ⟨X3, ⟨X4, e4, v4⟩, rfl⟩
      rw [← app_app, app_U] at h7
      exact ⟨_, _, h7, fars_pass h3 h6⟩
    · cases h3

theorem fars_less {j J : Nat} {X Z : Tape} (h : Fars J X Z) (hj : j ≤ J) : ∃ Y, Fars j X Y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨Y, h, _⟩ := Fars.split h
  exact ⟨Y, h⟩

theorem fars_add : ∀ {a b : Nat} {X Y Z : Tape}, Fars a X Y → Fars b Y Z → Fars (a + b) X Z
  | 0, b, _, _, _, h1, h2 => by cases h1; rwa [Nat.zero_add]
  | a + 1, b, _, _, _, ⟨M, hw, h1⟩, h2 => by rw [Nat.succ_add]; exact ⟨M, hw, fars_add h1 h2⟩

theorem Long.less {n C : Nat} {W : Tape} (h : Long C W) (hn : n ≤ C) : Long n W := by
  obtain ⟨_, h⟩ := h; exact trips_less h hn

/-- A digit of k / 2 words becomes a stock, all but the last few words. -/
theorem own_stock {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C J E : Nat} (h : Own M W k n Y) (hC : Long C W) (hX : Hands M W J C E) (m : Nat) (h1 : 3 * m + 4 ≤ k) (h2 : k ≤ 3 * m + 6)
    (h3 : n + m + 4 * J + 4 ≤ 4 * C) (h4 : 4 * 2 ^ E + 3 ≤ n + m) : ∃ L A B, ConvT m Y L ∧ Ends L A ∧ Fars J A B := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 3 * m := ⟨k - 3 * m, by omega⟩
  obtain ⟨Y', c, u, i, X, t, rfl, hi, hk, hn, ht⟩ := own_conv hM m h hC (by omega) (by omega)
  obtain ⟨A, B, w1, w2⟩ := hX u i X t hi (by omega) (by omega) (by omega) (by omega) ht
  exact ⟨_, A, B, c, w1, w2⟩

theorem conv_ends {m : Nat} {Y L A : Tape} (h2 : ConvT m Y L) (h3 : Ends L A) (R : Tape) : ∃ s, steps s ⟨Y, app Z12 R, .D⟩ = some ⟨rep m wL A, R, .D⟩ := by
  obtain ⟨n2, s2⟩ := h2.run R
  obtain ⟨n3, s3⟩ := h3 (rep m cw R)
  obtain ⟨n4, s4⟩ := cross_cw m A R
  exact ⟨_, steps_seq trans (steps_seq trans s2 s3) s4⟩

theorem turn_ends {s F C : List Bool} {at' : List Nat} {j m : Nat} (k2 : runF at' s pk .E = some F) (k3 : isR (lrun trans 20000 0 (Wn j) F .D) C = true) {Y1 Y2 L A : Tape} (h1 : Resp at' 0 Y1 Y2)
    (h2 : ConvT (m + j) Y2 L) (h3 : Ends L A) : V (app s Y1) (app C (rep m wL A)) := by
  intro R
  obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ k2 h1 R
  obtain ⟨n2, s2⟩ := conv_ends h2 h3 (app F R)
  unfold isR at k3; split at k3
  · rename_i n' l' hr
    obtain rfl := eq_of_beq k3
    have s5 := lrun_sound trans 20000 0 _ _ _ _ hr (rep m wL A) R
    rw [app_Wn, ← rep_add, Nat.add_comm j m] at s5
    exact ⟨_, steps_seq trans (steps_seq trans s1 s2) s5⟩
  · cases k3

/-- `any_stock` with `Ends`. -/
theorem any_stock' {P : Plan} {S : List Bool} (h : P.ok S = true) {at' : List Nat} {s F C : List Bool} {j : Nat} (hc : P.fin = .turn at' s F j C) {m : Nat} {Y Y1 Y2 L A : Tape}
    (h0 : RespP P.prog Y Y1) (h1 : Resp at' 0 Y1 Y2) (h2 : ConvT (m + j) Y2 L) (h3 : Ends L A) : ∃ f, Row (levs P.prog) f ∧ Trips P.packets (app S Y) (f (app C (rep m wL A))) := by
  simp only [Plan.ok, hc, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k1, k2⟩, k3⟩ := h
  obtain ⟨f, r, t⟩ := exec_cost _ _ _ k1 h0
  obtain ⟨f2, r2, t2⟩ := r.trips (Trips.one ⟨_, (app_app _ _ _).symm, turn_ends k2 k3 h1 h2 h3⟩)
  refine ⟨f2, r2, ?_⟩
  have e1 : P.packets = cost P.prog + 4 ^ levs P.prog * 1 := by simp only [Plan.packets, hc, Nat.mul_one]
  rw [e1]; exact Trips.add t t2

/-- `flat_stock` with `Ends`. -/
theorem flat_stock' {q : List Op} {S : List Bool} {at' : List Nat} {s F C : List Bool} {j : Nat} (h : (⟨q, .turn at' s F j C⟩ : Plan).ok S = true) (h0 : levs q = 0) {m : Nat} {Y Y1 Y2 L A : Tape}
    (h1 : RespP q Y Y1) (h2 : Resp at' 0 Y1 Y2) (h3 : ConvT (m + j) Y2 L) (h4 : Ends L A) : Trips (cost q + 1) (app S Y) (app (front q) (app C (rep m wL A))) := by
  simp only [Plan.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨k1, k2⟩, k3⟩ := h
  have t := exec_flat _ _ _ k1 h0 h1
  rw [← app_app] at t
  exact Trips.add t (front_trips q k1 (Trips.one ⟨_, rfl, turn_ends k2 k3 h2 h3 h4⟩))

/-- `any_stock2` with `Ends`. -/
theorem any_stock2' {P : End2} {S : List Bool} (h : P.ok S = true) {m : Nat} {Y Y1 Y2 L A B : Tape} (h0 : RespP P.prog Y Y1) (h1 : Resp P.as 0 Y1 Y2) (h2 : ConvT (P.ks.sum + m + P.j) Y2 L)
    (h3 : Ends L A) (hB : Fars P.ks.length A B) : ∃ f, Row (levs P.prog) f ∧ Trips (cost P.prog + 4 ^ levs P.prog) (app S Y) (f (app P.C (rep (m + P.ks.length) wL B))) := by
  simp only [End2.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  have v : V (app P.s Y1) (app P.C (rep (m + P.ks.length) wL B)) := by
    intro R
    obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ k2 h1 R
    obtain ⟨n2, s2⟩ := conv_ends h2 h3 (app P.F R)
    obtain ⟨n5, s5⟩ := isA_sound k3 (rep (P.ks.sum + m) wL A) R
    rw [app_Wn, ← rep_add, Nat.add_comm P.j, ← app_app] at s5
    obtain ⟨n6, s6⟩ := bounce P.ks k4 m hB R
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s5) s6⟩
  obtain ⟨f, r, t⟩ := exec_cost _ _ _ k1 h0
  obtain ⟨f2, r2, t2⟩ := r.trips (Trips.one ⟨_, (app_app _ _ _).symm, v⟩)
  rw [Nat.mul_one] at t2
  exact ⟨f2, r2, Trips.add t t2⟩

/-! ## Slow rounds -/

/-- **A stock with slow rounds** answers 4^r / 256 packets, with 7 r + 1036 words. -/
theorem stock_answers {l : List LOp} {S : List Bool} (h : slowP l S = true) {T B : Tape} {m r N : Nat} (hB : Fars (lfars l + (5 * (r / 4) + 5)) T B) (hm : 7 * r + 1036 ≤ m) (hN : 256 * N + 1 ≤ 4 ^ r) :
    Long N (app S (rep m wL T)) := by
  unfold slowP at h
  split at h
  · rename_i S1 x e
    obtain ⟨w, v, c⟩ := x
    obtain rfl := lprog_fars l e
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain rfl := eq_of_beq h
      obtain ⟨B, h1⟩ := fars_less hB (j := lfars l + (r / 2 + 1)) (by omega)
      obtain ⟨t, f, g, r1, k1⟩ := lifeA e (r / 2 + 1) (m - 11 * (r / 2 + 1) - 1009) h1
      rw [show 11 * (r / 2 + 1) + (m - 11 * (r / 2 + 1) - 1009 + 9) + 1000 = m by omega] at k1
      have := Nat.pow_le_pow_right (n := 4) (by omega) (show r ≤ 2 * (r / 2 + 1) by omega)
      exact trips_less k1 (by omega)
    · obtain rfl := eq_of_beq h
      obtain ⟨B, h1⟩ := fars_less hB (j := lfars l + 5 * (r / 4 + 1)) (by omega)
      obtain ⟨t, f, g, r1, k1⟩ := lifeB e (r / 4 + 1) (m - 27 * (r / 4 + 1) - 1000) h1
      rw [show 27 * (r / 4 + 1) + (m - 27 * (r / 4 + 1) - 1000) + 1000 = m by omega] at k1
      have := Nat.pow_le_pow_right (n := 4) (by omega) (show r ≤ 4 * (r / 4 + 1) by omega)
      exact trips_less k1 (by omega)
  · cases h

/-- A string S, and the plan by which the digit behind it becomes a stock with slow rounds. -/
structure SlowC where
  S : List Bool
  q : List Op
  as : List Nat
  s : List Bool
  F : List Bool
  j : Nat
  C : List Bool
  l : List LOp

def SlowC.ok (A : SlowC) : Bool := (⟨A.q, .turn A.as A.s A.F A.j A.C⟩ : Plan).ok A.S && slowP A.l A.C &&
  decide (takes A.q + A.as.sum ≤ 300 ∧ sends A.q + A.as.length ≤ 300 ∧ A.j ≤ 60 ∧ lfars A.l ≤ 50)

/-- The crossings that r rounds need. -/
def cross (r : Nat) : Nat := 5 * (r / 4) + 55

/-- **Such a string answers.**  k / 2: the words of the digit behind it.  4^r / 256 packets or more.  The digit gets only k / 3 + 300 packets. -/
theorem slow_answers {A : SlowC} (h : A.ok = true) {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C J E r N : Nat} (hY : Own M W k n Y) (hC : Long C W) (hX : Hands M W J C E) (hJ : cross r ≤ J)
    (hk : 5000 + 21 * r ≤ k) (hE : 16 * 2 ^ E + 2000 ≤ k) (hR : 3 * n + k + 4000 + 12 * J ≤ 12 * C) (hN : 256 * N + 1 ≤ 4 ^ r) : Long N (app A.S Y) := by
  simp only [SlowC.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  unfold cross at hJ
  obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM hY hC A.q (by omega) (by omega)
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_resp hM (b := 0) b1 hC A.as (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (k2 - 4) / 3 = m + A.j := ⟨(k2 - 4) / 3 - A.j, by omega⟩
  obtain ⟨L, A1, B, c3, w1, w3⟩ := own_stock hM b2 hC hX (m + A.j) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f, r3, t1⟩ := any_stock' h1 rfl r1 r2 c3 w1
  obtain ⟨B, w3⟩ := fars_less w3 (j := lfars A.l + (5 * (r / 4) + 5)) (by omega)
  obtain ⟨Z, t2⟩ := stock_answers h2 w3 (m := m) (by omega) hN
  obtain ⟨f3, r5, t3⟩ := r3.trips t2
  have g4 : N ≤ 4 ^ levs A.q * N := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact trips_less (Trips.add t1 t3) (by simp only at g4 ⊢; omega)

end H60438
