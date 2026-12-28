import GrownMore
import Shield

/-!
# The tape behind answers: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---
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

/-- `slow_life` with numbers. -/
theorem slow_life' {l : List LOp} {C : List Bool} (h : slowP l C = true) : ∃ (X : List Bool) (n w v p q e : Nat), 0 < p ∧ q ≤ 27 ∧ e ≤ 5 ∧ n ≤ 1009 ∧
    ∀ (r m : Nat) {B B' : Tape}, Fars (lfars l + e * r) B B' → ∃ t f, 4 ^ (p * r) ≤ 256 * t + 1 ∧ Row (v + p * r) f ∧
      Trips t (app C (rep (q * r + m + n) wL B)) (f (app X (rep (m + w) wL B'))) := by
  unfold slowP at h
  split at h
  · rename_i S x e
    obtain ⟨w, v, c⟩ := x
    obtain rfl := lprog_fars l e
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · obtain rfl := eq_of_beq h
      refine ⟨BL 0, 1009, w + 9, v, 2, 11, 1, by omega, by omega, by omega, by omega, fun r m B B' hB => ?_⟩
      obtain ⟨t, f, g, r1, k1⟩ := lifeA e r m (by rwa [Nat.one_mul] at hB)
      refine ⟨t, f, by omega, r1, ?_⟩
      rwa [show 11 * r + (m + 9) + 1000 = 11 * r + m + 1009 by omega, Nat.add_assoc m w 9] at k1
    · obtain rfl := eq_of_beq h
      exact ⟨botB, 1000, w, v, 4, 27, 5, by omega, by omega, by omega, by omega, fun r m B B' hB => lifeB e r m hB⟩
  · cases h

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

/-- When the digit has become a stock, two or three words and the marker are left of it, and behind them the tape W after t packets.  This answers the last window of the conversion, and then J packets that cross the stock. -/
def Hands (M : Mark) (W : Tape) (J C : Nat) : Prop :=
  ∀ u i X t, i < 4 → 4 ≤ 2 * u + i % 2 → 2 * u + i % 2 ≤ 6 → 100 ≤ t → t + J + 1 ≤ C → Trips t W X →
    ∃ as b e X' B, runS b as (U u ++ M.dig i) Z12 .D = some e ∧ Resp as b X X' ∧ Fars J (app e X') B

/-- **What is assumed now**: this, if two words are left. -/
def Hands2 (M : Mark) (W : Tape) (J C : Nat) : Prop :=
  ∀ i X t, i < 4 → 100 ≤ t → t + J + 1 ≤ C → Trips t W X → ∃ as b e X' B, runS b as (U 2 ++ M.dig i) Z12 .D = some e ∧ Resp as b X X' ∧ Fars J (app e X') B

/-- If three words are left, every crossing goes on as an ordinary packet. -/
def Mark.three (M : Mark) : Bool := [0, 2].all fun i => match runS 0 [1] (U 3 ++ M.dig i) Z12 .D with | some e => passX e | none => false

theorem Hands2.all {M : Mark} (h : M.three = true) {W : Tape} {J C : Nat} (hC : Long C W) (h2 : Hands2 M W J C) : Hands M W J C := by
  intro u i X t hi a1 a2 a3 a4 ht
  obtain rfl | ⟨rfl, hj⟩ : u = 2 ∨ u = 3 ∧ (i = 0 ∨ i = 2) := by omega
  · exact h2 i X t hi a3 a4 ht
  · have h3 := List.all_eq_true.mp h i (by rcases hj with rfl | rfl <;> simp)
    split at h3
    · rename_i e he
      obtain ⟨Z, hZ⟩ := hC
      obtain ⟨d, rfl⟩ : ∃ d, C = t + ((J + 1) + d) := ⟨C - t - J - 1, by omega⟩
      obtain ⟨X1, h4, h5⟩ := Trips.split hZ
      obtain rfl := Trips_det ht h4
      obtain ⟨X2, ⟨X3, ⟨X4, e4, v4⟩, h6⟩, -⟩ := Trips.split (a := J + 1) h5
      exact ⟨[1], 0, e, X3, _, he, ⟨X3, ⟨X4, e4, v4⟩, rfl⟩, fars_pass h3 h6⟩
    · cases h3

theorem fars_less {j J : Nat} {X Z : Tape} (h : Fars J X Z) (hj : j ≤ J) : ∃ Y, Fars j X Y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨Y, h, _⟩ := Fars.split h
  exact ⟨Y, h⟩

/-- A digit of k / 2 words becomes a stock, all but the last few words. -/
theorem own_stock {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C J : Nat} (h : Own M W k n Y) (hC : Long C W) (hX : Hands M W J C) (m : Nat) (h1 : 3 * m + 4 ≤ k) (h2 : k ≤ 3 * m + 6)
    (h3 : n + m + 4 * J + 4 ≤ 4 * C) (h4 : 403 ≤ n + m) : ∃ lit X as b e X' B, ConvT m Y (app lit X) ∧ runS b as lit Z12 .D = some e ∧ Resp as b X X' ∧ Fars J (app e X') B := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 3 * m := ⟨k - 3 * m, by omega⟩
  obtain ⟨Y', c, u, i, X, t, rfl, hi, hk, hn, ht⟩ := own_conv hM m h hC (by omega) (by omega)
  obtain ⟨as, b, e, X', B, w1, w2, w3⟩ := hX u i X t hi (by omega) (by omega) (by omega) (by omega) ht
  exact ⟨U u ++ M.dig i, X, as, b, e, X', B, by rwa [← app_app, app_U], w1, w2, w3⟩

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

/-- **Such a string answers.**  k / 2: the words of the digit behind it.  r rounds of the new stock are 4^r / 256 packets or more.  The digit gets only k / 3 + 300 packets, and what is left of it 5 r + 50 crossings, however many packets come to the string. -/
theorem slow_answers {A : SlowC} (h : A.ok = true) {M : Mark} (hM : M.ok = true) {W Y : Tape} {k n C r N : Nat} (hY : Own M W k n Y) (hC : Long C W) (hX : Hands M W (5 * r + 50) C) (hk : 4000 + 81 * r ≤ k)
    (hR : 3 * n + k + 4000 + 60 * r ≤ 12 * C) (hN : 256 * N + 1 ≤ 4 ^ r) : Long N (app A.S Y) := by
  simp only [SlowC.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  obtain ⟨X, n0, w, v, p, q, g, hp, hq, hg, hn, K⟩ := slow_life' h2
  have g1 : q * r ≤ 27 * r := Nat.mul_le_mul_right _ hq
  have g2 : g * r ≤ 5 * r := Nat.mul_le_mul_right _ hg
  obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM hY hC A.q (by omega) (by omega)
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_resp hM (b := 0) b1 hC A.as (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (k2 - 4) / 3 = (q * r + m + n0) + A.j := ⟨(k2 - 4) / 3 - q * r - n0 - A.j, by omega⟩
  obtain ⟨lit, X', as2, b, e, Y4, B, c3, w1, w2, w3⟩ := own_stock hM b2 hC hX ((q * r + m + n0) + A.j) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨f, r3, t1⟩ := any_stock h1 rfl r1 r2 c3 w1 w2
  obtain ⟨B, w3⟩ := fars_less w3 (j := lfars A.l + g * r) (by omega)
  obtain ⟨t, f2, ht, r4, t2⟩ := K r m w3
  obtain ⟨f3, r5, t3⟩ := r3.trips t2
  have g3 : 4 ^ r ≤ 4 ^ (p * r) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hp)
  have g4 : t ≤ 4 ^ levs A.q * t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact trips_less (Trips.add t1 t3) (by simp only at g4 ⊢; omega)

/-- The same for a string C in front of a stock. -/
theorem stock_answers {l : List LOp} {S : List Bool} (h : slowP l S = true) (hl : lfars l ≤ 50) {T B : Tape} {m r N : Nat} (hB : Fars (5 * r + 50) T B) (hm : 27 * r + 1009 ≤ m) (hN : 256 * N + 1 ≤ 4 ^ r) :
    Long N (app S (rep m wL T)) := by
  obtain ⟨X, n0, w, v, p, q, g, hp, hq, hg, hn, K⟩ := slow_life' h
  have g1 : q * r ≤ 27 * r := Nat.mul_le_mul_right _ hq
  have g2 : g * r ≤ 5 * r := Nat.mul_le_mul_right _ hg
  obtain ⟨B, w3⟩ := fars_less hB (j := lfars l + g * r) (by omega)
  obtain ⟨t, f2, ht, r4, t2⟩ := K r (m - q * r - n0) w3
  rw [show q * r + (m - q * r - n0) + n0 = m by omega] at t2
  have g3 : 4 ^ r ≤ 4 ^ (p * r) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ hp)
  exact trips_less t2 (by omega)

/-! ## The trees of GrownMore.lean -/

/-- What stands behind the new level of one node: `str`: a string whose plan makes a stock with slow rounds; `stock`: a string that has one already. -/
inductive Below where
  | calm
  | str (A : SlowC)
  | stock (l : List LOp)

def Tail.deep : Tail → Below → Bool
  | .calm, .calm => true
  | .lev _ M S1, .str A => A.ok && A.S == S1 && M.three
  | .conv _ _ _ _ _ _ _ _ M S1, .stock l => slowP l S1 && decide (lfars l ≤ 50) && M.three
  | _, _ => false

/-- As, rest: what stands behind the levels, the first node first, and the cells between the certificate and the next digit. -/
def B.deep : B → List Below → List Bool → Bool
  | .lev _ _ _ _ q _ M S1, [.str A], rest => M.three && A.ok && A.S == S1 ++ rest && (q.all quiet || rest.isEmpty) && decide (takes q ≤ 300 ∧ sends q ≤ 300)
  | .run _ _ _ _ _ _ _ _ x e, A :: As, rest => e.t.deep A && decide (takes e.q ≤ 100 ∧ sends e.q ≤ 100) && x.deep As rest
  | .sep _ _ _ _ _ _ x e, A :: As, rest => e.t.deep A && decide (takes e.q ≤ 100 ∧ sends e.q ≤ 100) && x.deep As rest
  | _, _, _ => false

/-- `Hands` for the tape behind a new level, as in `Behind`. -/
def Meets (A : Tape) (a c : Nat) (I : List Bool) (k : Nat) (M : Mark) (J C : Nat) : Prop :=
  ∀ X W, Arr A X a → Trips c X (app I (rep k uL (app M.m0 W))) → Hands2 M W J C

def Tail.hands (A : Tape) (a c0 : Nat) (q : List Op) (J C : Nat) (T : Tail) : Prop := match T with
  | .lev k M _ => Meets A a (c0 + T.c q) (T.I q) k M J C
  | .conv _ _ _ _ _ _ _ k M _ => Meets A a (c0 + T.c q) (T.I q) k M J C
  | _ => True

/-- **The assumption that is left**, for each new level of the tree. -/
def B.hands : B → List Nat → Tape → Nat → Nat → Prop
  | b@(.lev _ _ _ a q k M _), ms, Y, J, C => Meets (b.tape ms Y) a (cost q) (front q) k M J C
  | b@(.run _ _ _ a p _ _ _ x e), ms, Y, J, C => x.hands ms.tail Y J C ∧ e.t.hands (b.tape ms Y) a (cost p + 1) e.q J C
  | b@(.sep _ _ a1 a3 _ _ x e), ms, Y, J, C => x.hands ms.tail Y J C ∧ e.t.hands (b.tape ms Y) (a1 + a3) 0 e.q J C
  | _, _, _, _, _ => True

/-- The blocks are long enough for r rounds, and even or odd as the certificate says.  C: the packets that every new level can hand on. -/
def B.room (r C : Nat) : B → List Nat → Prop
  | .run _ _ _ _ _ _ _ o x _, ms => 8000 + 81 * r ≤ fill (ms.headD 0) ∧ ms.headD 0 % 2 = o.toNat ∧ 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C ∧ x.room r C ms.tail
  | .sep _ _ _ _ _ o x _, ms => 8000 + 81 * r ≤ fill (ms.headD 0) ∧ ms.headD 0 % 2 = o.toNat ∧ 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C ∧ x.room r C ms.tail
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

theorem lev_own {q : List Op} {S S1 : List Bool} {k : Nat} {M : Mark} (h : (Tail.lev k M S1).ok q S = true) {A X Y Y1 : Tape} {a c C J : Nat} (hA : Arr A X a) (h0 : Trips c X (app S Y))
    (hr : RespP q Y Y1) (hC : Long C (app S1 Y1)) (hM3 : M.three = true) (hB : Meets A a (c + cost q) (front q) k M J C) :
    (∀ r, r ≤ 4 * C + 3 → Behind A a (c + cost q) (front q) k M r) ∧ ∃ W, Long C W ∧ Hands M W J C ∧ Runs M W X (c + cost q) (2 * k) 0 C (front q) := by
  simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, hM⟩, hk⟩ := h
  have a1 := exec_flat _ _ _ h2 h1 hr
  rw [← app_app, ← app_app, app_U] at a1
  have a2 := Trips.add h0 a1
  refine ⟨fun r hr => Behind.of hA a2 ?_, _, hC, (hB X _ hA a2).all hM3 hC, Own.runs hM h2 a2 (Own.new k) hC (by omega)⟩
  obtain ⟨Z, hZ⟩ := hC
  exact ⟨C, Z, hr, hZ⟩

/-- As `close_cnt`. -/
theorem close_own {q : List Op} {S : List Bool} {T : Tail} {L : Below} (h : T.ok q S = true) (hd : T.deep L = true) {M : Mark} (hM : M.ok = true) {A X W Y : Tape} {a c k n C K r : Nat} (hA : Arr A X a)
    (h0 : Trips c X (app S Y)) (hY : Own M W k n Y) (hC : Long C W) (hH : Hands M W (5 * r + 50) C) (hT : T.hands A a c q (5 * r + 50) C) (hk : 5000 + 81 * r ≤ k) (hq : takes q ≤ 100 ∧ sends q ≤ 100)
    (hR : 2 * K ≤ C) (hr : 81 * r ≤ K) (hK : k + 3 * sends q + 3000 ≤ K) (hK2 : n + sends q + 3000 ≤ K) (hN : 256 * C + 1 ≤ 4 ^ r) :
    (∀ r0, r0 ≤ 4 * C + 3 → T.behind A a c q r0) ∧ ∃ W' k' n', Long C W' ∧ Hands (T.M M) W' (5 * r + 50) C ∧ (T.M M).ok = true ∧ 4 ≤ k' ∧ k' ≤ T.top K ∧ n' ≤ T.top K ∧
      Runs (T.M M) W' X (c + T.c q) k' n' C (T.I q) := by
  cases T with
  | calm =>
    simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM hY hC q (by omega) (by omega)
    have t1 := Trips.add h0 (exec_flat _ _ _ h.2 h.1 r1)
    exact ⟨fun _ _ => trivial, W, k1, n + sends q, hC, hH, hM, by omega, by simp only [Tail.top]; omega, by simp only [Tail.top]; omega, Own.runs hM h.2 t1 b1 hC (by omega)⟩
  | lev k1 M1 S1 =>
    cases L with
    | str D =>
      simp only [Tail.deep, Bool.and_eq_true, beq_iff_eq] at hd
      obtain ⟨⟨hD, rfl⟩, hd3⟩ := hd
      obtain ⟨Y1, k2, r1, b1, e1⟩ := own_respP hM hY hC q (by omega) (by omega)
      have hL : Long C (app D.S Y1) := slow_answers hD hM b1 hC hH (by omega) (by omega) hN
      obtain ⟨h1, W', h2, h3, h4⟩ := lev_own h hA h0 r1 hL hd3 hT
      simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h1, W', 2 * k1, 0, h2, h3, h.1.2, by have := h.2; omega, Nat.le_refl _, Nat.zero_le _, h4⟩
    | _ => cases hd
  | conv as s D j C1 w q2 k1 M1 S1 =>
    cases L with
    | stock l =>
      simp only [Tail.deep, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4, l5, l6, l7⟩, l8⟩ := h
      obtain ⟨Y1, k2, r1, b1, e1⟩ := own_respP hM hY hC q (by omega) (by omega)
      obtain ⟨Y2, k3, r2, b2, e2⟩ := own_resp hM (b := 0) b1 hC as (by omega) (by omega)
      obtain ⟨m, hm⟩ : ∃ m, (k3 - 4) / 3 = w + m + j := ⟨(k3 - 4) / 3 - w - j, by omega⟩
      obtain ⟨lit, X', as2, b, e, Y4, B, c3, w1, w2, w3⟩ := own_stock hM b2 hC hH (w + m + j) (by omega) (by omega) (by omega) (by omega)
      have t1 := Trips.add h0 (flat_stock l2 l1 r1 r2 c3 w1 w2)
      have e3 : app (front q) (app C1 (rep (w + m) wL (app e Y4))) = app (front q ++ (C1 ++ Wn w)) (rep m wL (app e Y4)) := by rw [← app_app, ← app_app, app_Wn, rep_add]
      rw [e3] at t1
      have l9 : (Tail.lev k1 M1 S1).ok q2 (front q ++ (C1 ++ Wn w)) = true := by simp only [Tail.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact l8
      have hL : Long C (app S1 (rep m wL (app e Y4))) := stock_answers hd.1.1 hd.1.2 w3 (by omega) hN
      simp only [Tail.hands, Tail.behind, Tail.c, Tail.I] at hT ⊢
      rw [show c + (cost q + 1 + cost q2) = c + (cost q + 1) + cost q2 by omega] at hT ⊢
      obtain ⟨h1, W', h2, h3, h4⟩ := lev_own l9 hA t1 (quiet_resp q2 l3 _) hL hd.2 hT
      exact ⟨h1, W', 2 * k1, 0, h2, h3, l8.1.2, by have := l8.2; omega, Nat.le_refl _, Nat.zero_le _, h4⟩
    | _ => cases hd
  | over => cases L <;> cases hd

theorem cells_run {m : Nat} {o : Bool} (hm : 3000 ≤ m) (ho : m % 2 = o.toNat) : 6 * m - 1 = 20 + (4 * fill m + 4 + zOf o) := by
  cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega

theorem cells_sep {m : Nat} {o : Bool} (hm : 3000 ≤ m) (ho : m % 2 = o.toNat) : 6 * m + 7 = 20 + (4 * (fill m + 2) + 4 + zOf o) := by
  cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at ho <;> unfold fill zOf <;> simp <;> omega

/-- The tape of the tree b in front of Y answers, and counts on one digit. -/
def B.Sure (b : B) (ms : List Nat) (Y : Tape) (r C : Nat) : Prop :=
  (∀ r0, r0 + b.slack ms ≤ 4 * C + 3 → b.ans ms Y r0) ∧ ∃ X W k n, Arr (b.tape ms Y) X b.a ∧ Long C W ∧ Hands b.M W (5 * r + 50) C ∧ b.M.ok = true ∧ 4 ≤ k ∧ k ≤ b.top ms ∧ n ≤ b.top ms ∧
    Runs b.M W X b.c k n C b.I

theorem sure_lev {c : Bool} {G X : List Bool} {a k : Nat} {q : List Op} {M : Mark} {S1 rest : List Bool} {A : SlowC} (h : (B.lev c G X a q k M S1).ok = true) (hd : (B.lev c G X a q k M S1).deep [.str A] rest = true)
    {M0 : Mark} (hM0 : M0.ok = true) {W0 Y0 : Tape} {k0 n0 r C : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0) (hH : Hands M0 W0 (5 * r + 50) C) (hk : 5000 + 81 * r ≤ k0) (hR : 3 * n0 + k0 + 6000 + 60 * r ≤ 12 * C)
    (hN : 256 * C + 1 ≤ 4 ^ r) {ms : List Nat} (hT : (B.lev c G X a q k M S1).hands ms (app rest Y0) (5 * r + 50) C) : (B.lev c G X a q k M S1).Sure ms (app rest Y0) r C := by
  simp only [B.ok, B.here, Bool.and_eq_true, beq_iff_eq] at h
  simp only [B.deep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨hd3, hA1⟩, hS⟩, hq⟩, hq1, hq2⟩ := hd
  have hA := arr_turn h.1 (app rest Y0)
  obtain ⟨Y1, k1, n1, r1, b1, e1, e2⟩ : ∃ Y1 k1 n1, RespP q (app rest Y0) (app rest Y1) ∧ Own M0 W0 k1 n1 Y1 ∧ 4000 + 81 * r ≤ k1 ∧ 3 * n1 + k1 + 4000 + 60 * r ≤ 12 * C := by
    rcases hq with hq | hq
    · exact ⟨Y0, k0, n0, quiet_resp q hq _, hY, by omega, by omega⟩
    · rw [List.isEmpty_iff] at hq; subst hq
      obtain ⟨Y1, k1, r1, b1, e1⟩ := own_respP hM0 hY hC q (by omega) (by omega)
      exact ⟨Y1, k1, _, r1, b1, by omega, by omega⟩
  have hL := slow_answers hA1 hM0 b1 hC hH e1 e2 hN
  rw [hS, ← app_app] at hL
  obtain ⟨h1, W', h2, h3, h4⟩ := lev_own (c := 0) h.2 hA rfl r1 hL hd3 (by rw [Nat.zero_add]; exact hT)
  rw [Nat.zero_add] at h1 h4
  have h5 := h.2
  simp only [Tail.ok, Bool.and_eq_true, decide_eq_true_eq] at h5
  exact ⟨fun r0 hr => ⟨⟨_, r1⟩, h1 r0 (by simp only [B.slack] at hr; omega)⟩, _, W', 2 * k, 0, hA, h2, h3, h5.1.2, by have := h5.2; omega, Nat.le_refl _, Nat.zero_le _, h4⟩

theorem sure_run {c : Bool} {G X S R1 : List Bool} {a r C : Nat} {p : List Op} {o : Bool} {x : B} {e : Close} {A : Below} (h : (B.run c G X a p S R1 o x e).here = true) (d1 : e.t.deep A = true)
    (d2 : takes e.q ≤ 100 ∧ sends e.q ≤ 100) (hN : 256 * C + 1 ≤ 4 ^ r) {ms : List Nat} {Y : Tape} (f1 : 8000 + 81 * r ≤ fill (ms.headD 0)) (f2 : ms.headD 0 % 2 = o.toNat)
    (f3 : 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C) (hx : x.Sure ms.tail Y r C) (hT2 : e.t.hands ((B.run c G X a p S R1 o x e).tape ms Y) a (cost p + 1) e.q (5 * r + 50) C) :
    (B.run c G X a p S R1 o x e).Sure ms Y r C := by
  simp only [B.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8, p9⟩, p10⟩ := h
  have hs := p6
  simp only [Close.small, decide_eq_true_eq] at hs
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
  obtain ⟨g1, W', k', n', g2, g3, g4, g5, g6, g7, g8⟩ := close_own (K := x.top ms.tail + fill (ms.headD 0) + 7000) p7 d1 i3 hA t2 b2 i1 i2 hT2 (by omega) d2 f3 (by omega) (by omega) (by omega) hN
  refine ⟨fun r0 hr => ⟨ha _ ?_, g1 r0 (by omega)⟩, _, W', k', n', hA, g2, g3, g4, g5, g6, g7, g8⟩
  simp only [B.slack] at hr
  cases h : e.t <;> simp only [Tail.want] <;> omega

theorem sure_sep {c : Bool} {G R1 : List Bool} {a1 a3 r C : Nat} {o : Bool} {x : B} {e : Close} {A : Below} (h : (B.sep c G a1 a3 R1 o x e).here = true) (d1 : e.t.deep A = true)
    (d2 : takes e.q ≤ 100 ∧ sends e.q ≤ 100) (hN : 256 * C + 1 ≤ 4 ^ r) {ms : List Nat} {Y : Tape} (f1 : 8000 + 81 * r ≤ fill (ms.headD 0)) (f2 : ms.headD 0 % 2 = o.toNat)
    (f3 : 2 * (x.top ms.tail + fill (ms.headD 0) + 7000) ≤ C) (hx : x.Sure ms.tail Y r C) (hT2 : e.t.hands ((B.sep c G a1 a3 R1 o x e).tape ms Y) (a1 + a3) 0 e.q (5 * r + 50) C) :
    (B.sep c G a1 a3 R1 o x e).Sure ms Y r C := by
  simp only [B.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨p4, p5⟩, p6⟩, p7⟩, p8, p9⟩, p10⟩ := h
  have hs := p6
  simp only [Close.small, decide_eq_true_eq] at hs
  have f0 : 3000 ≤ ms.headD 0 := by unfold fill at f1; omega
  obtain ⟨ha, X1, W, k, n, i4, i1, i2, i3, j1, j2, j3, i5⟩ := hx
  rw [p8] at i4
  have hf := cells_sep f0 f2
  obtain ⟨Y1, t1, b1⟩ := i5 (fill (ms.headD 0) + 2 - x.c) (by omega)
  rw [Nat.add_sub_cancel' (by omega)] at t1
  obtain ⟨Y2, k2, r2, b2, e2⟩ := own_resp i3 (b := e.b) b1 i1 e.as (by omega) (by omega)
  have hA : Arr (app (c :: G) (rep (6 * ms.headD 0 + 7) [true] (x.tape ms.tail Y))) (app e.F Y2) (a1 + a3) := by rw [hf]; exact arr_sep p4 p5 i4 t1 r2
  obtain ⟨g1, W', k', n', g2, g3, g4, g5, g6, g7, g8⟩ := close_own (c := 0) (K := x.top ms.tail + fill (ms.headD 0) + 7000) p7 d1 i3 hA rfl b2 i1 i2 hT2 (by omega) d2 f3 (by omega) (by omega) (by omega) hN
  refine ⟨fun r0 hr => ⟨ha _ ?_, g1 r0 (by omega)⟩, _, W', k', n', hA, g2, g3, g4, g5, g6, g7, g8⟩
  simp only [B.slack] at hr
  cases h : e.t <;> simp only [Tail.want] <;> omega

/-- **The tape behind an erased run answers**, if a digit of k0 / 2 words stands behind the last cells of the certificate, and if the ends of the digits hand 5 r + 50 crossings on (`Hands`). -/
theorem B.sure {rest : List Bool} {M0 : Mark} (hM0 : M0.ok = true) {W0 Y0 : Tape} {k0 n0 r C : Nat} (hY : Own M0 W0 k0 n0 Y0) (hC : Long C W0) (hH : Hands M0 W0 (5 * r + 50) C) (hk : 5000 + 81 * r ≤ k0)
    (hR : 3 * n0 + k0 + 6000 + 60 * r ≤ 12 * C) (hN : 256 * C + 1 ≤ 4 ^ r) (b : B) : ∀ (As : List Below), b.ok = true → b.deep As rest = true → ∀ (ms : List Nat), b.room r C ms →
    b.hands ms (app rest Y0) (5 * r + 50) C → b.Sure ms (app rest Y0) r C := by
  induction b with
  | lev c G X a q k M S1 =>
    intro As h hd ms _ hT
    match As, hd with
    | [.str A], hd => exact sure_lev h hd hM0 hY hC hH hk hR hN hT
  | run c G X a p S R1 o x e ih =>
    intro As h hd ms hr hT
    match As, hd with
    | A :: As, hd =>
      simp only [B.deep, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [B.ok, Bool.and_eq_true] at h
      exact sure_run h.1 hd.1.1 hd.1.2 hN hr.1 hr.2.1 hr.2.2.1 (ih As h.2 hd.2 _ hr.2.2.2 hT.1) hT.2
  | sep c G a1 a3 R1 o x e ih =>
    intro As h hd ms hr hT
    match As, hd with
    | A :: As, hd =>
      simp only [B.deep, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [B.ok, Bool.and_eq_true] at h
      exact sure_sep h.1 hd.1.1 hd.1.2 hN hr.1 hr.2.1 hr.2.2.1 (ih As h.2 hd.2 _ hr.2.2.2 hT.1) hT.2
  | ask => intro As _ hd; simp only [B.deep] at hd; cases hd
  | hit => intro As _ hd; simp only [B.deep] at hd; cases hd

/-- **The whole string in front of the gap answers.**  F, the erased run of a block of n words, the tree x and the tape Y behind it: N packets come back, for every N up to 4^r / 256. -/
theorem more_sure {C : MoreC} {l : List LOp} (h : C.ok = true) (hl : slowP l C.v.C = true) (hl2 : lfars l ≤ 50) {n r K N : Nat} (f1 : 8000 + 81 * r ≤ fill n) (ho : n % 2 = C.o.toNat) {ms : List Nat} {Y : Tape}
    (hK : 2 * (C.x.top ms + fill n + 7000) ≤ K) (hx : C.x.Sure ms Y r K) (hN : 256 * N + 1 ≤ 4 ^ r) : Long N (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) := by
  simp only [MoreC.ok, MoreC.here, Turn.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, v1, v2⟩, w1, w2, w3, w4, w5⟩, -⟩ := h
  obtain ⟨-, X, W, k0, n0, i4, i1, i2, i3, j1, j2, j3, i5⟩ := hx
  rw [w4] at i4
  generalize C.v = v at *
  simp only [Turn.words, Turn.sent] at w1 w2
  have hn : 3000 ≤ n := by unfold fill at f1; omega
  have hf := gap_cells hn ho
  obtain ⟨t, ht⟩ : ∃ t, fill n = C.x.c + t := ⟨fill n - C.x.c, by omega⟩
  obtain ⟨Y1, c1, b1⟩ := i5 t (by omega)
  obtain ⟨Y2, k2, c2, b2, e2⟩ := own_resp i3 (b := v.b) b1 i1 v.as (by omega) (by omega)
  obtain ⟨Y3, k3, c3, b3, e3⟩ := own_respP i3 b2 i1 v.prog (by omega) (by omega)
  obtain ⟨Y4, k4, c4, b4, e4⟩ := own_resp i3 (b := 0) b3 i1 v.at' (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, (k4 - 4) / 3 = m + v.j := ⟨(k4 - 4) / 3 - v.j, by omega⟩
  obtain ⟨lit, X', as, b, e, Y5, B, c5, d1, d2, d3⟩ := own_stock i3 b4 i1 i2 (m + v.j) (by omega) (by omega) (by omega) (by omega)
  rw [← ht] at c1
  have a3 := erase_pack h3 v1 i4 c1 c2
  obtain ⟨f1, r3, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + zOf C.o)) [true] (C.x.tape ms Y)))
  obtain ⟨f2, r4, k3⟩ := any_stock (P := v.plan) v2 rfl c3 c4 c5 d1 d2
  obtain ⟨Z, hZ⟩ := stock_answers hl hl2 d3 (m := m) (by omega) hN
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

theorem sure_step {C : MoreC} {K : Kind} {A : List Below × List Bool} (h : (C.ok && C.fine && K.ok C.v.C && C.x.never) = true) (h1 : K.short = true) (h2 : C.x.deep A.1 A.2 = true) :
    (C.ok && K.last C.v.C && C.x.deep A.1 A.2) = true := by
  simp only [Kind.last, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1, h.1.2, h1⟩, h2⟩

end H60438

#print axioms H60438.B.sure
#print axioms H60438.more_sure
