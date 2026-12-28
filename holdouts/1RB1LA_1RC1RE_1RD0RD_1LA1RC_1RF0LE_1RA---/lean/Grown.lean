import ErasedRuns

/-!
# The packets after the one that erases a run: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written, for blocks of any length.  The packet that erases a run makes about 1.5 n trips on the string behind it (Erased.lean).  In the first few of them the string gets a level, and all the other
trips count on this level.  So its block of words u grows by one word for two trips.  A later packet turns this block into a stock.

* `Has M Z k R Y`: the tape Y starts with a digit.  k is twice the number of its words, plus 1 if the digit is odd.  It can answer R more packets while the tape behind goes to Z.
* `has_take`, `has_trips`, `has_resp`, `has_respP`, `has_conv`: a packet that takes a words changes k by 3 - 2 a.
* `GrowC`, `new_stock`: after a number of packets that does not depend on n there is a new stock of about n / 2 words.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## A digit with a block, as a partner that answers packets -/

def Mark.dig (M : Mark) : Nat → List Bool
  | 0 => M.m0
  | 1 => M.m1
  | 2 => M.m2
  | _ => M.m3

def Has (M : Mark) (Z : Tape) (k R : Nat) (Y : Tape) : Prop :=
  ∃ n i X N, Y = rep n uL (app (M.dig i) X) ∧ i < 4 ∧ k = 2 * n + i % 2 ∧ R + i = 4 * N + 3 ∧ Trips N X Z

theorem has_take {M : Mark} (hM : M.ok = true) {Z Y : Tape} {k R a : Nat} (h : Has M Z k (R + 1) Y) (ha : 2 * a + 1 ≤ k) :
    ∃ Y', Take a Y Y' ∧ Has M Z (k + 3 - 2 * a) R Y' := by
  obtain ⟨n, i, X, N, rfl, hi, hk, hR, hX⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
  simp only [Mark.ok, Bool.and_eq_true] at hM
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hM
  match i, hi with
  | 0, _ => exact ⟨_, ⟨_, rep_add .., turn_V h0 n X⟩, n + 1, 1, X, N, rfl, by omega, by omega, by omega, hX⟩
  | 1, _ => exact ⟨_, ⟨_, rep_add .., turn_V h1 n X⟩, n + 2, 2, X, N, rfl, by omega, by omega, by omega, hX⟩
  | 2, _ => exact ⟨_, ⟨_, rep_add .., turn_V h2 n X⟩, n + 1, 3, X, N, rfl, by omega, by omega, by omega, hX⟩
  | 3, _ =>
    obtain ⟨N, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    obtain ⟨X1, hw, hX⟩ := hX
    exact ⟨_, ⟨_, rep_add .., pass_V h3 n hw⟩, n + 2, 0, X1, N, rfl, by omega, by omega, by omega, hX⟩

theorem has_give {M : Mark} {Z Y : Tape} {k R b : Nat} (h : Has M Z k R Y) (hb : 2 * b + 1 ≤ k) : ∃ Y', Y = rep b uL Y' ∧ Has M Z (k - 2 * b) R Y' := by
  obtain ⟨n, i, X, N, rfl, hi, hk, hR, hX⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = b + m := ⟨n - b, by omega⟩
  exact ⟨_, rep_add .., n, i, X, N, rfl, hi, by omega, hR, hX⟩

theorem has_trips {M : Mark} (hM : M.ok = true) {Z : Tape} : ∀ (t : Nat) {Y : Tape} {k R : Nat}, Has M Z k (R + t) Y → 3 ≤ k → ∃ Y', Trips t Y Y' ∧ Has M Z (k + t) R Y'
  | 0, Y, _, _, h, _ => ⟨Y, rfl, h⟩
  | t + 1, Y, k, R, h, hk => by
    obtain ⟨Y1, ⟨X1, e, hv⟩, h1⟩ := has_take hM (a := 1) (R := R + t) h (by omega)
    obtain ⟨Y2, t2, h2⟩ := has_trips hM t (k := k + 1) (by rwa [show k + 1 = k + 3 - 2 * 1 by omega]) (by omega)
    exact ⟨Y2, ⟨Y1, ⟨X1, e, hv⟩, t2⟩, by rwa [show k + (t + 1) = k + 1 + t by omega]⟩

theorem has_resp {M : Mark} (hM : M.ok = true) {Z : Tape} {b : Nat} : ∀ (as : List Nat) {Y : Tape} {k R : Nat}, Has M Z k (R + as.length) Y → 2 * (as.sum + b) + 1 ≤ k →
    ∃ Y' k', Resp as b Y Y' ∧ Has M Z k' R Y' ∧ k' + 2 * (as.sum + b) = k + 3 * as.length
  | [], Y, k, R, h, hk => by
    simp only [List.sum_nil, Nat.zero_add] at hk
    obtain ⟨Y', e, h⟩ := has_give h hk
    exact ⟨Y', _, e, h, by simp only [List.sum_nil, List.length_nil]; omega⟩
  | a :: as, Y, k, R, h, hk => by
    simp only [List.sum_cons] at hk
    obtain ⟨Y1, e1, h1⟩ := has_take hM (a := a) (R := R + as.length) h (by omega)
    obtain ⟨Y2, k', e2, h2, h3⟩ := has_resp hM (b := b) as (k := k + 3 - 2 * a) (R := R) h1 (by omega)
    exact ⟨Y2, k', ⟨Y1, e1, e2⟩, h2, by simp only [List.sum_cons, List.length_cons]; omega⟩

theorem has_respP {M : Mark} (hM : M.ok = true) {Z : Tape} : ∀ (p : List Op) {Y : Tape} {k R : Nat}, Has M Z k (R + sends p) Y → 2 * takes p + 1 ≤ k →
    ∃ Y' k', RespP p Y Y' ∧ Has M Z k' R Y' ∧ k' + 2 * takes p = k + 3 * sends p
  | [], Y, k, R, h, _ => ⟨Y, k, rfl, h, rfl⟩
  | .go as b :: p, Y, k, R, h, hk => by
    simp only [sends, takes] at h hk ⊢
    obtain ⟨Y1, k1, e1, h1, h2⟩ := has_resp hM (b := b) as (R := R + sends p) (by rwa [Nat.add_assoc, Nat.add_comm (sends p)]) (by omega)
    obtain ⟨Y2, k2, e2, h3, h4⟩ := has_respP hM p h1 (by omega)
    exact ⟨Y2, k2, ⟨Y1, e1, e2⟩, h3, by omega⟩
  | .lev _ _ :: p, Y, k, R, h, hk => has_respP hM p (k := k) (R := R) h hk
  | .ink _ _ :: p, Y, k, R, h, hk => has_respP hM p (k := k) (R := R) h hk

theorem has_conv {M : Mark} (hM : M.ok = true) {Z : Tape} : ∀ (j : Nat) {Y : Tape} {k R : Nat}, Has M Z (k + 3 * j) (R + j) Y → 4 ≤ k → ∃ Y', ConvT j Y Y' ∧ Has M Z k R Y'
  | 0, Y, _, _, h, _ => ⟨Y, rfl, h⟩
  | j + 1, Y, k, R, h, hk => by
    obtain ⟨Y1, e1, h1⟩ := has_take hM (a := 3) (R := R + j) h (by omega)
    obtain ⟨Y2, e2, h2⟩ := has_conv hM j (k := k) (by rwa [show k + 3 * (j + 1) + 3 - 2 * 3 = k + 3 * j by omega] at h1) hk
    exact ⟨Y2, ⟨Y1, e1, e2⟩, h2⟩

/-! ## From the erased run to the new stock -/

/-- `erase_run` with an inert string I next to the new gap. -/
theorem erase_front {S0 R1 G X I F : List Bool} {c : Bool} {a z b : Nat} {as : List Nat} (h1 : isE (lrun trans 20000 0 S0 pk .E) R1 = true)
    (h2 : runG .D 0 [] G (c :: Fz a) .E = some (tailD ++ X)) (h3 : runG .D b as (tailD ++ I) (Fz (4 + z) ++ R1) .D = some F)
    {t : Nat} {Y Z1 Z : Tape} (hy : Trips t (app X Y) (app I Z1)) (hr : Resp as b Z1 Z) :
    V (app S0 (rep (a + (4 * t + 4 + z)) [true] (app (c :: G) Y))) (app F Z) := by
  intro R
  unfold isE at h1; split at h1
  · rename_i n1 r' e1
    have hr' := eq_of_beq h1; subst hr'
    have s1 := lrun_sound trans 20000 0 _ _ _ _ e1 (rep (a + (4 * t + 4 + z)) [true] (app (c :: G) Y)) R
    obtain ⟨n2, s2⟩ := ones_erase (a + (4 * t + 4 + z)) (app (c :: G) Y) (app r' R)
    obtain ⟨n3, s3⟩ := runG_sound _ _ _ _ _ _ _ h2 (Y := Y) (Y' := Y) rfl (z1 (4 * t + 4 + z) (app r' R))
    have e3 : app (c :: Fz a) (z1 (4 * t + 4 + z) (app r' R)) = cons c (z1 (a + (4 * t + 4 + z)) (app r' R)) := by
      show cons c (app (Fz a) _) = _
      rw [app_Fz, z1_add]
    rw [e3, ← app_app] at s3
    obtain ⟨n4, -, s4⟩ := gap_trips hy z (app r' R)
    obtain ⟨n5, s5⟩ := runG_sound _ _ _ _ _ _ _ h3 hr R
    rw [← app_app, ← app_app, app_Fz] at s5
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5⟩
  · cases h1

/-- The end of the packet that erases the run (`Meet`), and the plan of the front that is then left of the gap. -/
structure Turn where
  as : List Nat
  b : Nat
  F : List Bool
  prog : List Op
  at' : List Nat
  s : List Bool
  D : List Bool
  j : Nat
  C : List Bool

def Turn.plan (v : Turn) : Plan := ⟨v.prog, .turn v.at' v.s v.D v.j v.C⟩

def Turn.ok (v : Turn) (I R : List Bool) (z : Nat) : Bool := runG .D v.b v.as (tailD ++ I) (Fz (4 + z) ++ R) .D == some v.F && v.plan.ok v.F

/-- The words that the end of the packet and the plan take, and the packets that they send. -/
def Turn.words (v : Turn) : Nat := v.as.sum + v.b + takes v.prog + v.at'.sum
def Turn.sent (v : Turn) : Nat := v.as.length + sends v.prog + v.at'.length

/-- F, p, S, R, c :: G, X: as in `ErC`.  The program q takes X to its first level: k words u and the marker M, with the cells S1 behind it.  What q leaves in front is inert.
v0, v1: the end for even and for odd n. -/
structure GrowC where
  F : List Bool
  p : List Op
  S : List Bool
  R : List Bool
  c : Bool
  G : List Bool
  X : List Bool
  q : List Op
  k : Nat
  M : Mark
  S1 : List Bool
  v0 : Turn
  v1 : Turn

def GrowC.turn (C : GrowC) (n : Nat) : Turn := if n % 2 = 0 then C.v0 else C.v1

/-- What the bounds of `new_stock` need: a number of trips after which the block is long enough. -/
def GrowC.need (C : GrowC) (v : Turn) : Nat := cost C.q + 2 * v.words + 3 * v.j + 7

def GrowC.ok (C : GrowC) : Bool := C.p.all quiet && exec C.p (C.F ++ Os 8) == some (uL ++ C.S) && isE (lrun trans 20000 0 C.S pk .E) C.R &&
  runG .D 0 [] C.G (C.c :: Fz 20) .E == some (tailD ++ C.X) && C.q.all quiet && exec C.q C.X == some (U C.k ++ C.M.m0 ++ C.S1) && levs C.q == 0 &&
  C.M.ok && decide (2 ≤ C.k) && C.v0.ok (front C.q) C.R 3 && C.v1.ok (front C.q) C.R 1

/-- The packets until the new stock is there.  They do not depend on n. -/
def GrowC.packets (C : GrowC) (n : Nat) : Nat := cost C.p + 4 ^ levs C.p * (1 + (cost (C.turn n).prog + 4 ^ levs (C.turn n).prog))

/-- **The erased run becomes a stock.**  The tape behind the first level of X (S1 and Y) answers N packets, and N is about n / 2 or more.  Then after `C.packets n` packets at the gap there is a stock of m words next to
the string (C.turn n).C, and m is about n / 2 or more.  Behind the stock stands what the last window of the conversion makes of the rest of the block (2 or 3 words and the marker at digit i). -/
theorem new_stock {C : GrowC} (h : C.ok = true) {n N : Nat} (hn : C.need (C.turn n) ≤ fill n) (h5 : 5 ≤ n)
    (hN : 4 * fill n + 3 * (2 * C.k) + 12 * (C.turn n).sent ≤ 12 * N) {Y Z : Tape} (hY : Trips N (app C.S1 Y) Z) :
    ∃ m k i X' N', fill n ≤ 3 * m + C.need (C.turn n) ∧ i < 4 ∧ 4 ≤ 2 * k + i % 2 ∧ 2 * k + i % 2 ≤ 6 ∧ Trips N' X' Z ∧
      ∀ {as : List Nat} {b : Nat} {e : List Bool} {Y' : Tape}, runS b as (U k ++ C.M.dig i) Z12 .D = some e → Resp as b X' Y' →
        ∃ l f, Row l f ∧ Trips (C.packets n) (app C.F (rep (6 * n + 7) [true] (app (C.c :: C.G) Y))) (f (app (C.turn n).C (rep m wL (app e Y')))) := by
  simp only [GrowC.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5'⟩, h6⟩, h7⟩, hM⟩, hk⟩, g0⟩, g1⟩ := h
  have key : ∃ z, 6 * n + 7 = 8 + (20 + (4 * fill n + 4 + z)) ∧ (C.turn n).ok (front C.q) C.R z = true := by
    unfold GrowC.turn fill
    split
    · exact ⟨3, by omega, g0⟩
    · exact ⟨1, by omega, g1⟩
  obtain ⟨z, hz, hv⟩ := key
  unfold GrowC.packets GrowC.need at *
  generalize C.turn n = v at *
  simp only [Turn.ok, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨v1, v2⟩ := hv
  simp only [Turn.words, Turn.sent] at hn hN ⊢
  -- X comes to its first level
  have a1 := exec_flat _ _ _ h6 h7 (quiet_resp _ h5' Y)
  rw [← app_app, ← app_app, app_U] at a1
  obtain ⟨t, ht⟩ : ∃ t, fill n = cost C.q + t := ⟨fill n - cost C.q, by omega⟩
  -- the conversion takes m + j steps
  obtain ⟨m, r, hm, r1, r2⟩ : ∃ m r, 2 * C.k + t + 3 * (v.as.length + sends v.prog + v.at'.length) = 2 * (v.as.sum + v.b + takes v.prog + v.at'.sum) + 3 * (m + v.j) + r ∧ 4 ≤ r ∧ r ≤ 6 := by
    obtain ⟨u, hu⟩ : ∃ u, 2 * C.k + t + 3 * (v.as.length + sends v.prog + v.at'.length) = 2 * (v.as.sum + v.b + takes v.prog + v.at'.sum) + 3 * v.j + 4 + u :=
      ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
    exact ⟨u / 3, u % 3 + 4, by omega, by omega, by omega⟩
  -- all the other trips count on this level
  have b0 : Has C.M Z (2 * C.k) (4 * N + 3) (rep C.k uL (app C.M.m0 (app C.S1 Y))) := ⟨C.k, 0, _, N, rfl, by omega, by omega, by omega, hY⟩
  obtain ⟨Rr, hR⟩ : ∃ Rr, 4 * N + 3 = Rr + (m + v.j) + v.at'.length + sends v.prog + v.as.length + t :=
    ⟨4 * N + 3 - ((m + v.j) + v.at'.length + sends v.prog + v.as.length + t), by omega⟩
  rw [hR] at b0
  obtain ⟨Y1, c1, b1⟩ := has_trips hM t b0 (by omega)
  obtain ⟨Y2, k2, c2, b2, e2⟩ := has_resp hM (b := v.b) v.as b1 (by omega)
  obtain ⟨Y3, k3, c3, b3, e3⟩ := has_respP hM v.prog b2 (by omega)
  obtain ⟨Y4, k4, c4, b4, e4⟩ := has_resp hM (b := 0) v.at' b3 (by omega)
  obtain rfl : k4 = r + 3 * (m + v.j) := by omega
  obtain ⟨Y5, c5, b5⟩ := has_conv hM (m + v.j) b4 r1
  obtain ⟨k, i, X', N', rfl, hi, hk5, hR5, hX⟩ := b5
  refine ⟨m, k, i, X', N', by omega, hi, by omega, by omega, hX, fun {as b e Y'} d1 d2 => ?_⟩
  -- the packet that erases
  have a2 := front_trips _ h6 (s' := U C.k ++ C.M.m0 ++ C.S1) c1
  have a3 : V (app C.S (rep (20 + (4 * fill n + 4 + z)) [true] (app (C.c :: C.G) Y))) (app v.F Y2) :=
    erase_front h3 h4 v1 (by rw [ht]; exact Trips.add a1 a2) c2
  obtain ⟨f1, r3, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + z)) [true] (app (C.c :: C.G) Y)))
  have c5' : ConvT (m + v.j) Y4 (app (U k ++ C.M.dig i) X') := by rw [← app_app, app_U]; exact c5
  obtain ⟨f2, r4, k3⟩ := any_stock (P := v.plan) v2 rfl c3 c4 c5' d1 d2
  obtain ⟨f3, r5, k4⟩ := r3.trips (Trips.add (Trips.one ⟨_, (app_app ..).symm, a3⟩) k3)
  refine ⟨_, _, r5.comp r4, ?_⟩
  rw [hz, rep_add, ← app_ones, app_app]
  exact Trips.add k1 k4

/-! ## The new stock lasts -/

/-- **The new stock lasts** (`slow_life`): r rounds take q r of its words and make p r new levels, q ≤ 7 p, for every r for which the stock is long enough and the tape behind it answers the
crossings (`Fars`). -/
theorem grown_lasts {C : GrowC} (h : C.ok = true) {n N : Nat} {l : List LOp} (hl : slowP l (C.turn n).C = true) (hn : C.need (C.turn n) ≤ fill n) (h5 : 5 ≤ n)
    (hN : 4 * fill n + 3 * (2 * C.k) + 12 * (C.turn n).sent ≤ 12 * N) {Y Z : Tape} (hY : Trips N (app C.S1 Y) Z) :
    ∃ m k i X' N', fill n ≤ 3 * m + C.need (C.turn n) ∧ i < 4 ∧ 4 ≤ 2 * k + i % 2 ∧ 2 * k + i % 2 ≤ 6 ∧ Trips N' X' Z ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {as : List Nat} {b : Nat} {e : List Bool} {Y' B : Tape},
        runS b as (U k ++ C.M.dig i) Z12 .D = some e → Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (c + g * r) (app e Y') B →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets n + t) (app C.F (rep (6 * n + 7) [true] (app (C.c :: C.G) Y))) (f (app X (rep (m' + w) wL B))) := by
  obtain ⟨m, k, i, X', N', a1, a2, a3, a4, a5, H⟩ := new_stock h hn h5 hN hY
  obtain ⟨X, n0, w, v, c, p, q, g, hp, hq, K⟩ := slow_life hl
  refine ⟨m, k, i, X', N', a1, a2, a3, a4, a5, X, n0, w, c, p, q, g, hp, hq, fun d1 d2 r m' hm hB => ?_⟩
  obtain ⟨l1, f1, r1, k1⟩ := H d1 d2
  obtain ⟨t, f2, b1, r2, k2⟩ := K r m' hB
  rw [hm] at k2
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  exact ⟨4 ^ l1 * t, _, _, Nat.le_trans b1 (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow l1 4 (by decide))))), by omega, r3.comp r2, Trips.add k1 k3⟩

/-- The last window of the conversion asks for nothing, for one packet, or for one packet with two words u in front of it. -/
def winOk (M : Mark) (k i : Nat) : Bool :=
  (runS 0 [] (U k ++ M.dig i) Z12 .D).isSome || (runS 0 [1] (U k ++ M.dig i) Z12 .D).isSome || (runS 2 [2] (U k ++ M.dig i) Z12 .D).isSome

theorem window {M : Mark} (h : [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)].all (fun x => winOk M x.1 x.2) = true) {k i : Nat} (hi : i < 4) (h1 : 4 ≤ 2 * k + i % 2)
    (h2 : 2 * k + i % 2 ≤ 6) : ∃ as b e, runS b as (U k ++ M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) := by
  have hm : (k, i) ∈ [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)] := by
    have : k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · have : i = 0 ∨ i = 2 := by omega
      rcases this with rfl | rfl <;> simp
  have := List.all_eq_true.mp h _ hm
  simp only [winOk, Bool.or_eq_true] at this
  rcases this with (h | h) | h
  · exact ⟨[], 0, _, (Option.some_get h).symm, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨[1], 0, _, (Option.some_get h).symm, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨[2], 2, _, (Option.some_get h).symm, .inr (.inr ⟨rfl, rfl⟩)⟩

/-! ## With the next run behind it -/

/-- The string between the first level of X and the next run is `N.F`, and N is a certificate that this run lasts.  It starts with S1. -/
def nextOk (C : GrowC) (N : OneC) : Bool := N.long && C.S1 ++ N.F.drop C.S1.length == N.F && decide (12 * C.k + 12 * C.v0.sent + 12 * C.v1.sent ≤ 40000)

/-- **Nothing is asked of the tape behind.**  If the next run has a block of m words, m ≥ 1000 and n ≤ 4 m + 600, then the tape of `new_stock` and `grown_lasts` answers enough packets. -/
theorem next_answers {C : GrowC} {N : OneC} (h : nextOk C N = true) {n m : Nat} (hm : 1000 ≤ m) (hnm : n ≤ 4 * m + 600) (T : Tape) :
    ∃ t Z, Trips t (app C.S1 (app (N.F.drop C.S1.length) (rep (6 * m + 7) [true] (app [false, true, false] T)))) Z ∧ 4 * fill n + 3 * (2 * C.k) + 12 * (C.turn n).sent ≤ 12 * t := by
  simp only [nextOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨t, v, f, j, h1, -, -, h2⟩ := one_long h.1.1 hm T
  refine ⟨t, _, by rw [app_app, h.1.2]; exact h2, ?_⟩
  have : (C.turn n).sent ≤ C.v0.sent + C.v1.sent := by unfold GrowC.turn; split <;> omega
  unfold fill
  omega

end H60438

#print axioms H60438.new_stock
#print axioms H60438.grown_lasts
#print axioms H60438.next_answers
