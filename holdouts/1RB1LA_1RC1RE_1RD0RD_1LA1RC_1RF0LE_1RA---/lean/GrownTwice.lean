import GrownMore

/-!
# The packet that makes the stock crosses it before it comes back: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  This is the case of `any_stock2` (StockLife.lean) for the stocks of GrownMore.lean.  The packet turns the largest digit into a stock.  Then the head does not leave to the right.  It crosses the new
stock once more (state A), turns in what is left of the digit, and only then comes back.  The tape behind the stock must answer this crossing (`Fars`).

* `twice_stock`, `twice_lasts`: `more_stock` and `more_lasts` for this case.
* `calm_lasts`: the last case, where the front becomes levels and inert strings only.  Then the largest digit never becomes a stock, it counts on.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- The end of the packet that erases the run (as, b, F as in `Turn`), and the plan e of the front F: its last packet makes the stock and crosses it. -/
structure Turn2 where
  as : List Nat
  b : Nat
  F : List Bool
  e : End2

def Turn2.ok (v : Turn2) (I R : List Bool) (z : Nat) : Bool := runG .D v.b v.as (tailD ++ I) (Fz (4 + z) ++ R) .D == some v.F && v.e.ok v.F
def Turn2.words (v : Turn2) : Nat := v.as.sum + v.b + takes v.e.prog + v.e.as.sum
def Turn2.sent (v : Turn2) : Nat := v.as.length + sends v.e.prog + v.e.as.length

/-- As `MoreC`. -/
structure TwiceC where
  F : List Bool
  p : List Op
  S : List Bool
  R : List Bool
  o : Bool
  x : B
  v : Turn2

def TwiceC.here (C : TwiceC) : Bool := C.p.all quiet && exec C.p (C.F ++ Os 8) == some (uL ++ C.S) && isE (lrun trans 20000 0 C.S pk .E) C.R && C.v.ok C.x.I C.R (zOf C.o) &&
  decide (C.v.words ≤ 700 ∧ C.v.sent ≤ 900 ∧ C.v.e.j ≤ 60 ∧ C.x.a = 20 ∧ C.x.c ≤ 1500 ∧ C.v.e.ks.sum ≤ 40)

def TwiceC.ok (C : TwiceC) : Bool := C.here && C.x.ok

def TwiceC.packets (C : TwiceC) : Nat := cost C.p + 4 ^ levs C.p * (1 + (cost C.v.e.prog + 4 ^ levs C.v.e.prog))

def TwiceC.asks (C : TwiceC) (n : Nat) (ms : List Nat) (r : Nat) : Prop := 4 * fill n + C.x.top ms + 12000 ≤ 3 * r

def TwiceC.fine (C : TwiceC) : Bool := [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 2)].all (fun x => winOk C.x.M x.1 x.2)

/-- **The erased run becomes a stock**, as in `more_stock`.  B: what the crossings leave of the tape behind the new stock. -/
theorem twice_stock {C : TwiceC} (h : C.ok = true) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.fits ms) {Y : Tape} {r : Nat} (hr : C.asks n ms r)
    (hY : C.x.ans ms Y r) :
    ∃ m k i X' N' Z, n ≤ 2 * m + 2400 ∧ i < 4 ∧ 4 ≤ 2 * k + i % 2 ∧ 2 * k + i % 2 ≤ 6 ∧ Trips N' X' Z ∧
      ∀ {as : List Nat} {b : Nat} {e : List Bool} {Y' B : Tape}, runS b as (U k ++ C.x.M.dig i) Z12 .D = some e → Resp as b X' Y' → Fars C.v.e.ks.length (app e Y') B →
        ∃ l f, Row l f ∧ Trips C.packets (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app C.v.e.C (rep m wL B))) := by
  simp only [TwiceC.ok, TwiceC.here, Turn2.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, v1, v2⟩, w1, w2, w3, w4, w5, w6⟩, hx⟩ := h
  unfold TwiceC.asks at hr
  unfold TwiceC.packets
  obtain ⟨X, Z, k0, R, -, i0, i1, i2, i3, i4, i5⟩ := C.x.sound hx ms Y r hm hY
  rw [w4] at i4
  generalize C.v = v at *
  simp only [Turn2.words, Turn2.sent] at w1 w2
  have f0 : 4000 ≤ fill n ∧ 6 * n ≤ 4 * fill n + 29 := by unfold fill; omega
  have hf := gap_cells hn ho
  obtain ⟨t, ht⟩ : ∃ t, fill n = C.x.c + t := ⟨fill n - C.x.c, by omega⟩
  obtain ⟨m, q, hq, r1, r2⟩ : ∃ m q, k0 + t + 3 * (v.as.length + sends v.e.prog + v.e.as.length) = 2 * (v.as.sum + v.b + takes v.e.prog + v.e.as.sum) + 3 * (v.e.ks.sum + m + v.e.j) + q ∧ 4 ≤ q ∧ q ≤ 6 := by
    obtain ⟨u, hu⟩ : ∃ u, k0 + t + 3 * (v.as.length + sends v.e.prog + v.e.as.length) = 2 * (v.as.sum + v.b + takes v.e.prog + v.e.as.sum) + 3 * (v.e.ks.sum + v.e.j) + 4 + u :=
      ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
    exact ⟨u / 3, u % 3 + 4, by omega, by omega, by omega⟩
  obtain ⟨Rr, hR⟩ : ∃ Rr, R - t = Rr + (v.e.ks.sum + m + v.e.j) + v.e.as.length + sends v.e.prog + v.as.length := ⟨R - t - ((v.e.ks.sum + m + v.e.j) + v.e.as.length + sends v.e.prog + v.as.length), by omega⟩
  obtain ⟨Y1, c1, b1⟩ := i5 t (by omega)
  rw [hR] at b1
  obtain ⟨Y2, k2, c2, b2, e2⟩ := has_resp i1 (b := v.b) v.as b1 (by omega)
  obtain ⟨Y3, k3, c3, b3, e3⟩ := has_respP i1 v.e.prog b2 (by omega)
  obtain ⟨Y4, k4, c4, b4, e4⟩ := has_resp i1 (b := 0) v.e.as b3 (by omega)
  obtain rfl : k4 = q + 3 * (v.e.ks.sum + m + v.e.j) := by omega
  obtain ⟨Y5, c5, b5⟩ := has_conv i1 (v.e.ks.sum + m + v.e.j) b4 r1
  obtain ⟨k, i, X', N', rfl, hi, hk5, hR5, hX⟩ := b5
  refine ⟨m + v.e.ks.length, k, i, X', N', Z, by omega, hi, by omega, by omega, hX, fun {as b e Y' B} d1 d2 d3 => ?_⟩
  rw [← ht] at c1
  have a3 := erase_pack h3 v1 i4 c1 c2
  obtain ⟨f1, r3, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + zOf C.o)) [true] (C.x.tape ms Y)))
  have c5' : ConvT (v.e.ks.sum + m + v.e.j) Y4 (app (U k ++ C.x.M.dig i) X') := by rw [← app_app, app_U]; exact c5
  obtain ⟨f2, r4, k3⟩ := any_stock2 (P := v.e) v2 c3 c4 c5' d1 d2 d3
  obtain ⟨f3, r5, k4⟩ := r3.trips (Trips.add (Trips.one ⟨_, (app_app ..).symm, a3⟩) k3)
  refine ⟨_, _, r5.comp r4, ?_⟩
  rw [hf, rep_add, ← app_ones, app_app]
  exact Trips.add k1 k4

/-- **And the new stock lasts**, as in `more_lasts`. -/
theorem twice_lasts {C : TwiceC} {l : List LOp} (h : (C.ok && C.fine && slowP l C.v.e.C) = true) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.fits ms) {Y : Tape} {r0 : Nat}
    (hr : C.asks n ms r0) (hY : C.x.ans ms Y r0) :
    ∃ m k i X' N' Z as b e, n ≤ 2 * m + 2400 ∧ Trips N' X' Z ∧ runS b as (U k ++ C.x.M.dig i) Z12 .D = some e ∧ ((as = [] ∧ b = 0) ∨ (as = [1] ∧ b = 0) ∨ (as = [2] ∧ b = 2)) ∧
      ∃ (X : List Bool) (n0 w c p q g : Nat), 0 < p ∧ q ≤ 7 * p ∧ ∀ {Y' A : Tape}, Resp as b X' Y' → ∀ r m', q * r + m' + n0 = m → Fars (C.v.e.ks.length + (c + g * r)) (app e Y') A →
        ∃ t f v, 4 ^ (p * r) ≤ 256 * t + 1 ∧ p * r ≤ v ∧ Row v f ∧
          Trips (C.packets + t) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f (app X (rep (m' + w) wL A))) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨m, k, i, X', N', Z, a1, a2, a3, a4, a5, H⟩ := twice_stock h1 hn ho hm hr hY
  obtain ⟨X, n0, w, v, c, p, q, g, hp, hq, K⟩ := slow_life h3
  obtain ⟨as, b, e, e1, e2⟩ := window h2 a2 a3 a4
  refine ⟨m, k, i, X', N', Z, as, b, e, a1, a5, e1, e2, X, n0, w, c, p, q, g, hp, hq, fun d2 r m' hm hB => ?_⟩
  obtain ⟨B, hB1, hB2⟩ := Fars.split hB
  obtain ⟨l1, f1, r1, k1⟩ := H e1 d2 hB1
  obtain ⟨t, f2, b1, r2, k2⟩ := K r m' hB2
  rw [hm] at k2
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  exact ⟨4 ^ l1 * t, _, _, Nat.le_trans b1 (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow l1 4 (by decide))))), by omega, r3.comp r2, Trips.add k1 k3⟩

/-! ## No stock at all -/

/-- The end of the packet that erases the run, and a program q that turns the whole front into levels and inert strings.  Then no packet makes a stock out of the largest digit: the digit counts on. -/
structure CalmC where
  F : List Bool
  p : List Op
  S : List Bool
  R : List Bool
  o : Bool
  x : B
  as : List Nat
  b : Nat
  F2 : List Bool
  q : List Op

def CalmC.here (C : CalmC) : Bool := C.p.all quiet && exec C.p (C.F ++ Os 8) == some (uL ++ C.S) && isE (lrun trans 20000 0 C.S pk .E) C.R &&
  runG .D C.b C.as (tailD ++ C.x.I) (Fz (4 + zOf C.o) ++ C.R) .D == some C.F2 && (⟨C.q, .calm⟩ : Plan).ok C.F2 &&
  decide (C.as.sum + C.b + takes C.q ≤ 700 ∧ C.as.length + sends C.q ≤ 900 ∧ C.x.a = 20 ∧ C.x.c ≤ 1500)

def CalmC.ok (C : CalmC) : Bool := C.here && C.x.ok

/-- The packets until the front is calm. -/
def CalmC.packets (C : CalmC) : Nat := cost C.p + 4 ^ levs C.p * (1 + cost C.q)

/-- **The largest digit counts on.**  From then on one packet of 4^l goes through the front (l: its levels), and the digit takes it as an ordinary packet, j times for all j ≤ r - fill n - 1000. -/
theorem calm_lasts {C : CalmC} (h : C.ok = true) {n : Nat} (hn : 3000 ≤ n) (ho : n % 2 = C.o.toNat) {ms : List Nat} (hm : C.x.fits ms) {Y : Tape} {r : Nat} (hr : fill n + 1000 ≤ r)
    (hY : C.x.ans ms Y r) :
    ∃ Z k R, 1000 ≤ k ∧ r ≤ R + (fill n + 1000) ∧ ∀ j, j ≤ R → ∃ f Y', Row (levs C.p + levs C.q) f ∧ Has C.x.M Z (k + j) (R - j) Y' ∧
      Trips (C.packets + 4 ^ (levs C.p + levs C.q) * j) (app C.F (rep (6 * n + 7) [true] (C.x.tape ms Y))) (f Y') := by
  simp only [CalmC.ok, CalmC.here, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, v1⟩, v2⟩, w1, w2, w4, w5⟩, hx⟩ := h
  obtain ⟨X, Z, k0, R, -, i0, i1, i2, i3, i4, i5⟩ := C.x.sound hx ms Y r hm hY
  rw [w4] at i4
  have f0 : 4000 ≤ fill n := by unfold fill; omega
  have hf := gap_cells hn ho
  obtain ⟨t, ht⟩ : ∃ t, fill n = C.x.c + t := ⟨fill n - C.x.c, by omega⟩
  obtain ⟨Rr, hR⟩ : ∃ Rr, R - t = Rr + sends C.q + C.as.length := ⟨R - t - (sends C.q + C.as.length), by omega⟩
  obtain ⟨Y1, c1, b1⟩ := i5 t (by omega)
  rw [hR] at b1
  obtain ⟨Y2, k2, c2, b2, e2⟩ := has_resp i1 (b := C.b) C.as b1 (by omega)
  obtain ⟨Y3, k3, c3, b3, e3⟩ := has_respP i1 C.q b2 (by omega)
  rw [← ht] at c1
  have a3 := erase_pack h3 v1 i4 c1 c2
  obtain ⟨f1, r3, k1⟩ := exec_cost _ _ _ h2 (quiet_resp _ h1 (rep (20 + (4 * fill n + 4 + zOf C.o)) [true] (C.x.tape ms Y)))
  refine ⟨Z, k3, Rr, by omega, by omega, fun j hj => ?_⟩
  obtain ⟨Y4, d1, d2⟩ := has_trips i1 j (R := Rr - j) (by rwa [Nat.sub_add_cancel hj]) (by omega)
  obtain ⟨f2, r4, k3'⟩ := (any_calm v2 rfl c3).2 d1
  obtain ⟨f3, r5, k4⟩ := r3.trips (Trips.add (Trips.one ⟨_, (app_app ..).symm, a3⟩) k3')
  refine ⟨_, Y4, r5.comp r4, d2, ?_⟩
  rw [hf, rep_add, ← app_ones, app_app]
  have k5 := Trips.add k1 k4
  have e : C.packets + 4 ^ (levs C.p + levs C.q) * j = cost C.p + 4 ^ levs C.p * (1 + ((⟨C.q, .calm⟩ : Plan).packets + 4 ^ levs C.q * j)) := by
    simp only [CalmC.packets, Plan.packets, Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [e]; exact k5

theorem calm_step {C : CalmC} (h : (C.here && C.x.never) = true) (hx : C.x.ok = true) : (C.ok && C.x.never) = true := by
  simp only [CalmC.ok, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1, hx⟩, h.2⟩

theorem twice_step {C : TwiceC} {K : Kind} (h : (C.here && C.fine && K.ok C.v.e.C && C.x.never) = true) (hx : C.x.ok = true) :
    (C.ok && C.fine && K.ok C.v.e.C && C.x.never) = true := by
  simp only [TwiceC.ok, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1, hx⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

end H60438

#print axioms H60438.twice_stock
#print axioms H60438.twice_lasts
#print axioms H60438.calm_lasts
