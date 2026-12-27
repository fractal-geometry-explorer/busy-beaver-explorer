import AnyStock
import AnyGap

/-!
# How every new stock is used up: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  A gap leaves a new stock w^m with some string C right of it.  These strings are all different, like the strings left of the gaps.  AnyStock.lean has two kinds of
rounds in which a stock is used up (`roundA`: 11 words for 2 levels, `roundB`: 27 words for 4 levels).  Here a procedure follows the carries from any string C to one of the two.

* `bounce`: a packet that crosses the stock several times in one carry.
* `lprog`, `lprog_sound`: programs of carries with such crossings, checked by a run, for a stock of any length.
* `startOf`: works out the program for a string C.
* `lifeA`, `lifeB`: if the program of C ends at the bottom of a kind of round, then r rounds follow, for every r, and the packets needed grow like 4^(2 r) or 4^(4 r).
* `life_gap`: a gap long enough to use up a stock of m words has more than 4^(2 r) / 4 cells, with r about m / 11.
* `any_stock2`: the case of AnyGap.lean in which the carry that makes the stock crosses it before it comes back.
* `right_ends_ok`: the strings C seen so far all end in one of the two rounds.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## A packet that crosses the stock several times -/

/-- The head comes back over the stock with Y right of it and meets k words on its way.  It leaves with the string D, or it turns and crosses the stock again. -/
def bnc : List Nat → List Bool → Option (List Bool)
  | [], _ => none
  | k :: ks, Y => match lrun trans 20000 0 (Wr k) Y .C with
    | some (.exR _ l .D) => if ks = [] ∧ l = l.dropLast ++ [true] then some l.dropLast else none
    | some (.exL _ r .A) => (splitPre (true :: cA) r).bind (bnc ks)
    | _ => none

theorem wr_wL (j : Nat) (B : Tape) : cons true (rep j wr (app tl B)) = rep (j + 1) wL B := by
  have e := rep_rotate j [true] wr wL rfl
  show app [true] (rep j wr (app tl B)) = _
  rw [e]
  show rep j wL (app wL B) = rep (j + 1) wL B
  rw [rep_app_comm]

theorem bounce : ∀ (ks : List Nat) {Y D : List Bool}, bnc ks Y = some D → ∀ (j : Nat) {B B' : Tape}, Fars ks.length B B' → ∀ R,
    ∃ s, steps s (lcfg (rep (ks.sum + j) wL B) (app cA (app Y R)) .A) = some ⟨app D (rep (j + ks.length) wL B'), R, .D⟩
  | [], Y, D, h, _, _, _, _, _ => by cases h
  | k :: ks, Y, D, h, j, B, B', hB, R => by
    obtain ⟨B1, h1, h2⟩ := hB
    obtain ⟨s1, e1⟩ := cA_lcfg (h1 ((k :: ks).sum + j) (app Y R)) (by simp)
    unfold bnc at h
    split at h
    · rename_i n l hr
      split at h
      · rename_i hc
        obtain ⟨rfl, hl⟩ := hc
        cases h
        have hh : B1 = B' := h2
        subst hh
        have s2 := lrun_sound trans 20000 0 _ _ _ _ hr (rep j wr (app tl B1)) R
        rw [app_Wr, ← rep_add] at s2
        rw [hl, ← app_app, show app [true] (rep j wr (app tl B1)) = rep (j + 1) wL B1 from wr_wL j B1] at s2
        exact ⟨_, steps_seq trans e1 s2⟩
      · cases h
    · rename_i n r hr
      obtain ⟨Y2, h3, h⟩ := Option.bind_eq_some_iff.mp h
      have s2 := lrun_sound trans 20000 0 _ _ _ _ hr (rep (ks.sum + j) wr (app tl B1)) R
      rw [app_Wr, ← rep_add, splitPre_sound _ _ _ h3, ← app_app] at s2
      obtain ⟨s3, e3⟩ := bounce ks h (j + 1) h2 R
      have e4 : TM.step trans (lcfg (rep (ks.sum + (j + 1)) wL B1) (app cA (app Y2 R)) .A) =
          some (lcfg (rep (ks.sum + j) wr (app tl B1)) (app (true :: cA) (app Y2 R)) .A) := by
        rw [show ks.sum + (j + 1) = ks.sum + j + 1 by omega, ← wr_wL]; rfl
      have e5 : ∃ s, steps s (lcfg (rep (ks.sum + j) wr (app tl B1)) (app (true :: cA) (app Y2 R)) .A) =
          some ⟨app D (rep (j + 1 + ks.length) wL B'), R, .D⟩ := by
        match s3, e3 with
        | 0, h => simp [steps, TM.steps, lcfg] at h
        | s + 1, h =>
          refine ⟨s, ?_⟩
          exact (steps_succ_of_step trans s e4).symm.trans h
      obtain ⟨s5, e5⟩ := e5
      rw [show (k :: ks).sum + j = k + (ks.sum + j) by rw [List.sum_cons]; omega] at e1 ⊢
      rw [show j + (k :: ks).length = j + 1 + ks.length by rw [List.length_cons]; omega]
      exact ⟨_, steps_seq trans (steps_seq trans e1 s2) e5⟩
    · cases h

/-! ## Programs -/

/-- `run`: carries that stay in the bottom and the first a words; b words are given back.  `far`: a carry that crosses the stock, as often as `ks` is long; the first a words count as a part of
the bottom. -/
inductive LOp where
  | run (p : List Op) (a : Nat) (D : List Bool) (b : Nat)
  | far (a : Nat) (Y : List Bool) (ks : List Nat) (D : List Bool)

/-- What a program makes of the bottom S when n words are certainly there: the bottom, the words, the new levels and the crossings. -/
def lprog : List LOp → List Bool → Nat → Option (List Bool × Nat × Nat × Nat)
  | [], S, n => some (S, n, 0, 0)
  | .run p a D b :: l, S, n =>
    if a ≤ n ∧ p.all quiet = true ∧ exec p (S ++ Wn a) = some (D ++ Wn b) then
      (lprog l D (n - a + b)).map fun x => (x.1, x.2.1, levs p + x.2.2.1, x.2.2.2)
    else none
  | .far a Y ks D :: l, S, n => (splitPre uL (S ++ Wn a)).bind fun S0 =>
    if a + ks.sum ≤ n ∧ isA (lrun trans 20000 0 S0 pk .E) (cA ++ Y) = true ∧ bnc ks Y = some D then
      (lprog l D (n - a - ks.sum + ks.length)).map fun x => (x.1, x.2.1, x.2.2.1, ks.length + x.2.2.2)
    else none

theorem isA_sound {l r r' : List Bool} {q : St} (h : isA (lrun trans 20000 0 l r q) r' = true) (L R : Tape) :
    ∃ s, steps s ⟨app l L, app r R, q⟩ = some (lcfg L (app r' R) .A) := by
  unfold isA at h; split at h
  · rename_i n r1 e
    have hr := eq_of_beq h; subst hr
    exact ⟨_, lrun_sound trans 20000 0 _ _ _ _ e L R⟩
  · cases h

theorem lprog_sound : ∀ (l : List LOp) {S S' : List Bool} {n n' v c : Nat}, lprog l S n = some (S', n', v, c) →
    ∀ (m : Nat) {B B' : Tape}, Fars c B B' →
    ∃ t f, Row v f ∧ Trips t (app S (rep (m + n) wL B)) (f (app S' (rep (m + n') wL B')))
  | [], S, S', n, n', v, c, h, m, B, B', hB => by
    simp only [lprog, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    cases hB; exact ⟨0, id, .nil, rfl⟩
  | .run p a D b :: l, S, S', n, n', v, c, h, m, B, B', hB => by
    unfold lprog at h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨t1, f1, r1, k1⟩ := exec_sound _ _ _ h3 (quiet_resp _ h2 (rep (m + (n - a)) wL B))
      obtain ⟨t2, f2, r2, k2⟩ := lprog_sound l hx m hB
      rw [← app_app, ← app_app, app_Wn, app_Wn, ← rep_add, ← rep_add, show a + (m + (n - a)) = m + n by omega,
        show b + (m + (n - a)) = m + (n - a + b) by omega] at k1
      obtain ⟨f3, r3, k3⟩ := r1.trips k2
      exact ⟨t1 + 4 ^ levs p * t2, _, r3.comp r2, Trips.add k1 k3⟩
    · cases h
  | .far a Y ks D :: l, S, S', n, n', v, c, h, m, B, B', hB => by
    unfold lprog at h
    obtain ⟨S0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨x, hx, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨B1, hB1, hB2⟩ := Fars.split hB
      obtain ⟨t2, f2, r2, k2⟩ := lprog_sound l hx m hB2
      refine ⟨1 + t2, f2, r2, Trips.add (Trips.one ⟨app S0 (rep (ks.sum + (m + (n - a - ks.sum))) wL B), ?_, fun R => ?_⟩) k2⟩
      · rw [app_app, ← splitPre_sound _ _ _ h0, ← app_app, app_Wn, ← rep_add]; congr 2; omega
      · obtain ⟨s1, e1⟩ := isA_sound h2 (rep (ks.sum + (m + (n - a - ks.sum))) wL B) R
        obtain ⟨s2, e2⟩ := bounce ks h3 (m + (n - a - ks.sum)) hB1 R
        rw [← app_app] at e1
        rw [show m + (n - a - ks.sum) + ks.length = m + (n - a - ks.sum + ks.length) by omega] at e2
        exact ⟨_, steps_seq trans e1 e2⟩
    · cases h

/-! ## Rounds for ever -/

/-- **A stock that comes to the first kind of round** gives r rounds, for every r: 11 words and one crossing for 2 levels. -/
theorem lifeA {l : List LOp} {C : List Bool} {n w v c : Nat} (h : lprog l C n = some (BL 0, w, v, c)) (r m : Nat) {B B' : Tape} (hB : Fars (c + r) B B') :
    ∃ t f, 4 ^ (2 * r) ≤ 16 * t + 1 ∧ Row (v + 2 * r) f ∧
      Trips t (app C (rep (11 * r + (m + 9) + n) wL B)) (f (app (BL 0) (rep (m + w + 9) wL B'))) := by
  obtain ⟨B1, h1, h2⟩ := Fars.split hB
  obtain ⟨t1, f1, r1, k1⟩ := lprog_sound l h (11 * r + (m + 9)) h1
  obtain ⟨t2, f2, g2, r2, k2⟩ := roundsA r (m + w) h2
  rw [show 11 * r + (m + 9) + w = 11 * r + (m + w + 9) by omega] at k1
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  refine ⟨t1 + 4 ^ v * t2, _, ?_, r3.comp r2, Trips.add k1 k3⟩
  have := Nat.mul_le_mul (Nat.one_le_pow v 4 (by omega)) (Nat.le_refl t2)
  omega

/-- **A stock that comes to the second kind of round** gives r rounds, for every r: 27 words and 5 crossings for 4 levels. -/
theorem lifeB {l : List LOp} {C : List Bool} {n w v c : Nat} (h : lprog l C n = some (botB, w, v, c)) (r m : Nat) {B B' : Tape} (hB : Fars (c + 5 * r) B B') :
    ∃ t f, 4 ^ (4 * r) ≤ 256 * t + 1 ∧ Row (v + 4 * r) f ∧
      Trips t (app C (rep (27 * r + m + n) wL B)) (f (app botB (rep (m + w) wL B'))) := by
  obtain ⟨B1, h1, h2⟩ := Fars.split hB
  obtain ⟨t1, f1, r1, k1⟩ := lprog_sound l h (27 * r + m) h1
  obtain ⟨t2, f2, g2, r2, k2⟩ := roundsB r (m + w) h2
  rw [Nat.add_assoc (27 * r) m w] at k1
  obtain ⟨f3, r3, k3⟩ := r1.trips k2
  refine ⟨t1 + 4 ^ v * t2, _, ?_, r3.comp r2, Trips.add k1 k3⟩
  have := Nat.mul_le_mul (Nat.one_le_pow v 4 (by omega)) (Nat.le_refl t2)
  omega

/-! ## The program of a string, computed -/

/-- The words w at the end of S, and the rest. -/
def stripW (S : List Bool) : Nat × List Bool :=
  let rec go : Nat → List Bool → Nat × List Bool
    | 0, r => (0, r)
    | n + 1, r => match splitPre wL.reverse r with
      | some r' => ((go n r').1 + 1, (go n r').2)
      | none => (0, r)
  let x := go S.length S.reverse
  (x.1, x.2.reverse)

/-- Takes levels and inert strings off, as long as there are any. -/
def peels : Nat → List Bool → List Op × List Bool
  | 0, S => ([], S)
  | n + 1, S => match peel S with
    | some (o, S') => let x := peels n S'; (o :: x.1, x.2)
    | none => ([], S)

/-- One carry that stays in the bottom S or in the first twelve words of the stock. -/
def quietOf (S : List Bool) : Option (LOp × List Bool) :=
  (exec [.go [] 0] (S ++ Wn 12)).map fun S1 =>
    let x := peels 9 S1
    let y := stripW x.2
    (.run (.go [] 0 :: x.1) 12 y.2 y.1, y.2)

/-- The least numbers of words that let the head come back over the stock with Y right of it, for f crossings at most. -/
def ksOf : Nat → List Bool → Option (List Nat)
  | 0, _ => none
  | f + 1, Y => (List.range 13).findSome? fun k => match lrun trans 20000 0 (Wr k) Y .C with
    | some (.exR _ _ .D) => if (bnc [k] Y).isSome then some [k] else none
    | some (.exL _ r .A) => ((splitPre (true :: cA) r).bind (ksOf f)).map (k :: ·)
    | _ => none

/-- A carry that crosses the stock. -/
def farOf (a : Nat) (S : List Bool) : Option (LOp × List Bool) := (splitPre uL (S ++ Wn a)).bind fun S0 =>
  match lrun trans 20000 0 S0 pk .E with
  | some (.exL _ r' .A) => (splitPre cA r').bind fun Y => (ksOf 4 Y).bind fun ks => (bnc ks Y).map fun D => (.far a Y ks D, D)
  | _ => none

/-- The carries from the bottom S to one of the two rounds, n of them at most. -/
def startP : Nat → List Bool → List LOp
  | 0, _ => []
  | n + 1, S => if S = BL 0 ∨ S = botB then [] else
    match (quietOf S).orElse fun _ => (List.range 5).findSome? fun a => farOf a S with
    | some (o, D) => o :: startP n D
    | none => []

/-- What becomes of a new stock with the string C right of it, if it has at least 100 words: the kind of round (0 or 1), the words that are left of these 100 when the rounds start,
the new levels and the crossings. -/
def startOf (n : Nat) (C : List Bool) : Option (Nat × Nat × Nat × Nat) := match lprog (startP n C) C 100 with
  | some (S, w, v, c) => if S = BL 0 then some (0, w, v, c) else if S = botB then some (1, w, v, c) else none
  | none => none

theorem startOf_A {n : Nat} {C : List Bool} {w v c : Nat} (h : startOf n C = some (0, w, v, c)) : lprog (startP n C) C 100 = some (BL 0, w, v, c) := by
  unfold startOf at h
  split at h
  · rename_i S w' v' c' e
    split at h
    · rename_i hS; subst hS
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; exact e
    · split at h <;> simp at h
  · cases h

theorem startOf_B {n : Nat} {C : List Bool} {w v c : Nat} (h : startOf n C = some (1, w, v, c)) : lprog (startP n C) C 100 = some (botB, w, v, c) := by
  unfold startOf at h
  split at h
  · rename_i S w' v' c' e
    split at h
    · simp at h
    · split at h
      · rename_i hS; subst hS
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; exact e
      · simp at h
  · cases h

/-- **A gap that a stock outlives.**  C is the string right of the new stock.  A stock of 11 r + m + 109 words still has more than m words after a way through a gap of
more than 4^(2 r) / 4 cells. -/
theorem life_gap {k : Nat} {C : List Bool} {w v c : Nat} (h : startOf k C = some (0, w, v, c)) (r m : Nat) {B B' : Tape} (hB : Fars (c + r) B B') (z : Nat) (R : Tape) :
    ∃ t s f, 4 ^ (2 * r) ≤ 16 * t + 1 ∧ Row (v + 2 * r) f ∧ steps s ⟨app tailD (app C (rep (11 * r + (m + 9) + 100) wL B)), z1 (4 * t + 4 + z) R, .D⟩ =
      some ⟨app tailD (f (app (BL 0) (rep (m + w + 9) wL B'))), z1 (4 + z) R, .D⟩ := by
  obtain ⟨t, f, g, r1, k1⟩ := lifeA (startOf_A h) r m hB
  obtain ⟨s, _, e⟩ := gap_trips k1 z R
  exact ⟨t, s, f, g, r1, e⟩

/-! ## A block that is converted and crossed in one carry -/

/-- `any_stock` for a carry that converts the block and then crosses the new stock, as often as `ks` is long, before it comes back. -/
structure End2 where
  (prog : List Op) (as : List Nat) (s F : List Bool) (j : Nat) (Y : List Bool) (ks : List Nat) (C : List Bool)

def End2.ok (P : End2) (S : List Bool) : Bool :=
  exec P.prog S == some (uL ++ P.s) && runF P.as P.s pk .E == some P.F && isA (lrun trans 20000 0 (Wn P.j) P.F .D) (cA ++ P.Y) && bnc P.ks P.Y == some P.C

theorem any_stock2 {P : End2} {S : List Bool} (h : P.ok S = true) {m : Nat} {Y Y1 Y2 Y3 Y4 B : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespP P.prog Y Y1) (h1 : Resp P.as 0 Y1 Y2) (h2 : ConvT (P.ks.sum + m + P.j) Y2 (app lit Y3)) (h3 : runS b as lit Z12 .D = some e)
    (h4 : Resp as b Y3 Y4) (hB : Fars P.ks.length (app e Y4) B) :
    ∃ f, Row (levs P.prog) f ∧ Trips (cost P.prog + 4 ^ levs P.prog) (app S Y) (f (app P.C (rep (m + P.ks.length) wL B))) := by
  simp only [End2.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  have v : V (app P.s Y1) (app P.C (rep (m + P.ks.length) wL B)) := by
    intro R
    obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ k2 h1 R
    obtain ⟨n2, s2⟩ := h2.run (app P.F R)
    obtain ⟨n3, s3⟩ := runS_sound b as lit Z12 .D e h3 h4 (rep (P.ks.sum + m + P.j) cw (app P.F R))
    obtain ⟨n4, s4⟩ := cross_cw (P.ks.sum + m + P.j) (app e Y4) (app P.F R)
    obtain ⟨n5, s5⟩ := isA_sound k3 (rep (P.ks.sum + m) wL (app e Y4)) R
    rw [app_Wn, ← rep_add, Nat.add_comm P.j, ← app_app] at s5
    obtain ⟨n6, s6⟩ := bounce P.ks k4 m hB R
    exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s1 s2) s3) s4) s5) s6⟩
  obtain ⟨f, r, t⟩ := exec_cost _ _ _ k1 h0
  obtain ⟨f2, r2, t2⟩ := r.trips (Trips.one ⟨_, (app_app _ _ _).symm, v⟩)
  rw [Nat.mul_one] at t2
  exact ⟨f2, r2, Trips.add t t2⟩

/-- The end of this kind for a string S that `planOf` leaves. -/
def end2Of (S : List Bool) : Option End2 := (splitPre uL S).bind fun s => (ask 60 s pk .E).bind fun
  | (as, none) => (runF as s pk .E).bind fun F => (List.range 13).findSome? fun j =>
    match lrun trans 20000 0 (Wn j) F .D with
    | some (.exL _ r .A) => (splitPre cA r).bind fun Y => (ksOf 4 Y).bind fun ks => (bnc ks Y).map fun C => ⟨[], as, s, F, j, Y, ks, C⟩
    | _ => none
  | _ => none

end H60438
