import Machine
import TM.MapOrbit

/-!
# 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA: the counter counts to its maximum

The tape right of the wall is a counter in base 4 with digits -1, 0, 1, 2 and a lazy carry 3.  This file proves
`count_max`: from any state that satisfies the invariant `Inv`, with enough blank cells to the right, the counter
runs to its maximum (every digit 2, the lowest 1), however long that takes.  The proof is busycoq's `count_maxQ`
(`verify/PR_TranslatedCounter.v`, translated counter), carried over to Lean and to the tops this machine has:

* a digit is a word on the tape read outward from the head (`Rl`), and `Rec` is the machine at the low end;
* the way out turns every digit into another code (`Er`), the turn at the wall adds three cells to the wall, and the
  way back (`pass`) decodes the digits one by one; at a digit 3 it moves the carry one place up (`RP`);
* one increment adds 1 to the value `wv` and uses two blank cells (`inc`);
* the invariant and the value fix the digits at the maximum (`max_unique`).
-/

namespace H164904

open TM

/-! ## Digits -/

/-- The digits -1, 0, 1, 2 and the pending carry 3. -/
inductive Dg where
  | m | o | i | t | h
  deriving DecidableEq, Repr

open Dg

/-- The next digit. -/
def sc : Dg → Dg
  | m => o | o => i | i => t | t => h | h => h

/-- A digit as the way back meets it. -/
def bt : Dg → List Bool
  | m => [true, true, true, true, true, false]
  | o => [true, true, true, true, true]
  | i => [true, true, false, true, true, true, false]
  | t => [true, true, false, true, true, true]
  | h => [true, true, false, false, true, true, true, false]

/-- A digit as the way back leaves it, nearest cell first. -/
def dec : Dg → List Bool
  | m => [true, true, false, true, true, false, true]
  | o => [true, false, true, true, false, true]
  | i => [true, true, false, true, true, true, false, true]
  | t => [true, false, true, true, true, false, true]
  | h => [true, true, false, true, true, true, true, false, true]

/-- A digit at rest, nearest cell first. -/
def Rl : Dg → List Bool
  | m => [true, true, true, false, true, true, false]
  | o => [true, true, false, true, true, false]
  | i => [true, true, true, false, true, true, true, false]
  | t => [true, true, false, true, true, true, false]
  | h => [true, true, true, false, true, true, true, true, false]

/-- A digit after the way out. -/
def Er : Dg → List Bool
  | m => [true, true, true, false, true, true, true]
  | o => [true, true, true, true, true, true]
  | i => [false, true, true, true, false, true, true, true]
  | t => [false, true, true, true, true, true, true]
  | h => [false, false, true, true, true, false, true, true, true]

def z4 : List Bool := [false, false, false, false]
def one2 : List Bool := [true, true]
def one3 : List Bool := [true, true, true]
def one7 : List Bool := [true, true, true, true, true, true, true]

/-- The top of the counter: a digit 1, a digit 2 or none of its own. -/
inductive Top where
  | d1 | d2 | lone
  deriving DecidableEq, Repr

/-- The top on the way back, next to the wall. -/
def TB : Top → List Bool
  | .d1 => [true, true, false, true, true, true, false, false]
  | .d2 => [true, false, true, true, true, false, false]
  | .lone => [true, true, false, false]

/-- The top at rest. -/
def base (p : Top) : List Bool := true :: TB p

/-- The low end after the way out, for the lowest digits 1 and 3. -/
def Zl : Dg → List Bool
  | h => false :: false :: one7
  | _ => false :: one7

/-- Digits decoded so far, the last one nearest. -/
def decs : List Dg → Tape → Tape
  | [], L => L
  | d :: ds, L => decs ds (app (dec d) L)

/-- Digits at rest, the first one nearest. -/
def rest : List Dg → Tape → Tape
  | [], L => L
  | d :: ds, L => app (Rl d) (rest ds L)

/-- Digits after the way out, the first one farthest. -/
def ers : List Dg → List Bool
  | [] => []
  | d :: ds => ers ds ++ Er d

/-- Digits still to be decoded, the first one nearest. -/
def bts : List Dg → List Bool
  | [] => []
  | d :: ds => bt d ++ true :: bts ds

/-- `n` ones on the left. -/
def ones (n : Nat) (L : Tape) : Tape := rep n [true] L

/-- The counter at rest: top `p`, digits `ws` (highest first), lowest digit `d`; the head is at its low end. -/
def Rec (L : Tape) (p : Top) (ws : List Dg) (d : Dg) (R : Tape) : Config :=
  ⟨app [true, false] (app (Rl d) (rest ws.reverse (app (base p) L))), R, .C⟩

/-! ## Words -/

theorem ers_append (a b : List Dg) : ers (a ++ b) = ers b ++ ers a := by
  induction a with
  | nil => simp [ers]
  | cons d a ih => simp [ers, ih]

theorem ers_bts (ds : List Dg) : one2 ++ ers ds.reverse = bts ds ++ one2 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h : one2 ++ Er d = bt d ++ true :: one2 := by cases d <;> rfl
    rw [List.reverse_cons, ers_append, show ers [d] = Er d from rfl, ← List.append_assoc, h]
    show bt d ++ (true :: one2) ++ ers ds.reverse = (bt d ++ true :: bts ds) ++ one2
    simp only [List.append_assoc, List.cons_append]
    rw [ih]

theorem decs_append (a b : List Dg) (L : Tape) : decs (a ++ b) L = decs b (decs a L) := by
  induction a generalizing L with
  | nil => rfl
  | cons d a ih => exact ih _

theorem rest_append (a b : List Dg) (L : Tape) : rest (a ++ b) L = rest a (rest b L) := by
  induction a with
  | nil => rfl
  | cons d a ih => exact congrArg (app (Rl d)) ih

theorem decs_rest (ds : List Dg) : ∀ L : Tape, cons true (decs ds L) = rest ds.reverse (cons true L) := by
  induction ds with
  | nil => intro L; rfl
  | cons d ds ih =>
    intro L
    show cons true (decs ds (app (dec d) L)) = _
    rw [ih, List.reverse_cons, rest_append]
    congr 1
    cases d <;> rfl

theorem ones_add (a b : Nat) (L : Tape) : ones a (ones b L) = ones (a + b) L := (rep_add a b [true] L).symm

theorem app_one3 (L : Tape) : app one3 L = ones 3 L := rfl

/-! ## The bounded moves -/

theorem mv_decode (d : Dg) (hd : d ≠ h) (L R : Tape) :
    Star trans ⟨L, app (bt d) (cons true R), .C⟩ ⟨app (dec d) L, R, .C⟩ := by
  cases d
  · exact ⟨11, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨11, rfl⟩
  · exact absurd rfl hd

theorem mv_erase (d : Dg) (L R : Tape) :
    Star trans ⟨app (Rl d) L, app z4 R, .A⟩ ⟨L, app z4 (app (Er d) R), .A⟩ := by
  cases d
  · exact ⟨23, rfl⟩
  · exact ⟨22, rfl⟩
  · exact ⟨24, rfl⟩
  · exact ⟨23, rfl⟩
  · exact ⟨25, rfl⟩

theorem mv_turn (p : Top) (L R : Tape) :
    Star trans ⟨app (base p) L, app z4 R, .A⟩ ⟨app (TB p) (app one3 L), app one2 R, .C⟩ := by
  cases p
  · exact ⟨52, rfl⟩
  · exact ⟨50, rfl⟩
  · exact ⟨34, rfl⟩

theorem mv_fast (d : Dg) (hd : d = o ∨ d = t) (L R : Tape) :
    Plus trans ⟨app [true, false] (app (Rl d) L), cons false (cons false R), .C⟩
      ⟨app [true, false] (app (Rl (sc d)) L), R, .C⟩ := by
  rcases hd with rfl | rfl <;> exact ⟨21, rfl⟩

theorem mv_low (d : Dg) (hd : d = i ∨ d = h) (L R : Tape) :
    Plus trans ⟨app [true, false] (app (Rl d) L), cons false (cons false R), .C⟩ ⟨L, app z4 (app (Zl d) R), .A⟩ := by
  rcases hd with rfl | rfl
  · exact ⟨21, rfl⟩
  · exact ⟨22, rfl⟩

theorem mv_exit1 (L R : Tape) :
    Star trans ⟨L, app one2 (app (Zl i) R), .C⟩ ⟨app [true, false] (app (Rl t) (cons true L)), R, .C⟩ := ⟨16, rfl⟩

theorem mv_exit3 (d : Dg) (hd : d = o ∨ d = t) (L R : Tape) :
    Star trans ⟨app (dec d) L, app one2 (app (Zl h) R), .C⟩
      ⟨app [true, false] (app (Rl o) (app (Rl (sc d)) (cons true L))), R, .C⟩ := by
  rcases hd with rfl | rfl <;> exact ⟨31, rfl⟩

theorem mv_trig (d : Dg) (hd : d = m ∨ d = i) (L R : Tape) :
    Star trans ⟨app (dec d) L, app one2 (app (Zl h) R), .C⟩
      ⟨cons true L, app z4 (app (Er (sc d)) (app one7 R)), .A⟩ := by
  rcases hd with rfl | rfl
  · exact ⟨20, rfl⟩
  · exact ⟨21, rfl⟩

theorem mv_exit9 (L R : Tape) :
    Star trans ⟨L, app one2 (app one7 R), .C⟩ ⟨app [true, false] (app (Rl o) (cons true L)), R, .C⟩ := ⟨15, rfl⟩

theorem mv_fire (d : Dg) (hd : d = o ∨ d = t) (L R : Tape) :
    Star trans ⟨app (dec d) L, app (bt h) (cons true R), .C⟩ ⟨app (dec m) (app (dec (sc d)) L), R, .C⟩ := by
  rcases hd with rfl | rfl <;> exact ⟨27, rfl⟩

theorem mv_back (d : Dg) (hd : d = m ∨ d = i) (L R : Tape) :
    Star trans ⟨app (dec d) L, app (bt h) R, .C⟩
      ⟨cons true L, app z4 (app (Er (sc d)) (app [true, true, true, false] R)), .A⟩ := by
  rcases hd with rfl | rfl
  · exact ⟨20, rfl⟩
  · exact ⟨21, rfl⟩

/-! ## The way out and the way back -/

theorem out (ds : List Dg) : ∀ L R : Tape,
    Star trans ⟨rest ds L, app z4 R, .A⟩ ⟨L, app z4 (app (ers ds) R), .A⟩ := by
  induction ds with
  | nil => intro L R; exact Star.refl _
  | cons d ds ih =>
    intro L R
    have h1 := mv_erase d (rest ds L) R
    have h2 := ih L (app (Er d) R)
    rw [show app (ers (d :: ds)) R = app (ers ds) (app (Er d) R) from (app_app _ _ _).symm]
    exact h1.trans h2

/-- Out over all digits, the turn at the wall, and the first two ones of the way back. -/
theorem outTurn (p : Top) (ds : List Dg) (L R : Tape) :
    Star trans ⟨rest ds.reverse (app (base p) L), app z4 R, .A⟩
      ⟨app (TB p) (ones 3 L), app (bts ds) (app one2 R), .C⟩ := by
  have h1 := (out ds.reverse (app (base p) L) R).trans (mv_turn p L (app (ers ds.reverse) R))
  rw [app_app one2, ers_bts, ← app_app] at h1
  exact h1

/-- The way back over the digits: `RP rout ds n rout'` says that with the digits `rout` decoded (last first) and
`ds` to come, it ends with `rout'`, having added `n` ones to the wall. -/
inductive RP : List Dg → List Dg → Nat → List Dg → Prop
  | nil (r) : RP r [] 0 r
  | can {r d ds n r'} : d ≠ h → RP (d :: r) ds n r' → RP r (d :: ds) n r'
  | fire {r d ds n r'} : (d = o ∨ d = t) → RP (m :: sc d :: r) ds n r' → RP (d :: r) (h :: ds) n r'
  | trig {r d ds n1 r2 n2 r'} : (d = m ∨ d = i) → RP [] (sc d :: r).reverse n1 r2 → RP r2 (m :: ds) n2 r' →
      RP (d :: r) (h :: ds) (n2 + (n1 + 3)) r'

theorem pass (p : Top) {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') : ∀ W R : Tape,
    Star trans ⟨decs r.reverse (app (TB p) W), app (bts ds) R, .C⟩
      ⟨decs r'.reverse (app (TB p) (ones n W)), R, .C⟩ := by
  induction hr with
  | nil r => intro W R; exact Star.refl _
  | @can r d ds n r' hd _ ih =>
    intro W R
    have h1 := mv_decode d hd (decs r.reverse (app (TB p) W)) (app (bts ds) R)
    have h2 := ih W R
    rw [List.reverse_cons, decs_append] at h2
    rw [show app (bts (d :: ds)) R = app (bt d) (cons true (app (bts ds) R)) by simp [bts, ← app_app]]
    exact h1.trans h2
  | @fire r d ds n r' hd _ ih =>
    intro W R
    have h1 := mv_fire d hd (decs r.reverse (app (TB p) W)) (app (bts ds) R)
    have h2 := ih W R
    simp only [List.reverse_cons, decs_append] at h2 ⊢
    rw [show app (bts (h :: ds)) R = app (bt h) (cons true (app (bts ds) R)) by simp [bts, ← app_app]]
    exact h1.trans h2
  | @trig r d ds n1 r2 n2 r' hd _ _ ih1 ih2 =>
    intro W R
    have h1 := mv_back d hd (decs r.reverse (app (TB p) W)) (cons true (app (bts ds) R))
    rw [decs_rest, List.reverse_reverse] at h1
    have h2 := outTurn p r.reverse W (app (Er (sc d)) (app [true, true, true, false] (cons true (app (bts ds) R))))
    rw [List.reverse_reverse] at h2
    have e : app (bts r.reverse) (app one2 (app (Er (sc d)) (app [true, true, true, false] (cons true (app (bts ds) R)))))
        = app (bts (sc d :: r).reverse) (app (bts (m :: ds)) R) := by
      have q1 := ers_bts r.reverse
      have q2 := ers_bts (sc d :: r).reverse
      rw [List.reverse_reverse] at q1 q2
      rw [app_app, ← q1, app_app]
      rw [show (one2 ++ ers r) ++ Er (sc d) = one2 ++ ers (sc d :: r) by simp [ers], q2, ← app_app]
      simp only [bts, bt, ← app_app]; rfl
    rw [e] at h2
    have h3 := ih1 (ones 3 W) (app (bts (m :: ds)) R)
    have h4 := ih2 (ones n1 (ones 3 W)) R
    rw [ones_add] at h3
    rw [ones_add, ones_add] at h4
    simp only [List.reverse_cons, decs_append]
    rw [show app (bts (h :: ds)) R = app (bt h) (cons true (app (bts ds) R)) by simp [bts, ← app_app]]
    exact ((h1.trans h2).trans h3).trans h4

/-! ## One increment on the tape -/

theorem rec_fast (L : Tape) (p : Top) (ws : List Dg) (d : Dg) (hd : d = o ∨ d = t) (R : Tape) :
    Plus trans (Rec L p ws d (cons false (cons false R))) (Rec L p ws (sc d) R) := mv_fast d hd _ R

theorem rec_pass (L : Tape) (p : Top) (ws : List Dg) (d : Dg) (hd : d = i ∨ d = h) {n : Nat} {r : List Dg}
    (hr : RP [] ws n r) (R : Tape) :
    Plus trans (Rec L p ws d (cons false (cons false R)))
      ⟨decs r.reverse (app (TB p) (ones n (ones 3 L))), app one2 (app (Zl d) R), .C⟩ :=
  ((mv_low d hd _ R).trans_star (outTurn p ws L (app (Zl d) R))).trans_star
    (pass p hr (ones 3 L) (app one2 (app (Zl d) R)))

theorem rest_top (r : List Dg) (p : Top) (W : Tape) :
    cons true (decs r.reverse (app (TB p) W)) = rest r (app (base p) W) := by
  rw [decs_rest, List.reverse_reverse]; rfl

theorem rec_low1 (L : Tape) (p : Top) (ws : List Dg) {n : Nat} {r : List Dg} (hr : RP [] ws n r) (R : Tape) :
    Plus trans (Rec L p ws i (cons false (cons false R))) (Rec (ones (n + 3) L) p r.reverse t R) := by
  have h1 := (rec_pass L p ws i (Or.inl rfl) hr R).trans_star (mv_exit1 _ R)
  rw [rest_top, ones_add] at h1
  unfold Rec; rw [List.reverse_reverse]; exact h1

theorem rec_low3 (L : Tape) (p : Top) (ws : List Dg) {n : Nat} {d : Dg} {r : List Dg} (hd : d = o ∨ d = t)
    (hr : RP [] ws n (d :: r)) (R : Tape) :
    Plus trans (Rec L p ws h (cons false (cons false R))) (Rec (ones (n + 3) L) p (r.reverse ++ [sc d]) o R) := by
  have h1 := rec_pass L p ws h (Or.inr rfl) hr R
  rw [List.reverse_cons, decs_append] at h1
  have h2 := h1.trans_star (mv_exit3 d hd _ R)
  rw [rest_top, ones_add] at h2
  unfold Rec; rw [List.reverse_append, List.reverse_reverse]; exact h2

theorem rec_trans (L : Tape) (p : Top) (ws : List Dg) {n n2 : Nat} {d : Dg} {r r2 : List Dg} (hd : d = m ∨ d = i)
    (hr : RP [] ws n (d :: r)) (hr2 : RP [] (sc d :: r).reverse n2 r2) (R : Tape) :
    Plus trans (Rec L p ws h (cons false (cons false R))) (Rec (ones (n2 + 3 + n + 3) L) p r2.reverse o R) := by
  have h1 := rec_pass L p ws h (Or.inr rfl) hr R
  rw [List.reverse_cons, decs_append] at h1
  have h2 := h1.trans_star (mv_trig d hd _ R)
  rw [rest_top] at h2
  have h3 := outTurn p r.reverse (ones n (ones 3 L)) (app (Er (sc d)) (app one7 R))
  rw [List.reverse_reverse] at h3
  have e : app (bts r.reverse) (app one2 (app (Er (sc d)) (app one7 R)))
      = app (bts (sc d :: r).reverse) (app one2 (app one7 R)) := by
    have q1 := ers_bts r.reverse
    have q2 := ers_bts (sc d :: r).reverse
    rw [List.reverse_reverse] at q1 q2
    rw [app_app, ← q1, app_app]
    rw [show (one2 ++ ers r) ++ Er (sc d) = one2 ++ ers (sc d :: r) by simp [ers], q2, ← app_app]
  rw [e] at h3
  have h4 := pass p hr2 (ones 3 (ones n (ones 3 L))) (app one2 (app one7 R))
  have h5 := ((h2.trans_star h3).trans_star h4).trans_star (mv_exit9 _ R)
  rw [rest_top, ones_add, ones_add, ones_add] at h5
  unfold Rec; rw [List.reverse_reverse]; exact h5

/-! ## Which digit strings occur -/

/-- Reads the digits from the top: a 3 needs an earlier -1, 0 or 1 with nothing but 2s in between. -/
def scan : Bool → List Dg → Option Bool
  | s, [] => some s
  | s, t :: l => scan s l
  | true, h :: l => scan false l
  | false, h :: _ => none
  | _, m :: l => scan true l
  | _, o :: l => scan true l
  | _, i :: l => scan true l

def Ok (s : Bool) (l : List Dg) : Prop := scan s l ≠ none

theorem scan_append (X Y : List Dg) : ∀ s, scan s (X ++ Y) = (scan s X).bind (fun s' => scan s' Y) := by
  induction X with
  | nil => intro s; rfl
  | cons d X ih => intro s; cases d <;> cases s <;> simp [scan, ih]

theorem ok_true : ∀ {l : List Dg}, Ok false l → Ok true l := by
  intro l
  induction l with
  | nil => intro _; simp [Ok, scan]
  | cons d l ih => intro H; cases d <;> simp_all [Ok, scan]

theorem ok_any {s : Bool} {l : List Dg} (H : Ok false l) : Ok s l := by
  cases s
  · exact H
  · exact ok_true H

theorem ok_append {s : Bool} {X Y : List Dg} : Ok s (X ++ Y) ↔ ∃ s', scan s X = some s' ∧ Ok s' Y := by
  unfold Ok
  rw [scan_append]
  cases scan s X <;> simp

theorem ok_prefix {s : Bool} {X Y : List Dg} (H : Ok s (X ++ Y)) : Ok s X := by
  obtain ⟨s', e, _⟩ := ok_append.1 H
  simp [Ok, e]

/-- Moving a carry one place up keeps the condition. -/
theorem ok_carry {s : Bool} {X Z : List Dg} {d : Dg} (H : Ok s (X ++ d :: h :: Z)) : Ok s (X ++ sc d :: m :: Z) := by
  obtain ⟨s', e, H⟩ := ok_append.1 H
  refine ok_append.2 ⟨s', e, ?_⟩
  cases d <;> cases s' <;> simp only [Ok, scan, sc] at H ⊢ <;>
    first | exact ok_true H | exact H | exact absurd rfl H

theorem ok_stop {s : Bool} {X : List Dg} {d : Dg} (hd : d = m ∨ d = o ∨ d = i) (H : Ok s X) : Ok s (X ++ [d]) := by
  unfold Ok at *
  rw [scan_append]
  cases e : scan s X with
  | none => exact absurd e H
  | some s' => rcases hd with rfl | rfl | rfl <;> cases s' <;> simp [scan]

/-! ## The way back exists, and what it leaves -/

/-- Ones and cells a digit takes. -/
def cl : Dg → Nat
  | m => 7 | o => 6 | i => 8 | t => 7 | h => 9

def cls : List Dg → Nat
  | [] => 0
  | d :: l => cl d + cls l

def dv : Dg → Int
  | m => -1 | o => 0 | i => 1 | t => 2 | h => 3

/-- The value of the digits, highest first. -/
def wv : List Dg → Int
  | [] => 0
  | d :: l => dv d * 4 ^ l.length + wv l

theorem cls_append (X Y : List Dg) : cls (X ++ Y) = cls X + cls Y := by
  induction X with
  | nil => simp [cls]
  | cons d X ih => simp only [List.cons_append, cls, ih]; omega

theorem cls_reverse (X : List Dg) : cls X.reverse = cls X := by
  induction X with
  | nil => rfl
  | cons d X ih => rw [List.reverse_cons, cls_append, ih]; simp only [cls]; omega

theorem wv_append (X Y : List Dg) : wv (X ++ Y) = wv X * 4 ^ Y.length + wv Y := by
  induction X with
  | nil => simp [wv]
  | cons d X ih =>
    simp only [List.cons_append, wv, ih, List.length_append, Int.pow_add, Int.add_mul, Int.mul_assoc, Int.add_assoc]

theorem wv_snoc (X : List Dg) (d : Dg) : wv (X ++ [d]) = 4 * wv X + dv d := by
  rw [wv_append]; simp only [wv, List.length_cons, List.length_nil]; omega

theorem wv_carry (X Z : List Dg) (d : Dg) (hd : d ≠ h) : wv (X ++ d :: h :: Z) = wv (X ++ sc d :: m :: Z) := by
  rw [wv_append, wv_append]
  congr 1
  simp only [wv, List.length_cons, Int.pow_succ]
  cases d <;> simp only [sc, dv] <;> first | exact absurd rfl hd | omega

theorem rp_ok {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') : ∀ Y,
    Ok false (r.reverse ++ (ds ++ Y)) → Ok false (r'.reverse ++ Y) := by
  induction hr with
  | nil r => intro Y H; exact H
  | can hd _ ih => intro Y H; apply ih; simpa using H
  | fire hd _ ih =>
    intro Y H; apply ih
    have := ok_carry (X := _) (Z := _) (by simpa using H)
    simpa using this
  | trig hd _ _ ih1 ih2 =>
    intro Y H
    apply ih2
    apply ih1 (m :: _ ++ Y)
    have := ok_carry (X := _) (Z := _) (by simpa using H)
    simpa using this

theorem rp_len {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') : r'.length = r.length + ds.length := by
  induction hr with
  | nil r => rfl
  | can hd _ ih => simp only [List.length_cons] at *; omega
  | fire hd _ ih => simp only [List.length_cons] at *; omega
  | trig hd _ _ ih1 ih2 => simp only [List.length_cons, List.length_reverse, List.length_nil] at *; omega

theorem rp_cls {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') : cls r' + n = cls r + cls ds := by
  induction hr with
  | nil r => rfl
  | can hd _ ih => simp only [cls] at *; omega
  | fire hd _ ih => rcases hd with rfl | rfl <;> simp only [cls, cl, sc] at * <;> omega
  | trig hd _ _ ih1 ih2 =>
    rw [cls_reverse] at ih1
    rcases hd with rfl | rfl <;> simp only [cls, cl, sc] at * <;> omega

theorem rp_wv {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') :
    wv r'.reverse = wv (r.reverse ++ ds) := by
  induction hr with
  | nil r => simp
  | can hd _ ih => rw [ih]; simp
  | @fire r d ds n r' hd _ ih =>
    rw [ih]
    have := wv_carry r.reverse ds d (by rcases hd with rfl | rfl <;> simp)
    simpa using this.symm
  | @trig r d ds n1 r2 n2 r' hd _ _ ih1 ih2 =>
    rw [ih2, wv_append, ih1]
    have := wv_carry r.reverse ds d (by rcases hd with rfl | rfl <;> simp)
    rw [show r.reverse ++ sc d :: m :: ds = (r.reverse ++ [sc d]) ++ m :: ds by simp, wv_append (r.reverse ++ [sc d])] at this
    rw [show [].reverse ++ (sc d :: r).reverse = r.reverse ++ [sc d] by simp,
      show (d :: r).reverse ++ h :: ds = r.reverse ++ d :: h :: ds by simp]
    exact this.symm

def threes : List Dg → Nat
  | [] => 0
  | h :: l => threes l + 1
  | _ :: l => threes l

theorem rp_exists (r ds : List Dg) (H : Ok false (r.reverse ++ ds)) : ∃ n r', RP r ds n r' := by
  match ds, r with
  | [], r => exact ⟨0, r, .nil r⟩
  | h :: ds, [] => exact absurd rfl H
  | h :: ds, d :: r =>
    have Hc : Ok false (r.reverse ++ sc d :: m :: ds) := ok_carry (by simpa using H)
    by_cases h1 : d = o ∨ d = t
    · obtain ⟨n, r', hr⟩ := rp_exists (m :: sc d :: r) ds (by simpa using Hc)
      exact ⟨n, r', .fire h1 hr⟩
    · by_cases h2 : d = m ∨ d = i
      · obtain ⟨n1, r2, hr1⟩ := rp_exists [] (sc d :: r).reverse (by
          have := ok_prefix (X := r.reverse ++ [sc d]) (Y := m :: ds) (by simpa using Hc)
          simpa using this)
        have l1 := rp_len hr1
        obtain ⟨n2, r', hr2⟩ := rp_exists r2 (m :: ds) (rp_ok hr1 (m :: ds) (by simpa using Hc))
        exact ⟨_, r', .trig h2 hr1 hr2⟩
      · exfalso
        have : d = h := by cases d <;> simp_all
        subst this
        obtain ⟨s', _, H'⟩ := ok_append.1 (show Ok false (r.reverse ++ h :: h :: ds) by simpa using H)
        cases s' <;> exact H' rfl
  | m :: ds, r => obtain ⟨n, r', hr⟩ := rp_exists (m :: r) ds (by simpa using H); exact ⟨n, r', .can (by simp) hr⟩
  | o :: ds, r => obtain ⟨n, r', hr⟩ := rp_exists (o :: r) ds (by simpa using H); exact ⟨n, r', .can (by simp) hr⟩
  | i :: ds, r => obtain ⟨n, r', hr⟩ := rp_exists (i :: r) ds (by simpa using H); exact ⟨n, r', .can (by simp) hr⟩
  | t :: ds, r => obtain ⟨n, r', hr⟩ := rp_exists (t :: r) ds (by simpa using H); exact ⟨n, r', .can (by simp) hr⟩
termination_by (r.length + ds.length, threes ds, ds.length)
decreasing_by all_goals simp_wf; simp_all [threes, Prod.lex_def]; try omega

/-- After a pass a new carry may enter at the low end, unless every digit was 2. -/
theorem rp_fin {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') : Ok false (r.reverse ++ ds) →
    (∃ d, d ∈ ds ∧ d ≠ t) ∨ scan false r.reverse = some true → scan false r'.reverse = some true := by
  induction hr with
  | nil r => intro _ K; simpa using K
  | @can r d ds n r' hd _ ih =>
    intro H K
    refine ih (by simpa using H) ?_
    obtain ⟨s', e, H'⟩ := ok_append.1 H
    by_cases e2 : d = t
    · subst e2
      rcases K with ⟨x, hx, hx2⟩ | K
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd rfl hx2
        · exact Or.inl ⟨x, hx, hx2⟩
      · right; rw [List.reverse_cons, scan_append, K]; rfl
    · right; rw [List.reverse_cons, scan_append, e]
      cases d <;> cases s' <;> first | rfl | exact absurd rfl hd | exact absurd rfl e2
  | @fire r d ds n r' hd _ ih =>
    intro H _
    have Hc : Ok false (r.reverse ++ sc d :: m :: ds) := ok_carry (by simpa using H)
    refine ih (by simpa using Hc) (Or.inr ?_)
    have Hp := ok_prefix (X := r.reverse ++ [sc d]) (Y := m :: ds) (by simpa using Hc)
    rw [List.reverse_cons, scan_append, List.reverse_cons]
    cases e : scan false (r.reverse ++ [sc d]) with
    | none => exact absurd e Hp
    | some s' => cases s' <;> rfl
  | @trig r d ds n1 r2 n2 r' hd hr1 _ _ ih2 =>
    intro H _
    have Hc : Ok false (r.reverse ++ sc d :: m :: ds) := ok_carry (by simpa using H)
    exact ih2 (rp_ok hr1 (m :: ds) (by simpa using Hc)) (Or.inl ⟨m, by simp, by simp⟩)

/-! ### Digits further up that are not touched -/

theorem rp_copy {Q : List Dg} (hQ : h ∉ Q) : ∀ {r ds : List Dg} {n : Nat} {r' : List Dg},
    RP (Q.reverse ++ r) ds n r' → RP r (Q ++ ds) n r' := by
  induction Q with
  | nil => intro r ds n r' hr; exact hr
  | cons d Q ih =>
    intro r ds n r' hr
    simp only [List.mem_cons, not_or] at hQ
    exact .can (fun e => hQ.1 e.symm) (ih hQ.2 (by simpa using hr))

theorem rp_ctx {Q : List Dg} (hQ : h ∉ Q) {r ds : List Dg} {n : Nat} {r' : List Dg} (hr : RP r ds n r') :
    RP (r ++ Q.reverse) ds n (r' ++ Q.reverse) := by
  induction hr with
  | nil r => exact .nil _
  | can hd _ ih => exact .can hd ih
  | fire hd _ ih => exact .fire hd ih
  | @trig r d ds n1 r2 n2 r' hd _ _ ih1 ih2 =>
    refine .trig hd ?_ ih2
    have := rp_copy hQ (r := []) (by simpa using ih1)
    simpa using this

theorem rp_low {Q : List Dg} (hQ : h ∉ Q) {ws : List Dg} {n : Nat} {r' : List Dg} (hr : RP [] ws n r') :
    RP [] (Q ++ ws) n (r' ++ Q.reverse) := rp_copy hQ (by simpa using rp_ctx hQ hr)

/-! ## The value fixes the maximum -/

theorem pow_pos4 (n : Nat) : (1 : Int) ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; omega

theorem wv_upper (w : List Dg) : ∀ s, Ok s w → 12 * wv w ≤ 8 * (4 ^ w.length - 1) + (if s then 3 * 4 ^ w.length else 0) := by
  induction w with
  | nil => intro s _; cases s <;> simp [wv]
  | cons d w ih =>
    intro s H
    have P := pow_pos4 w.length
    simp only [wv, List.length_cons, Int.pow_succ]
    cases d <;> cases s <;> simp only [Ok, scan] at H <;>
      first
      | exact absurd rfl H
      | (have := ih _ H; simp only [dv, ite_true, ite_false, Bool.false_eq_true] at this ⊢; omega)

theorem wv_lower (w : List Dg) : -(4 ^ w.length - 1) ≤ 3 * wv w := by
  induction w with
  | nil => simp [wv]
  | cons d w ih =>
    have P := pow_pos4 w.length
    simp only [wv, List.length_cons, Int.pow_succ]
    cases d <;> simp only [dv] <;> omega

theorem max_unique : ∀ (n : Nat) (s : Bool) (w : List Dg), w.length = n + 1 → Ok s w →
    3 * wv w = 2 * 4 ^ (n + 1) - 5 → w = List.replicate n t ++ [i] := by
  intro n
  induction n with
  | zero =>
    intro s w hl _ hv
    match w, hl with
    | [d], _ => cases d <;> simp [wv, dv] at hv ⊢
  | succ n ih =>
    intro s w hl H hv
    match w, hl with
    | d :: w, hl =>
      have hw : w.length = n + 1 := by simpa using hl
      have P := pow_pos4 n
      have L := wv_lower w
      have H' : ∃ s', Ok s' w := by
        cases d <;> cases s <;> first | exact absurd rfl H | exact ⟨_, H⟩
      obtain ⟨s', H'⟩ := H'
      have U : 12 * wv w ≤ 8 * (4 ^ w.length - 1) + 3 * 4 ^ w.length := by
        have := wv_upper w s' H'
        have := pow_pos4 w.length
        cases s' <;> simp only [ite_true, ite_false, Bool.false_eq_true] at * <;> omega
      simp only [wv, hw] at hv L U
      simp only [Int.pow_succ] at hv L U
      have ht : d = t := by
        cases d <;> simp only [dv] at hv <;> first | rfl | (exfalso; omega)
      subst ht
      have := ih s' w hw H' (by simp only [dv] at hv; simp only [Int.pow_succ]; omega)
      rw [this]; rfl

/-! ## One increment -/

def lowc : Dg → Dg
  | t => h | d => d

/-- The counter's digits, lowest one apart, are a state the machine can count on from. -/
def Inv (ws : List Dg) (d : Dg) : Prop := Ok false (ws ++ [lowc d])

theorem inv_word {ws : List Dg} {d : Dg} (H : Inv ws d) : Ok false (ws ++ [d]) := by
  cases d <;> try exact H
  obtain ⟨s', e, _⟩ := ok_append.1 H
  exact ok_append.2 ⟨s', e, by cases s' <;> simp [Ok, scan]⟩

theorem inc (p : Top) (Q : List Dg) (hQ : h ∉ Q) (ws : List Dg) (d : Dg) (HI : Inv ws d) (hd : d ≠ m)
    (hc : d = i → ∃ x, x ∈ ws ∧ x ≠ t) :
    ∃ ws' d' N, (∀ L R, Plus trans (Rec L p (Q ++ ws) d (cons false (cons false R))) (Rec (ones N L) p (Q ++ ws') d' R)) ∧
      Inv ws' d' ∧ d' ≠ m ∧ ws'.length = ws.length ∧ wv (ws' ++ [d']) = wv (ws ++ [d]) + 1 ∧
      N + cls (ws' ++ [d']) = cls (ws ++ [d]) + 2 := by
  cases d with
  | m => exact absurd rfl hd
  | o =>
    refine ⟨ws, i, 0, fun L R => rec_fast L p _ o (Or.inl rfl) R, ok_stop (Or.inr (Or.inr rfl)) (ok_prefix HI), by simp, rfl, ?_, ?_⟩
    · rw [wv_snoc, wv_snoc]; simp only [dv]; omega
    · rw [cls_append, cls_append]; simp only [cls, cl]; omega
  | t =>
    refine ⟨ws, h, 0, fun L R => rec_fast L p _ t (Or.inr rfl) R, HI, by simp, rfl, ?_, ?_⟩
    · rw [wv_snoc, wv_snoc]; simp only [dv]; omega
    · rw [cls_append, cls_append]; simp only [cls, cl]; omega
  | i =>
    have H0 : Ok false ws := ok_prefix HI
    obtain ⟨n, r, hr⟩ := rp_exists [] ws H0
    have a1 := rp_len hr
    have a2 := rp_cls hr
    have a3 := rp_wv hr
    have a4 := rp_fin hr H0 (Or.inl (hc rfl))
    refine ⟨r.reverse, t, n + 3, fun L R => ?_, ?_, by simp, by simp at a1; simp [a1], ?_, ?_⟩
    · have := rec_low1 L p (Q ++ ws) (rp_low hQ hr) R
      simpa using this
    · exact ok_append.2 ⟨true, a4, by simp [Ok, scan, lowc]⟩
    · rw [wv_snoc, wv_snoc, a3]; simp only [dv, List.reverse_nil, List.nil_append]; omega
    · rw [cls_append, cls_append, cls_reverse]; simp only [cls, cl] at a2 ⊢; omega
  | h =>
    have H0 : Ok false ws := ok_prefix HI
    obtain ⟨n, r, hr⟩ := rp_exists [] ws H0
    have a1 := rp_len hr
    have a2 := rp_cls hr
    have a3 := rp_wv hr
    have a4 : Ok false (r.reverse ++ [h]) := rp_ok hr [h] HI
    cases r with
    | nil => exact absurd rfl a4
    | cons x r =>
      have a5 : Ok false (r.reverse ++ sc x :: m :: []) := ok_carry (by simpa using a4)
      have a6 : Ok false (sc x :: r).reverse := by
        have := ok_prefix (X := r.reverse ++ [sc x]) (Y := [m]) (by simpa using a5)
        simpa using this
      rw [List.reverse_cons] at a3
      simp only [List.reverse_nil, List.nil_append] at a3
      rw [wv_snoc] at a3
      simp only [cls, List.length_cons, List.length_nil] at a1 a2
      by_cases h1 : x = o ∨ x = t
      · refine ⟨r.reverse ++ [sc x], o, n + 3, fun L R => ?_, ?_, by simp, by simp; omega, ?_, ?_⟩
        · have := rec_low3 L p (Q ++ ws) h1 (rp_low hQ hr) R
          simpa using this
        · exact ok_stop (Or.inr (Or.inl rfl)) (by simpa using a6)
        · rw [wv_snoc, wv_snoc, wv_snoc, ← a3]; rcases h1 with rfl | rfl <;> simp only [sc, dv] <;> omega
        · simp only [cls_append, cls_reverse, cls]; rcases h1 with rfl | rfl <;> simp only [sc, cl] at a2 ⊢ <;> omega
      · by_cases h2 : x = m ∨ x = i
        · obtain ⟨n2, r2, hr2⟩ := rp_exists [] (sc x :: r).reverse a6
          have b1 := rp_len hr2
          have b2 := rp_cls hr2
          have b3 := rp_wv hr2
          have b4 := rp_ok hr2 [] (by simpa using a6)
          rw [cls_reverse] at b2
          simp only [List.reverse_nil, List.nil_append, List.reverse_cons, wv_snoc] at b3
          simp only [List.length_reverse, List.length_cons, List.length_nil] at b1
          refine ⟨r2.reverse, o, n2 + 3 + n + 3, fun L R => ?_, ?_, by simp, by simp; omega, ?_, ?_⟩
          · have q := rp_low hQ hr2
            have := rec_trans L p (Q ++ ws) (r := r ++ Q.reverse) h2 (rp_low hQ hr) (by simpa using q) R
            simpa using this
          · exact ok_stop (Or.inr (Or.inl rfl)) (by simpa using b4)
          · rw [wv_snoc, wv_snoc, b3, ← a3]; rcases h2 with rfl | rfl <;> simp only [sc, dv] <;> omega
          · simp only [cls_append, cls_reverse, cls] at b2 ⊢
            rcases h2 with rfl | rfl <;> simp only [sc, cl] at a2 b2 ⊢ <;> omega
        · exfalso
          have : x = h := by cases x <;> simp_all
          subst this
          obtain ⟨s', _, H'⟩ := ok_append.1 (show Ok false (r.reverse ++ h :: h :: []) by simpa using a4)
          cases s' <;> exact H' rfl

/-! ## To the maximum -/

/-- `n` blank cells on the right. -/
def zeros (n : Nat) (R : Tape) : Tape := rep n [false] R

theorem wv_twos (n : Nat) : 3 * wv (List.replicate n t) = 2 * (4 ^ n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, wv, List.length_replicate, dv, Int.pow_succ]; omega

theorem cls_twos (n : Nat) : cls (List.replicate n t) = 7 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, cls, cl, ih]; omega

theorem twos_or (ws : List Dg) : ws = List.replicate ws.length t ∨ ∃ x, x ∈ ws ∧ x ≠ t := by
  induction ws with
  | nil => left; rfl
  | cons d ws ih =>
    by_cases hd : d = t
    · rcases ih with h1 | ⟨x, h1, h2⟩
      · left; rw [List.length_cons, List.replicate_succ, ← h1, hd]
      · right; exact ⟨x, by simp [h1], h2⟩
    · right; exact ⟨d, by simp, hd⟩

theorem counts (p : Top) (Q : List Dg) (hQ : h ∉ Q) : ∀ (k : Nat) (ws : List Dg) (d : Dg), Inv ws d → d ≠ m →
    3 * (wv (ws ++ [d]) + k) < 2 * (4 ^ (ws.length + 1) - 1) →
    ∃ ws' d' N, (∀ L R, ∃ n, k ≤ n ∧ steps n (Rec L p (Q ++ ws) d (zeros (2 * k) R)) =
        some (Rec (ones N L) p (Q ++ ws') d' R)) ∧
      Inv ws' d' ∧ ws'.length = ws.length ∧ wv (ws' ++ [d']) = wv (ws ++ [d]) + k ∧
      N + cls (ws' ++ [d']) = cls (ws ++ [d]) + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro ws d HI hd _
    exact ⟨ws, d, 0, fun L R => ⟨0, Nat.le_refl _, rfl⟩, HI, rfl, by simp, by omega⟩
  | succ k ih =>
    intro ws d HI hd hb
    obtain ⟨w1, d1, N1, s1, I1, m1, l1, v1, c1⟩ := inc p Q hQ ws d HI hd (by
      intro e
      rcases twos_or ws with h1 | h1
      · exfalso
        subst e
        have := wv_twos ws.length
        rw [← h1] at this
        rw [wv_snoc] at hb
        simp only [dv, Int.pow_succ] at hb
        omega
      · exact h1)
    obtain ⟨w2, d2, N2, s2, I2, l2, v2, c2⟩ := ih w1 d1 I1 m1 (by rw [v1, l1]; omega)
    refine ⟨w2, d2, N2 + N1, fun L R => ?_, I2, by omega, by rw [v2, v1]; omega, by omega⟩
    obtain ⟨n1, e1⟩ := s1 L (zeros (2 * k) R)
    obtain ⟨n2, hn, e2⟩ := s2 (ones N1 L) R
    refine ⟨(n1 + 1) + n2, by omega, ?_⟩
    rw [ones_add] at e2
    exact steps_seq trans e1 e2

/-- **The counter reaches its maximum**: `k` increments, at least `k` steps, `2 k` blank cells used. -/
theorem count_max (p : Top) (Q : List Dg) (hQ : h ∉ Q) (k : Nat) (ws : List Dg) (d : Dg) (HI : Inv ws d) (hd : d ≠ m)
    (hk : 3 * (wv (ws ++ [d]) + k) = 2 * 4 ^ (ws.length + 1) - 5) (N : Nat)
    (hN : N + (7 * ws.length + 8) = cls (ws ++ [d]) + 2 * k) (L R : Tape) :
    ∃ n, k ≤ n ∧ steps n (Rec L p (Q ++ ws) d (zeros (2 * k) R)) =
      some (Rec (ones N L) p (Q ++ List.replicate ws.length t) i R) := by
  obtain ⟨w, x, N', s, I, l, v, c⟩ := counts p Q hQ k ws d HI hd (by omega)
  have e := max_unique ws.length false (w ++ [x]) (by simp [l]) (inv_word I) (by rw [v]; exact hk)
  have e1 := List.append_inj e (by simp [l])
  obtain ⟨rfl, e2⟩ := e1
  obtain rfl : x = i := by simpa using e2
  rw [cls_append, cls_twos] at c
  simp only [cls, cl] at c
  obtain rfl : N' = N := by omega
  exact s L R

end H164904
