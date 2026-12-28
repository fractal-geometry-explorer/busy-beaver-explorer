import Crossings
import TM.RLE

/-!
# The quiet middle of the tape, crossed as a whole

The middle is a row of pieces `0101101 (01010101)^u`, kept as the list of the numbers u.  `right_middle`: going right in state B the head
crosses an even number of pieces and leaves each one charged.  `left_middle`: going back in state A it discharges them all, and the row is
then the same list six cells further left (`shift`).
-/

namespace H21414

open TM

abbrev Rg : Config → Config → Nat → Prop := ReachGe trans

/-- `(01010101)^u` -/
def w8 : List Bool := [false, true, false, true, false, true, false, true]
def c8 : List Bool := [true, true, false, true, true, true, false, true]
def p6 : List Bool := [false, true, false, true, true, false]

/-- a piece at rest -/
def pc (u : Nat) (R : Tape) : Tape := app [false, true, false, true, true, false, true] (rep u w8 R)
/-- a piece without its first six cells -/
def pv (u : Nat) (R : Tape) : Tape := cons true (rep u w8 R)
/-- a charged piece, on the left of the head -/
def ch (u : Nat) (L : Tape) : Tape := rep u c8 (app [true, true, false, true, true, true, false] L)

def rest : List Nat → Tape → Tape
  | [], R => R
  | u :: l, R => pc u (rest l R)
/-- the row six cells further left -/
def moved : List Nat → Tape → Tape
  | [], R => R
  | u :: l, R => pv u (app p6 (moved l R))
def charged : List Nat → Tape → Tape
  | [], L => L
  | u :: l, L => charged l (ch u L)

theorem shift : ∀ (l : List Nat) (R : Tape), app p6 (moved l R) = rest l (app p6 R)
  | [], _ => rfl
  | u :: l, R => by
    show app p6 (pv u (app p6 (moved l R))) = pc u (rest l (app p6 R))
    rw [shift l R]; rfl

theorem moved_cons (u : Nat) (l : List Nat) (R : Tape) : moved (u :: l) R = pv u (rest l (app p6 R)) := by
  show pv u (app p6 (moved l R)) = _
  rw [shift]

theorem rest_snoc : ∀ (l : List Nat) (u : Nat) (R : Tape), rest (l ++ [u]) R = rest l (pc u R)
  | [], _, _ => rfl
  | v :: l, u, R => by show pc v (rest (l ++ [u]) R) = _; rw [rest_snoc l u R]; rfl

theorem ch_succ (u : Nat) (L : Tape) :
    app [true, true, false, true, true] (rep u [true, false, true, true, true, false, true, true]
      (app [true, false, true, true, true, false, true, true, true, false] L)) = ch (u + 1) L := by
  rw [rep_rotate u [true, true, false, true, true] [true, false, true, true, true, false, true, true] c8 rfl, ch, ← rep_app_comm]
  rfl

theorem right_two (u v : Nat) (L R : Tape) :
    Rg ⟨L, pc u (pc v R), .B⟩ ⟨ch v (ch u L), R, .B⟩ (68 * u + 8 * v + 74) := by
  cases u with
  | zero => exact ReachGe.mono trans (ReachGe.of_steps trans (pair_right0 v L R)) (by omega)
  | succ u =>
    rw [← ch_succ u L]
    exact ReachGe.mono trans (ReachGe.of_steps trans (pair_right1 u v L R)) (by omega)

/-- the head on the last cell of the left part -/
def lft (L R : Tape) (q : St) : Config := ⟨tail L, cons (L 0) R, q⟩

theorem cons_eta (L : Tape) : cons (L 0) (tail L) = L := by
  funext n; cases n <;> rfl

theorem left_one (u : Nat) (L R : Tape) : Rg (lft (ch u L) R .A) (lft L (pv u (app p6 R)) .A) (12 * u + 9) := by
  have e : ch u L = app [true, true, false, true] (rep u c8 (app [true, true, false] L)) := by
    rw [rep_rotate u [true, true, false, true] c8 c8 rfl]; rfl
  have e2 : pv u (app p6 R) = app [true, false, true, false] (rep u [true, false, true, false, true, false, true, false] (app [true, true, false] R)) := by
    rw [rep_rotate u [true, false, true, false] [true, false, true, false, true, false, true, false] [true, false, true, false, true, false, true, false] rfl]
    show app [true] (rep u w8 (app p6 R)) = _
    rw [rep_rotate u [true] w8 [true, false, true, false, true, false, true, false] rfl]; rfl
  rw [e, e2]
  obtain ⟨h, L', rfl⟩ : ∃ h L', L = cons h L' := ⟨_, _, (cons_eta L).symm⟩
  cases h
  · exact ReachGe.of_steps trans (piece_left0 u L' R)
  · exact ReachGe.of_steps trans (piece_left1 u L' R)

def wR : List Nat → Nat
  | [] => 0
  | [_] => 0
  | u :: v :: l => 68 * u + 8 * v + 74 + wR l
def wL : List Nat → Nat
  | [] => 0
  | u :: l => 12 * u + 9 + wL l
theorem right_middle : ∀ (l : List Nat) (L R : Tape), l.length % 2 = 0 → Rg ⟨L, rest l R, .B⟩ ⟨charged l L, R, .B⟩ (wR l)
  | [], _, _, _ => ReachGe.refl _ _
  | [_], _, _, h => by cases h
  | u :: v :: l, L, R, h =>
    (right_two u v L _).trans trans (right_middle l _ R (by simp only [List.length_cons] at h; omega))

theorem left_middle : ∀ (l : List Nat) (L R : Tape), Rg (lft (charged l L) R .A) (lft L (moved l R) .A) (wL l)
  | [], _, _ => ReachGe.refl _ _
  | u :: l, L, R => by
    refine ReachGe.mono trans ((left_middle l (ch u L) R).trans trans (left_one u L _)) ?_
    simp only [wL]; omega

theorem wR_ge : ∀ l : List Nat, l.length % 2 = 0 → 8 * l.sum + 37 * l.length ≤ wR l
  | [], _ => Nat.le_refl _
  | [_], h => by cases h
  | u :: v :: l, h => by
    have := wR_ge l (by simp only [List.length_cons] at h; omega)
    simp only [wR, List.sum_cons, List.length_cons]; omega

theorem wL_eq : ∀ l : List Nat, wL l = 12 * l.sum + 9 * l.length
  | [] => rfl
  | u :: l => by simp only [wL, wL_eq l, List.sum_cons, List.length_cons]; omega

end H21414
