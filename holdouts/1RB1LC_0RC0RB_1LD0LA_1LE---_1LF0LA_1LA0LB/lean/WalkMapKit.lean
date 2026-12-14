import WalkMacro
import DeltaBound

/-!
# Tools for tying the walk `W` to the closed map of `DeltaBound.lean`

The map reads the counter's digits in pairs (`pairsOf`), the machine reads them in its own patterns.  At the clean
configurations between steps the two are in one of five corresponding states (`Corr`): the machine's suffix and
header, its unread digits X and the length lv and value vv of its down-counter on one side; the map's unread digits
R, mode, flag, pending borrow, pairs read p and sum d on the other.  The correspondence fixes R from X (`X = R`,
`R = borrow :: X`, ...), lv from p, and ties the deficit D = 2^lv − vv of the down-counter to d by one linear
relation per state.
-/

namespace H49767

open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)

local notation "rf" => List.replicate

/-- The digits in pairs, lowest first: (lower digit, upper digit); an odd digit at the top is paired with 0. -/
def pairsOf : List Bool → List (Bool × Bool)
  | a :: b :: t => (a, b) :: pairsOf t
  | [a] => [(a, false)]
  | [] => []

theorem pairsOf_rf (b : Bool) (t : List Bool) : ∀ r : Nat, pairsOf (rf (2 * r) b ++ t) = rf r (b, b) ++ pairsOf t
  | 0 => rfl
  | r + 1 => by
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append]
    rw [pairsOf, pairsOf_rf b t r]

theorem walkAux_cons (x : Bool × Bool) (rest : List (Bool × Bool)) (S : Mode) (flag borrow : Bool) (k p d : Nat) :
    walkAux (x :: rest) S flag borrow k p d =
      (let v := lower borrow (pv x)
       if v = 3 then walkAux rest S flag (borrow && pv x == 0) (k + 1) p d
       else match S with
         | .O =>
           if v = 1 then
             match rest with
             | [] => none
             | y :: _ => some (p + k + 1, y.1, d * 2 ^ (5 * (k + 1)) + termStop k y.1)
           else walkAux rest (if v = 0 then .O else .Q) (if v = 0 then flag else false) (v == 0) 0 (p + k + 1)
             (d * 2 ^ (5 * (k + 1)) + termO k)
         | .Q =>
           walkAux rest (if v = 0 then .Q else .O) (if v = 0 then true else flag) true 0 (p + k + 1)
             (d * 2 ^ (5 * (k + 1)) + termQ flag k v)) := rfl

/-- Pairs 11 without a borrow are skipped. -/
theorem walkAux_skip11 (rest : List (Bool × Bool)) (S : Mode) (flag : Bool) (p d : Nat) :
    ∀ (r k : Nat), walkAux (rf r (true, true) ++ rest) S flag false k p d = walkAux rest S flag false (k + r) p d
  | 0, k => rfl
  | r + 1, k => by
    rw [List.replicate_succ, List.cons_append]
    show walkAux (rf r (true, true) ++ rest) S flag false (k + 1) p d = _
    rw [walkAux_skip11 rest S flag p d r (k + 1)]
    congr 1; omega

/-- Pairs 00 with a borrow are skipped (they count as 11 and keep the borrow). -/
theorem walkAux_skip00 (rest : List (Bool × Bool)) (S : Mode) (flag : Bool) (p d : Nat) :
    ∀ (r k : Nat), walkAux (rf r (false, false) ++ rest) S flag true k p d = walkAux rest S flag true (k + r) p d
  | 0, k => rfl
  | r + 1, k => by
    rw [List.replicate_succ, List.cons_append]
    show walkAux (rf r (false, false) ++ rest) S flag true (k + 1) p d = _
    rw [walkAux_skip00 rest S flag p d r (k + 1)]
    congr 1; omega


theorem two_pow_mul_r (a r : Nat) : 2 ^ (a * r) = (2 ^ r) ^ a := by rw [Nat.mul_comm, Nat.pow_mul]

theorem inc_eq_rf : ∀ (a : Nat) (R Y : List Bool), inc R = rf a false ++ true :: Y → R = rf a true ++ false :: Y
  | 0, R, Y, h => by
    cases R with
    | nil => simp [inc] at h
    | cons x R => cases x <;> simp [inc] at h ⊢; exact h
  | a + 1, R, Y, h => by
    cases R with
    | nil => simp [inc] at h
    | cons x R =>
      cases x
      · simp [inc, List.replicate_succ] at h
      · simp only [inc, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h ⊢
        exact inc_eq_rf a R Y h

/-- The five corresponding states.  D is the deficit of the down-counter: vv + D = 2^lv. -/
def Corr (n : Nat) (S : List Bool) (h : Bool) (X : List Bool) (lv vv : Nat)
    (R : List Bool) (mode : Mode) (flag borrow : Bool) (p d : Nat) : Prop :=
  ∃ D : Nat, vv + D = 2 ^ lv ∧
  ((S = [true] ∧ h = false ∧ mode = .Q ∧ flag = false ∧ borrow = false ∧ X = inc R ∧ lv = n + 5 * p ∧
      8 * D = d + 16) ∨
   (S = [true, false, false] ∧ h = true ∧ mode = .Q ∧ flag = true ∧ borrow = true ∧ X = R ∧ lv + 1 = n + 5 * p ∧
      16 * D = d + 32) ∨
   (S = [true, false, false, true] ∧ mode = .O ∧ R = borrow :: X ∧ lv = n + 5 * p + 1 ∧
      4 * D = d + (if h then 12 else 14)) ∨
   (S = [true, false, false, false] ∧ mode = .O ∧ borrow = true ∧ R = false :: X ∧ lv = n + 5 * p + 1 ∧
      4 * D = d + (if h then 8 else 10)) ∨
   (S = [true, false, false, false] ∧ h = true ∧ mode = .O ∧ borrow = false ∧ (∃ R', R = true :: R' ∧ X = inc R') ∧
      lv = n + 5 * p + 1 ∧ 4 * D = d + 8))

/-- Before the tick that ends a step: the suffix starts with 0 and V is one more. -/
def CorrPre (n : Nat) (o : Out) (R : List Bool) (mode : Mode) (flag borrow : Bool) (p d : Nat) : Prop :=
  ∃ S0, o.1 = false :: S0 ∧ 1 ≤ o.2.2.2.2 ∧ Corr n (true :: S0) o.2.1 o.2.2.1 o.2.2.2.1 (o.2.2.2.2 - 1) R mode flag borrow p d

end H49767
