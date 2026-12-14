import WalkMapKit

/-!
# Kit for the step-by-step correspondence with the closed map

Each term of the map as an equation without subtraction, the target of a step's correspondence lemma (`MapNext`),
and two list facts.
-/

set_option linter.unusedSimpArgs false
namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)
local notation "rf" => List.replicate

theorem pow_le_split (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b

theorem one_le_pow2 (a : Nat) : 1 ≤ 2 ^ a := Nat.one_le_two_pow

theorem two_le_pow2 (a : Nat) (h : 1 ≤ a) : 2 ≤ 2 ^ a := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h; simpa using this

theorem termO_add (k : Nat) : termO k + 2 ^ (5 * k + 5) = 3 * 2 ^ (7 * k + 7) := by
  unfold termO
  have e : 2 ^ (7 * k + 7) = 2 ^ (2 * k + 2) * 2 ^ (5 * k + 5) := by rw [← Nat.pow_add]; congr 1; omega
  have := one_le_pow2 (2 * k + 2)
  rw [e, Nat.sub_mul, Nat.one_mul, ← Nat.mul_assoc]
  have : 2 ^ (5 * k + 5) ≤ 3 * 2 ^ (2 * k + 2) * 2 ^ (5 * k + 5) := by
    have := Nat.mul_le_mul_right (2 ^ (5 * k + 5)) (show 1 ≤ 3 * 2 ^ (2 * k + 2) by omega); simpa using this
  omega

theorem pow_mono_mul (a b c : Nat) (h : a + c = b) : 2 ^ b = 2 ^ a * 2 ^ c := by rw [← h, Nat.pow_add]

theorem termQ_F0_add (k : Nat) : termQ false k 0 + 3 * 2 ^ (5 * k + 6) = 2 ^ (7 * k + 9) := by
  simp only [termQ, ite_true, Bool.false_eq_true, ite_false]
  have e := pow_mono_mul (5 * k + 6) (7 * k + 9) (2 * k + 3) (by omega)
  have : 8 ≤ 2 ^ (2 * k + 3) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ 2 * k + 3 by omega); simpa using this
  have := Nat.mul_le_mul_left (2 ^ (5 * k + 6)) this
  omega

theorem termQ_F2_add (k : Nat) : termQ false k 2 + 3 * 2 ^ (5 * k + 6) = 2 ^ (7 * k + 9) + 10 := by
  have := termQ_F0_add k
  simp only [termQ, ite_true, Bool.false_eq_true, ite_false, show (2 : Nat) ≠ 0 by decide] at this ⊢
  omega

theorem termQ_F1_add (k : Nat) : termQ false k 1 + 3 * 2 ^ (5 * k + 6) + 2 = 2 ^ (7 * k + 10) := by
  simp only [termQ, ite_true, Bool.false_eq_true, ite_false, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide]
  have e := pow_mono_mul (5 * k + 6) (7 * k + 10) (2 * k + 4) (by omega)
  have : 16 ≤ 2 ^ (2 * k + 4) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ 2 * k + 4 by omega); simpa using this
  have := Nat.mul_le_mul_left (2 ^ (5 * k + 6)) this
  have := one_le_pow2 (5 * k + 6)
  omega

theorem termQ_T0_add (k : Nat) : termQ true k 0 + 2 ^ (5 * k + 7) = 2 ^ (7 * k + 10) := by
  simp only [termQ, ite_true]
  have e := pow_mono_mul (5 * k + 7) (7 * k + 10) (2 * k + 3) (by omega)
  have := one_le_pow2 (2 * k + 3)
  have := Nat.mul_le_mul_left (2 ^ (5 * k + 7)) this
  omega

theorem termQ_T2_add (k : Nat) : termQ true k 2 + 2 ^ (5 * k + 7) = 2 ^ (7 * k + 10) + 10 := by
  have := termQ_T0_add k
  simp only [termQ, ite_true, show (2 : Nat) ≠ 0 by decide, ite_false] at this ⊢
  omega

theorem termQ_T1_add (k : Nat) : termQ true k 1 + 2 ^ (5 * k + 7) + 2 = 2 ^ (7 * k + 11) := by
  simp only [termQ, ite_true, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, ite_false]
  have e := pow_mono_mul (5 * k + 7) (7 * k + 11) (2 * k + 4) (by omega)
  have : 16 ≤ 2 ^ (2 * k + 4) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 4 ≤ 2 * k + 4 by omega); simpa using this
  have := Nat.mul_le_mul_left (2 ^ (5 * k + 7)) this
  have := one_le_pow2 (5 * k + 7)
  omega

theorem termStop_T_add (k : Nat) : termStop k true + 2 ^ (5 * k + 5) = 3 * 2 ^ (7 * k + 8) := by
  unfold termStop
  have e := pow_mono_mul (5 * k + 5) (7 * k + 8) (2 * k + 3) (by omega)
  have := one_le_pow2 (2 * k + 3)
  simp only [ite_true, Nat.zero_add]
  rw [e]
  generalize 2 ^ (5 * k + 5) = a
  generalize 2 ^ (2 * k + 3) = b at *
  rw [Nat.mul_sub_one, Nat.mul_left_comm]
  have : a ≤ 3 * (a * b) := by
    have := Nat.mul_le_mul_left a (show 1 ≤ b by omega); rw [Nat.mul_one] at this; omega
  omega

theorem termStop_F_add (k : Nat) : termStop k false + 2 ^ (5 * k + 5) = 1 + 3 * 2 ^ (7 * k + 8) := by
  have := termStop_T_add k
  unfold termStop at this ⊢
  simp only [ite_true, Bool.false_eq_true, ite_false] at this ⊢
  omega


theorem rf_split3 (r c1 c2 : Nat) (b : Bool) : rf (2 * r + (c1 + c2)) b = rf c1 b ++ (rf (2 * r) b ++ rf c2 b) := by
  rw [show 2 * r + (c1 + c2) = c1 + (2 * r + c2) by omega, ← List.replicate_append_replicate,
    ← List.replicate_append_replicate]

theorem pairsOf_cons1 (a : Bool) (Y : List Bool) : pairsOf (a :: Y) = (a, Y.headD false) :: pairsOf Y.tail := by
  cases Y with
  | nil => rfl
  | cons y t => rfl

theorem inc_rf_true (Z : List Bool) : ∀ s : Nat, inc (rf s true ++ false :: Z) = rf s false ++ true :: Z
  | 0 => rfl
  | s + 1 => by
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    show false :: inc (rf s true ++ false :: Z) = _
    rw [inc_rf_true Z s]

/-- What one step of the walk `W` does to the map: from a corresponding state, either the map makes one or more
terms and the walk (after its tick) is again in a corresponding state, or the map stops and the walk's output is the
map's result. -/
def MapNext (n : Nat) (o : Out) (R : List Bool) (mode : Mode) (flag borrow : Bool) (p d : Nat) : Prop :=
  (∃ R' mode' flag' borrow' p' d' pre, CorrPre n o R' mode' flag' borrow' p' d' ∧
     walkAux (pairsOf R) mode flag borrow 0 p d = walkAux (pairsOf R') mode' flag' borrow' 0 p' d' ∧
     R = pre ++ R' ∧ pre.length = 2 * (p' - p) ∧ p < p' ∧
     (d < 2 ^ (7 * p + 4) → (p = 0 → d = 0) → d' < 2 ^ (7 * p' + 4))) ∨
  (∃ i δ pre, walkAux (pairsOf R) mode flag borrow 0 p d = some (i, o.2.1, δ) ∧ o.1 = [] ∧
     o.2.2.2.1 = n + 5 * i + 3 ∧ o.2.2.2.2 + δ = 2 ^ (n + 5 * i + 3) ∧ R = pre ++ o.2.2.1 ∧
     pre.length = 2 * (i - p) + 1 ∧ p < i)

/-- A step matches the map: from every corresponding state where it applies, it does what `MapNext` says. -/
def CorrStep (f : List Bool → Bool → List Bool → Nat → Nat → Option Out) : Prop :=
  ∀ n S h X lv vv R mode flag borrow p d o, Corr n S h X lv vv R mode flag borrow p d → f S h X lv vv = some o →
    MapNext n o R mode flag borrow p d

end H49767
