import WalkMapKit
set_option linter.unusedSimpArgs false
namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)
local notation "rf" => List.replicate

theorem termQ_F0_add (k : Nat) : termQ false k 0 + 3 * 2 ^ (5 * k + 6) = 2 ^ (7 * k + 9) := by
  simp only [termQ, ite_true, Bool.false_eq_true, ite_false]
  have : 3 * 2 ^ (5 * k + 6) ≤ 2 ^ (7 * k + 9) := by
    have e : 2 ^ (7 * k + 9) = 2 ^ (5 * k + 6) * 2 ^ (2 * k + 3) := by rw [← Nat.pow_add]; congr 1; omega
    have : 8 ≤ 2 ^ (2 * k + 3) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ 2 * k + 3 by omega); simpa using this
    rw [e]; have := Nat.mul_le_mul_left (2 ^ (5 * k + 6)) this; omega
  omega

-- the arithmetic of 1001h7_oo (class c, h = true) to class b
example (r lv vv D d W VB TQ V1 : Nat) (hT : vv + D = 2 ^ lv) (hD : 4 * D = d + 12)
    (hW : W + 32 * 2 ^ (2 * r) = 16 * vv + 4)
    (hVB : VB + 1 = 3 * 2 ^ (5 * r + 12))
    (hTQ : TQ + 3 * 2 ^ (5 * (0 + (r + 2)) + 6) = 2 ^ (7 * (0 + (r + 2)) + 9))
    (hV1 : V1 + 1 = VB + 2 ^ (5 * r + 14) * W) :
    16 * (((2 ^ (5 * r + 14 + (lv + 4)) : Nat) : Int) - V1) = ((d * 2 ^ (5 * (0 + 1)) + 352) * 2 ^ (5 * (0 + (r + 2) + 1)) + TQ : Nat) + 32 := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.mul_zero, Nat.mul_one, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at *
  generalize 2 ^ r = t at *
  generalize 2 ^ lv = T at *
  have e1 : (W : Int) = 16 * vv + 4 - 32 * (t ^ 2 : Nat) := by omega
  have e2 : (VB : Int) = 3 * (t ^ 5 * 4096 : Nat) - 1 := by omega
  have e3 : (TQ : Int) = (t ^ 7 * 8388608 : Nat) - 3 * (t ^ 5 * 65536 : Nat) := by omega
  have e4 : (V1 : Int) = VB + (t ^ 5 * 16384 * W : Nat) - 1 := by omega
  have e5 : (vv : Int) = T - D := by omega
  have e6 : (d : Int) = 4 * D - 12 := by omega
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
  rw [e4, e2, e1, e5, e3, e6]
  grind
end H49767
