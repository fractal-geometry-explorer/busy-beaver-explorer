import WalkCorrKit
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option linter.deprecated false
namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)
local notation "rf" => List.replicate

theorem cs_1001h7_oo_c (n lv vv : Nat) (X : List Bool) (β flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_oo [true, false, false, true] true X lv vv = some o) :
    MapNext n o (β :: X) .O flag β p d := by
  unfold f_1001h7_oo at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    subst hX
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_succ, Nat.mul_comm]
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have hm1 : (val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W) ≥ 1 := by
        have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
        simp only [val_append]; omega
      have key : (16 : Int) * (((2 ^ ((rf (5 * r + 12) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) -
          ((val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W : Nat) : Int) + 1) =
          (((d * 2 ^ (5 * (0 + 1)) + termO 0) * 2 ^ (5 * (0 + (r + 2) + 1)) + termQ false (0 + (r + 2)) 0 : Nat) : Int) + 32 := by
        have t1 := termO_add 0
        have t2 := termQ_F0_add (0 + (r + 2))
        have vb := val_replicate_true (5 * r + 12)
        have e1 : ((termO 0 : Nat) : Int) = 3 * ((2 ^ (7 * 0 + 7) : Nat) : Int) - ((2 ^ (5 * 0 + 5) : Nat) : Int) := by omega
        have e2 : ((termQ false (0 + (r + 2)) 0 : Nat) : Int) = ((2 ^ (7 * (0 + (r + 2)) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + (r + 2)) + 6) : Nat) : Int) := by omega
        have e3 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have e4 : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have e5 : (D : Int) = ((2 ^ lv : Nat) : Int) - vv := by omega
        have e6 : (d : Int) = 4 * (D : Int) - 12 := by omega
        clear t1 t2 vb fW hW hc hg hm hT hD hl hm1
        simp only [val_append, val, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul,
          Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false,
          Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [e1, e2, e3, e4, e5, e6]
        grind
      have hlv : ((rf (5 * r + 12) true ++ [false, true]).length + (lv + 4)) + 1 = n + 5 * (p + 0 + 1 + (0 + (r + 2)) + 1) := by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv
      generalize val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W = vv1 at key hm1
      left
      refine ⟨Y, .Q, true, true, p + 0 + 1 + (0 + (r + 2)) + 1,
        (d * 2 ^ (5 * (0 + 1)) + termO 0) * 2 ^ (5 * (0 + (r + 2) + 1)) + termQ false (0 + (r + 2)) 0,
        β :: (rf (2 * r + 5) true ++ [false, false]), ?_, ?_, ?_, ?_, by omega⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [show 2 * r + 5 = 1 + 2 * (r + 2) by omega, ← List.replicate_append_replicate]
        show walkAux ((β, true) :: pairsOf (rf (2 * (r + 2)) true ++ ([false, false] ++ Y))) .O flag β 0 p d = _
        rw [pairsOf_rf]
        calc walkAux ((β, true) :: (rf (r + 2) (true, true) ++ pairsOf ([false, false] ++ Y))) .O flag β 0 p d
            = walkAux (rf (r + 2) (true, true) ++ ((false, false) :: pairsOf Y)) .Q false false 0 (p + 0 + 1)
                (d * 2 ^ (5 * (0 + 1)) + termO 0) := by cases β <;> rfl
          _ = walkAux ((false, false) :: pairsOf Y) .Q false false (0 + (r + 2)) (p + 0 + 1)
                (d * 2 ^ (5 * (0 + 1)) + termO 0) := walkAux_skip11 _ _ _ _ _ _ _
          _ = _ := rfl
      · simp only [List.cons_append, List.append_assoc]
      · simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]; omega
    next => cases H
  next => cases H
end H49767
