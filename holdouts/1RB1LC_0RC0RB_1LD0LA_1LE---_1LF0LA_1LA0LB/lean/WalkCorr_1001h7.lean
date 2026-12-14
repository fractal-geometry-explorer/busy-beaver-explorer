import WalkCorrKit

/-! Written by `py/gen_corr.py`; do not edit.  Correspondence lemmas of the steps 1001h7 with the closed map. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower step_lt termO_lt termQ_lt)

local notation "rf" => List.replicate


theorem mp_1001h7_oo_c0 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1 + (0 + 1 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 0) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Y)))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))))) := by
    rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_oo_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_oo [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_oo at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))))) := by
        rw [hX, show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (16 : Int) * (((2 ^ ((rf (5 * r + 12) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 0 : Nat) : Int) + 32 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F0_add (0 + 1 + 1 + r)
        have et1 : ((termQ false (0 + 1 + 1 + r) 0 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + 1 + r) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) + 1 = n + 5 * (p + (0) + 1 + (0 + 1 + 1 + r) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1 + (0 + 1 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 0, [false] ++ (rf (2 * r + 5) true ++ ([false, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + 1 + r) 0) (0 + 1 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_oo_c1 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1 + (0 + 1 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 0) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, false] ++ (Y)))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))))) := by
    rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_oo_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_oo [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_oo at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))))) := by
        rw [hX, show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (16 : Int) * (((2 ^ ((rf (5 * r + 12) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 0 : Nat) : Int) + 32 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F0_add (0 + 1 + 1 + r)
        have et1 : ((termQ false (0 + 1 + 1 + r) 0 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + 1 + r) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) + 1 = n + 5 * (p + (0) + 1 + (0 + 1 + 1 + r) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 12) true ++ [false, true]) + 2 ^ (rf (5 * r + 12) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1 + (0 + 1 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 0, [true] ++ (rf (2 * r + 5) true ++ ([false, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + 1 + r) 0) (0 + 1 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_oo : CorrStep f_1001h7_oo := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_oo_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_oo_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_oo at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_e0_c0 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Y)))) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
    rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_e0_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_e0 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_e0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 0) = 1 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (16 * 2 ^ (2 * r) + 0) = W
      have fW : W + (16 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 9); have := two_le_pow2 (5 * r + 9) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 9) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0 + 1 + r)
        have et1 : ((termQ false (0 + 1 + r) 1 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) - 2 := by omega
        have ev0 : ((val (rf (5 * r + 9) true) : Nat) : Int) = ((2 ^ (5 * r + 9) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (16 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 9) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 9) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1, [false] ++ (rf (2 * r + 4) true ++ ([false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + r) 1) (0 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_e0_c1 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, false] ++ (Y)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
    rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_e0_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_e0 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_e0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 0) = 1 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (16 * 2 ^ (2 * r) + 0) = W
      have fW : W + (16 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 9); have := two_le_pow2 (5 * r + 9) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 9) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0 + 1 + r)
        have et1 : ((termQ false (0 + 1 + r) 1 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) - 2 := by omega
        have ev0 : ((val (rf (5 * r + 9) true) : Nat) : Int) = ((2 ^ (5 * r + 9) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (16 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 9) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 9) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1, [true] ++ (rf (2 * r + 4) true ++ ([false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + r) 1) (0 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_e0 : CorrStep f_1001h7_e0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_e0_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_e0_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_e0 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_e1_c0 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Y)))) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
    rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_e1_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_e1 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_e1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 0) = 1 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (16 * 2 ^ (2 * r) + 0) = W
      have fW : W + (16 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 8); have := two_le_pow2 (5 * r + 8) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0 + 1 + r)
        have et1 : ((termQ false (0 + 1 + r) 1 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) - 2 := by omega
        have ev0 : ((val (rf (5 * r + 8) true) : Nat) : Int) = ((2 ^ (5 * r + 8) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (16 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1, [false] ++ (rf (2 * r + 4) true ++ ([false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + r) 1) (0 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_e1_c1 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 4) true ++ ([false, true] ++ (Y)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
    rw [show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_e1_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_e1 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_e1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 4) true = rf 3 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 3 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 0) = 1 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (16 * 2 ^ (2 * r) + 0) = W
      have fW : W + (16 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 8); have := two_le_pow2 (5 * r + 8) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0 + 1 + r)
        have et1 : ((termQ false (0 + 1 + r) 1 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) - 2 := by omega
        have ev0 : ((val (rf (5 * r + 8) true) : Nat) : Int) = ((2 ^ (5 * r + 8) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (16 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1, [true] ++ (rf (2 * r + 4) true ++ ([false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + r) 1) (0 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_e1 : CorrStep f_1001h7_e1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_e1_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_e1_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_e1 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_o0_c0 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Y)))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))))) := by
    rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y)))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_o0_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_o0 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_o0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))))) := by
        rw [hX, show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (4 : Int) * (((2 ^ (([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1 + 1 + r)
        have et1 : ((termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + 1 + r) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2, [false] ++ (rf (2 * r + 5) true ++ ([false, true])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y)))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + 1 + r) 2) (0 + 1 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_o0_c1 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, false] ++ (Y)))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))))) := by
    rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y)))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_o0_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_o0 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_o0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))))) := by
        rw [hX, show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (4 : Int) * (((2 ^ (([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1 + 1 + r)
        have et1 : ((termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + 1 + r) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false, false] ++ rf (5 * r + 12) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 12) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2, [true] ++ (rf (2 * r + 5) true ++ ([false, true])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y)))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + 1 + r) 2) (0 + 1 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_o0 : CorrStep f_1001h7_o0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_o0_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_o0_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_o0 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_o1_c0 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Y)))) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))))) := by
    rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y)))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_o1_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_o1 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_o1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))))) := by
        rw [hX, show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 11); have := two_le_pow2 (5 * r + 11) (by omega)
      have key : (4 : Int) * (((2 ^ (([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1 + 1 + r)
        have et1 : ((termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + 1 + r) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 11) true) : Nat) : Int) = ((2 ^ (5 * r + 11) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2, [false] ++ (rf (2 * r + 5) true ++ ([false, true])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y)))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + 1 + r) 2) (0 + 1 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_o1_c1 (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1 + 1 + r) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 5) true ++ ([false, true, true] ++ (Y)))) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))))) := by
    rw [show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y)))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
      _ = walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1001h7_o1_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_o1 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_o1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))))) := by
        rw [hX, show rf (2 * r + 5) true = rf 5 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 5 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 16 * vv + 0 * 2 ^ (2 * r) + 4 - (32 * 2 ^ (2 * r) + 0) = W
      have fW : W + (32 * 2 ^ (2 * r) + 0) = 16 * vv + 0 * 2 ^ (2 * r) + 4 := by omega
      have := val_replicate_true (5 * r + 11); have := two_le_pow2 (5 * r + 11) (by omega)
      have key : (4 : Int) * (((2 ^ (([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1 + 1 + r)
        have et1 : ((termQ false (0 + 1 + 1 + r) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + 1 + r) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 11) true) : Nat) : Int) = ((2 ^ (5 * r + 11) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 4 - (32 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 11) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1 + 1 + r) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termQ false (0 + 1 + 1 + r) 2, [true] ++ (rf (2 * r + 5) true ++ ([false, true])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y)))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1 + 1) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := rfl
            _ = walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + 1 + r) (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1 + 1 + r) 2) (0 + 1 + 1 + r) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_o1 : CorrStep f_1001h7_o1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_o1_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_o1_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_o1 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_00_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := by
  have hP : pairsOf ([false, false, false] ++ (Y)) = (false, false) :: (pairsOf ([false] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: (pairsOf ([false] ++ (Y)))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_00_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_00 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_00 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: (pairsOf ([false] ++ (Y))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termO (0) : Nat) : Int) + 8 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termO (0), [false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: (pairsOf ([false] ++ (Y)))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_1001h7_00_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := by
  have hP : pairsOf ([true, false, false] ++ (Y)) = (true, false) :: (pairsOf ([false] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_00_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_00 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_00 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, false) :: (pairsOf ([false] ++ (Y))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termO (0) : Nat) : Int) + 8 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, true, false, false]) + 2 ^ ([true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termO (0), [true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1001h7_00 : CorrStep f_1001h7_00 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_00_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_00_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_00 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_10_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, true] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := by
  have hP : pairsOf ([false, false, true] ++ (Y)) = (false, false) :: (pairsOf ([true] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: (pairsOf ([true] ++ (Y)))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_10_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_10 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_10 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: (pairsOf ([true] ++ (Y))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termO (0) : Nat) : Int) + 12 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termO (0), [false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: (pairsOf ([true] ++ (Y)))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_1001h7_10_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, true] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) := by
  have hP : pairsOf ([true, false, true] ++ (Y)) = (true, false) :: (pairsOf ([true] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_10_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_10 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_10 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, false) :: (pairsOf ([true] ++ (Y))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termO (0) : Nat) : Int) + 12 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, true, true, false, false]) + 2 ^ ([false, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termO (0), [true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1001h7_10 : CorrStep f_1001h7_10 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_10_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_10_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_10 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_001_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, false, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0) := by
  have hP : pairsOf ([false, true, false, false] ++ (Y)) = (false, true) :: ((false, false) :: (pairsOf (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((false, false) :: (pairsOf (Y)))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_001_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_001 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_001 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((false, false) :: (pairsOf (Y))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (16 : Int) * (((2 ^ (([true, true, false, true, false, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0 : Nat) : Int) + 32 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F0_add (0)
        have et1 : ((termQ false (0) 0 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, false, true, false, false]).length + (lv + 0) + 1 = n + 5 * (p + (0) + 1 + (0) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, false, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0, [false, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((false, false) :: (pairsOf (Y)))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 0) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_001_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0) := by
  have hP : pairsOf ([true, true, false, false] ++ (Y)) = (true, true) :: ((false, false) :: (pairsOf (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, false) :: (pairsOf (Y)))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_001_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_001 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_001 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((false, false) :: (pairsOf (Y))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (16 : Int) * (((2 ^ (([true, true, false, true, false, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0 : Nat) : Int) + 32 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F0_add (0)
        have et1 : ((termQ false (0) 0 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, false, true, false, false]).length + (lv + 0) + 1 = n + 5 * (p + (0) + 1 + (0) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, false, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0, [true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, false) :: (pairsOf (Y)))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 0) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_001 : CorrStep f_1001h7_001 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_001_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_001_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_001 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_0011_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true, false, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1) := by
  have hP : pairsOf ([false, true, true, false, false] ++ (Y)) = (false, true) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_0011_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_0011 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_0011 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0)
        have et1 : ((termQ false (0) 1 : Nat) : Int) = ((2 ^ (7 * (0) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) - 2 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1, [false, true, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 1) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_0011_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, true, false, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1) := by
  have hP : pairsOf ([true, true, true, false, false] ++ (Y)) = (true, true) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_0011_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_0011 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_0011 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0)
        have et1 : ((termQ false (0) 1 : Nat) : Int) = ((2 ^ (7 * (0) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) - 2 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1, [true, true, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 1) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_0011 : CorrStep f_1001h7_0011 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_0011_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_0011_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_0011 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_1011_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true, false, true] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1) := by
  have hP : pairsOf ([false, true, true, false, true] ++ (Y)) = (false, true) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_1011_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_1011 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_1011 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0)
        have et1 : ((termQ false (0) 1 : Nat) : Int) = ((2 ^ (7 * (0) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) - 2 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1, [false, true, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 1) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_1011_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, true, false, true] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1) := by
  have hP : pairsOf ([true, true, true, false, true] ++ (Y)) = (true, true) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_1011_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_1011 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_1011 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F1_add (0)
        have et1 : ((termQ false (0) 1 : Nat) : Int) = ((2 ^ (7 * (0) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) - 2 := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1, [true, true, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 1) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_1011 : CorrStep f_1001h7_1011 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_1011_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_1011_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_1011 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_0101_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, false, true, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2) := by
  have hP : pairsOf ([false, true, false, true, false] ++ (Y)) = (false, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_0101_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_0101 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_0101 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0)
        have et1 : ((termQ false (0) 2 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2, [false, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 2) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_0101_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, true, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2) := by
  have hP : pairsOf ([true, true, false, true, false] ++ (Y)) = (true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_0101_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_0101 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_0101 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0)
        have et1 : ((termQ false (0) 2 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, true, true, false, true, false, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, false, true, true, false, true, false, true, false, false]) + 2 ^ ([false, false, true, true, false, true, false, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2, [true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 2) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_0101 : CorrStep f_1001h7_0101 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_0101_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_0101_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_0101 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_1101_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, false, true, true] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2) := by
  have hP : pairsOf ([false, true, false, true, true] ++ (Y)) = (false, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_1101_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_1101 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_1101 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0)
        have et1 : ((termQ false (0) 2 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2, [false, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 2) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_1101_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, true, true] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2) := by
  have hP : pairsOf ([true, true, false, true, true] ++ (Y)) = (true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_1101_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_1101 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_1101 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0)
        have et1 : ((termQ false (0) 2 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0) = n + 5 * (p + (0) + 1 + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, false, true, false, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, false, true, false, true, false, false]) + 2 ^ ([true, true, false, true, false, true, false, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2, [true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0) 2) (0) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_1101 : CorrStep f_1001h7_1101 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_1101_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_1101_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_1101 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_00111_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true, true, false, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1 + (0 + 1) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 0) := by
  have hP : pairsOf ([false, true, true, true, false, false] ++ (Y)) = (false, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_00111_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_00111 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_00111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (16 : Int) * (((2 ^ (([true, true, true, true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 0 : Nat) : Int) + 32 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F0_add (0 + 1)
        have et1 : ((termQ false (0 + 1) 0 : Nat) : Int) = ((2 ^ (7 * (0 + 1) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, true, true, true, false, true]).length + (lv + 4) + 1 = n + 5 * (p + (0) + 1 + (0 + 1) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1 + (0 + 1) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 0, [false, true, true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1) 0) (0 + 1) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_00111_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, true, true, false, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1 + (0 + 1) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 0) := by
  have hP : pairsOf ([true, true, true, true, false, false] ++ (Y)) = (true, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_00111_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_00111 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_00111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (16 : Int) * (((2 ^ (([true, true, true, true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 0 : Nat) : Int) + 32 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F0_add (0 + 1)
        have et1 : ((termQ false (0 + 1) 0 : Nat) : Int) = ((2 ^ (7 * (0 + 1) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, true, true, true, false, true]).length + (lv + 4) + 1 = n + 5 * (p + (0) + 1 + (0 + 1) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1 + (0 + 1) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 0, [true, true, true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: ((false, false) :: (pairsOf (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1) 0) (0 + 1) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_00111 : CorrStep f_1001h7_00111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_00111_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_00111_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_00111 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_010111_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true, true, false, true, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2) := by
  have hP : pairsOf ([false, true, true, true, false, true, false] ++ (Y)) = (false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_010111_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_010111 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_010111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1)
        have et1 : ((termQ false (0 + 1) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2, [false, true, true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1) 2) (0 + 1) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_010111_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, true, true, false, true, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2) := by
  have hP : pairsOf ([true, true, true, true, false, true, false] ++ (Y)) = (true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_010111_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_010111 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_010111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y))))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2 : Nat) : Int) + 10 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1)
        have et1 : ((termQ false (0 + 1) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, true, true, true, true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([false, false, true, true, true, true, true, true, true, false, true]) + 2 ^ ([false, false, true, true, true, true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2, [true, true, true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([false] ++ (Y)))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1) 2) (0 + 1) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_010111 : CorrStep f_1001h7_010111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_010111_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_010111_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_010111 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1001h7_110111_c0 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true, true, false, true, true] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2) := by
  have hP : pairsOf ([false, true, true, true, false, true, true] ++ (Y)) = (false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_110111_c0 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_110111 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag false p d := by
  unfold f_1001h7_110111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1)
        have et1 : ((termQ false (0 + 1) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2, [false, true, true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1) 2) (0 + 1) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem mp_1001h7_110111_c1 (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, true, true, false, true, true] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1 + (0 + 1) + 1) (((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2) := by
  have hP : pairsOf ([true, true, true, true, false, true, true] ++ (Y)) = (true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_1001h7_110111_c1 (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 12)
    (H : f_1001h7_110111 [true, false, false, true] true X lv vv = some o) :
    MapNext n o (true :: X) .O flag true p d := by
  unfold f_1001h7_110111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (true :: X) = (true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y))))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 16 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 16 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4)) : Nat) : Int) - ((val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = ((((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2 : Nat) : Int) + 14 := by
        have := termO_add (0)
        have et0 : ((termO (0) : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 7) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have := termQ_F2_add (0 + 1)
        have et1 : ((termQ false (0 + 1) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 16 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 12 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, et1, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4) = n + 5 * (p + (0) + 1 + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, true, true, true, true, true, false, true]).length + (lv + 4) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, true, true, true, true, true, false, true]) + 2 ^ ([true, true, false, true, true, true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1 + (0 + 1) + 1, ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) * 2 ^ (5 * (0 + 1 + 1)) + termQ false (0 + 1) 2, [true, true, true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: ((false, true) :: (pairsOf ([true] ++ (Y)))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0)) (0) (p) hd h0 (termO_lt _)
        have b1 := step_lt ((d) * 2 ^ (5 * (0 + 1)) + termO (0)) (termQ false (0 + 1) 2) (0 + 1) (p + (0) + 1) b0 (by intro h; omega) (termQ_lt _ _ _)
        exact b1
    next => cases H
  next => cases H

theorem corr_1001h7_110111 : CorrStep f_1001h7_110111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_1001h7_110111_c0 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
    · exact cs_1001h7_110111_c1 _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · cases h
    · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1001h7_110111 at H; rw [if_neg (by decide)] at H; cases H)

end H49767
