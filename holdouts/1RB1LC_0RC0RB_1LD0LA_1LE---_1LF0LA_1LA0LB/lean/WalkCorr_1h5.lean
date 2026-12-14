import WalkCorrKit

/-! Written by `py/gen_corr.py`; do not edit.  Correspondence lemmas of the steps 1h5 with the closed map. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower step_lt termO_lt termQ_lt)

local notation "rf" => List.replicate


theorem mp_1h5_e_a (r : Nat) (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, false] ++ (Y)))) .Q false false 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 0) := by
  have hP : pairsOf (rf (2 * r + 2) true ++ ([false, false] ++ (Y))) = (true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) := by
    rw [show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y))))) .Q false false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) .Q false false (0 + 1) (p) (d) := rfl
      _ = walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1h5_e_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_e [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_e at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 2) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) := by
        rw [hR, show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 3) = 8 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0) = W
      have fW : W + (8 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 7); have := two_le_pow2 (5 * r + 7) (by omega)
      have key : (16 : Int) * (((2 ^ ((rf (5 * r + 7) true ++ [false, true]).length + (lv + 0)) : Nat) : Int) - ((val (rf (5 * r + 7) true ++ [false, true]) + 2 ^ (rf (5 * r + 7) true ++ [false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 0 : Nat) : Int) + 32 := by
        have := termQ_F0_add (0 + 1 + r)
        have et0 : ((termQ false (0 + 1 + r) 0 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 7) true) : Nat) : Int) = ((2 ^ (5 * r + 7) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (8 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 7) true ++ [false, true]) + 2 ^ (rf (5 * r + 7) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 7) true ++ [false, true]).length + (lv + 0) + 1 = n + 5 * (p + (0 + 1 + r) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 7) true ++ [false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 7) true ++ [false, true]) + 2 ^ (rf (5 * r + 7) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 0, rf (2 * r + 2) true ++ ([false, false]), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf (Y))))) .Q false false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf (Y)))) .Q false false (0 + 1) (p) (d) := rfl
            _ = walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0 + 1 + r) 0) (0 + 1 + r) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_e : CorrStep f_1h5_e := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_e_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_e at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_o0_a (r : Nat) (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf (rf (2 * r + 3) true ++ ([false, false] ++ (Y)))) .Q false false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1) := by
  have hP : pairsOf (rf (2 * r + 3) true ++ ([false, false] ++ (Y))) = (true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) := by
    rw [show rf (2 * r + 3) true = rf 2 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 2 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) .Q false false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1h5_o0_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_o0 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_o0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 3) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) := by
        rw [hR, show rf (2 * r + 3) true = rf 2 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 2 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 4) = 16 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0) = W
      have fW : W + (16 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 9); have := two_le_pow2 (5 * r + 9) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 9) true ++ [false, true]).length + (lv + 0)) : Nat) : Int) - ((val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1 : Nat) : Int) + 10 := by
        have := termQ_F1_add (0 + 1 + r)
        have et0 : ((termQ false (0 + 1 + r) 1 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) - 2 := by omega
        have ev0 : ((val (rf (5 * r + 9) true) : Nat) : Int) = ((2 ^ (5 * r + 9) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (16 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 9) true ++ [false, true]).length + (lv + 0) = n + 5 * (p + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 9) true ++ [false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 9) true ++ [false, true]) + 2 ^ (rf (5 * r + 9) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1, rf (2 * r + 3) true ++ ([false]), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) .Q false false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0 + 1 + r) 1) (0 + 1 + r) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_o0 : CorrStep f_1h5_o0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_o0_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_o0 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_o1_a (r : Nat) (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf (rf (2 * r + 3) true ++ ([false, true] ++ (Y)))) .Q false false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1) := by
  have hP : pairsOf (rf (2 * r + 3) true ++ ([false, true] ++ (Y))) = (true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) := by
    rw [show rf (2 * r + 3) true = rf 2 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 2 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) .Q false false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1h5_o1_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_o1 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_o1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 3) R ([true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) := by
        rw [hR, show rf (2 * r + 3) true = rf 2 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 2 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 4) = 16 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (16 * 2 ^ (2 * r) + 0) = W
      have fW : W + (16 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 8); have := two_le_pow2 (5 * r + 8) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1 : Nat) : Int) + 14 := by
        have := termQ_F1_add (0 + 1 + r)
        have et0 : ((termQ false (0 + 1 + r) 1 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) - 2 := by omega
        have ev0 : ((val (rf (5 * r + 8) true) : Nat) : Int) = ((2 ^ (5 * r + 8) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (16 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 0) = n + 5 * (p + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 8) true ++ [false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 8) true ++ [false, true]) + 2 ^ ([false] ++ rf (5 * r + 8) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 1, rf (2 * r + 3) true ++ ([false]), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) .Q false false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0 + 1 + r) 1) (0 + 1 + r) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_o1 : CorrStep f_1h5_o1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_o1_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_o1 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_e0_a (r : Nat) (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, true, false] ++ (Y)))) .Q false false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 2) := by
  have hP : pairsOf (rf (2 * r + 2) true ++ ([false, true, false] ++ (Y))) = (true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) := by
    rw [show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y)))))) .Q false false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
      _ = walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1h5_e0_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_e0 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_e0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 2) R ([true, false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) := by
        rw [hR, show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 3) = 8 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0) = W
      have fW : W + (8 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 7); have := two_le_pow2 (5 * r + 7) (by omega)
      have key : (4 : Int) * (((2 ^ (([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([false, false] ++ rf (5 * r + 7) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 2 : Nat) : Int) + 10 := by
        have := termQ_F2_add (0 + 1 + r)
        have et0 : ((termQ false (0 + 1 + r) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 7) true) : Nat) : Int) = ((2 ^ (5 * r + 7) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (8 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false] ++ rf (5 * r + 7) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length + (lv + 0) = n + 5 * (p + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, false] ++ rf (5 * r + 7) true ++ [false, true]) + 2 ^ ([false, false] ++ rf (5 * r + 7) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 2, rf (2 * r + 2) true ++ ([false, true]), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y)))))) .Q false false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([false] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
            _ = walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0 + 1 + r) 2) (0 + 1 + r) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_e0 : CorrStep f_1h5_e0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_e0_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_e0 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_e1_a (r : Nat) (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf (rf (2 * r + 2) true ++ ([false, true, true] ++ (Y)))) .Q false false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 2) := by
  have hP : pairsOf (rf (2 * r + 2) true ++ ([false, true, true] ++ (Y))) = (true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) := by
    rw [show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y)))))) .Q false false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
      _ = walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_1h5_e1_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_e1 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_e1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 2) R ([true, true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) := by
        rw [hR, show rf (2 * r + 2) true = rf 2 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 2 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 3) = 8 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (8 * 2 ^ (2 * r) + 0) = W
      have fW : W + (8 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 6); have := two_le_pow2 (5 * r + 6) (by omega)
      have key : (4 : Int) * (((2 ^ (([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 2 : Nat) : Int) + 14 := by
        have := termQ_F2_add (0 + 1 + r)
        have et0 : ((termQ false (0 + 1 + r) 2 : Nat) : Int) = ((2 ^ (7 * (0 + 1 + r) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0 + 1 + r) + 6) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 6) true) : Nat) : Int) = ((2 ^ (5 * r + 6) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (8 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length + (lv + 0) = n + 5 * (p + (0 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]) + 2 ^ ([true, true, false] ++ rf (5 * r + 6) true ++ [false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termQ false (0 + 1 + r) 2, rf (2 * r + 2) true ++ ([false, true]), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y)))))) .Q false false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf ([true] ++ (Y))))) .Q false false (0 + 1) (p) (d) := rfl
            _ = walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0 + 1 + r) 2) (0 + 1 + r) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_e1 : CorrStep f_1h5_e1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_e1_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_e1 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_01_a (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false] ++ (Y))) .Q false false 0 p d = walkAux (pairsOf (Y)) .Q true true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0) := by
  have hP : pairsOf ([false, false] ++ (Y)) = (false, false) :: (pairsOf (Y)) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0) (p) (d)
      _ = _ := rfl

theorem cs_1h5_01_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_01 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_01 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (0) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (false, false) :: (pairsOf (Y)) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (16 : Int) * (((2 ^ (([true, true, false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false, true]) + 2 ^ ([true, true, false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0 : Nat) : Int) + 32 := by
        have := termQ_F0_add (0)
        have et0 : ((termQ false (0) 0 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true]) + 2 ^ ([true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true]).length + (lv + 0) + 1 = n + 5 * (p + (0) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true]) + 2 ^ ([true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨Y, .Q, true, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 0, [false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: (pairsOf (Y))) .Q false false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0) 0) (0) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_01 : CorrStep f_1h5_01 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_01_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_01 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_010_a (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, false] ++ (Y))) .Q false false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1) := by
  have hP : pairsOf ([true, false, false] ++ (Y)) = (true, false) :: (pairsOf ([false] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0) (p) (d)
      _ = _ := rfl

theorem cs_1h5_010_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_010 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_010 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (1) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, false) :: (pairsOf ([false] ++ (Y))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 2) = W
      have fW : W + (0 * 1 + 2) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1 : Nat) : Int) + 10 := by
        have := termQ_F1_add (0)
        have et0 : ((termQ false (0) 1 : Nat) : Int) = ((2 ^ (7 * (0) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) - 2 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 2) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, false, true]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, false, true]) + 2 ^ ([true, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1, [true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .Q false false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0) 1) (0) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_010 : CorrStep f_1h5_010 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_010_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_010 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_110_a (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, true] ++ (Y))) .Q false false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1) := by
  have hP : pairsOf ([true, false, true] ++ (Y)) = (true, false) :: (pairsOf ([true] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0) (p) (d)
      _ = _ := rfl

theorem cs_1h5_110_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_110 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_110 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (1) R ([true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (true, false) :: (pairsOf ([true] ++ (Y))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 2) = W
      have fW : W + (0 * 1 + 2) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1 : Nat) : Int) + 14 := by
        have := termQ_F1_add (0)
        have et0 : ((termQ false (0) 1 : Nat) : Int) = ((2 ^ (7 * (0) + 10) : Nat) : Int) - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) - 2 := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 2) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, false, true]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, false, true]) + 2 ^ ([false, true, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 1, [true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .Q false false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0) 1) (0) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_110 : CorrStep f_1h5_110 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_110_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_110 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_011_a (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, false] ++ (Y))) .Q false false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O false true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2) := by
  have hP : pairsOf ([false, true, false] ++ (Y)) = (false, true) :: (pairsOf ([false] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0) (p) (d)
      _ = _ := rfl

theorem cs_1h5_011_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_011 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_011 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (0) R ([true, false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (false, true) :: (pairsOf ([false] ++ (Y))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, false, true, true, false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([false, false, true, true, false, true]) + 2 ^ ([false, false, true, true, false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2 : Nat) : Int) + 10 := by
        have := termQ_F2_add (0)
        have et0 : ((termQ false (0) 2 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, false, true, true, false, true]) + 2 ^ ([false, false, true, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, false, true, true, false, true]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, true, true, false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, false, true, true, false, true]) + 2 ^ ([false, false, true, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, false, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2, [false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: (pairsOf ([false] ++ (Y)))) .Q false false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0) 2) (0) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_011 : CorrStep f_1h5_011 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_011_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_011 at H; rw [if_neg (by decide)] at H; cases H)

theorem mp_1h5_111_a (Y : List Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true] ++ (Y))) .Q false false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O false true 0 (p + (0) + 1) ((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2) := by
  have hP : pairsOf ([false, true, true] ++ (Y)) = (false, true) :: (pairsOf ([true] ++ (Y))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0) (p) (d)
      _ = _ := rfl

theorem cs_1h5_111_a (n lv vv : Nat) (X : List Bool) (R : List Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p) (hD : 8 * D = d + 16)
    (H : f_1h5_111 [true] false X lv vv = some o) :
    MapNext n o R .Q false false p d := by
  unfold f_1h5_111 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (0) R ([true, true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (R) = (false, true) :: (pairsOf ([true] ++ (Y))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 0) = W
      have fW : W + (0 * 1 + 0) = 1 * vv + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, false, true, false, true]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, false, true, false, true]) + 2 ^ ([true, true, false, true, false, true]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2 : Nat) : Int) + 14 := by
        have := termQ_F2_add (0)
        have et0 : ((termQ false (0) 2 : Nat) : Int) = ((2 ^ (7 * (0) + 9) : Nat) : Int) + 10 - 3 * ((2 ^ (5 * (0) + 6) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 8 * (D : Int) - 16 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, false, true, false, true]) + 2 ^ ([true, true, false, true, false, true]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, false, true, false, true]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, false, true, false, true]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([true, true, false, true, false, true]) + 2 ^ ([true, true, false, true, false, true]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, false, true, p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termQ false (0) 2, [false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: (pairsOf ([true] ++ (Y)))) .Q false false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termQ false (0) 2) (0) (p) hd h0 (termQ_lt _ _ _)
        exact b0
    next => cases H
  next => cases H

theorem corr_1h5_111 : CorrStep f_1h5_111 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · exact cs_1h5_111_a _ _ _ _ _ _ _ _ _ hT hX hl hD H
  · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_1h5_111 at H; rw [if_neg (by decide)] at H; cases H)

end H49767
