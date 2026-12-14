import WalkCorrKit

/-! Written by `py/gen_corr.py`; do not edit.  Correspondence lemmas of the steps 0001h7 with the closed map. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower step_lt termO_lt termQ_lt)

local notation "rf" => List.replicate


theorem mp_0001h7_z0_v0_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, false] ++ (Y))))) .O flag true 0 p d = some (p + (0 + 1 + r) + 1, false, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, false] ++ (Y)))) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
    rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag true (0 + 1) (p) (d) := rfl
      _ = walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_z0_v0_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_z0_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_z0_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
        rw [hX, show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 4) = 16 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0) = W
      have fW : W + (24 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 10); have := two_le_pow2 (5 * r + 10) (by omega)
      have key : ((val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false : Nat) : Int) = ((2 ^ ((rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0 + 1 + r)
        have et0 : ((termStop (0 + 1 + r) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0 + 1 + r) + 8) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 10) true) : Nat) : Int) = ((2 ^ (5 * r + 10) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (24 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hlv : (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + r) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false, [false] ++ (rf (2 * r + 2) false ++ ([true, false])), ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag true (0 + 1) (p) (d) := rfl
            _ = walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem mp_0001h7_z0_v0_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, false] ++ (Y))))) .O flag false 0 p d = some (p + (0 + 1 + r) + 1, false, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, false] ++ (Y)))) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
    rw [show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag false (0 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_z0_v0_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_z0_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_z0_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 2) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
        rw [hR, show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 4) = 16 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0) = W
      have fW : W + (24 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 10); have := two_le_pow2 (5 * r + 10) (by omega)
      have key : ((val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false : Nat) : Int) = ((2 ^ ((rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0 + 1 + r)
        have et0 : ((termStop (0 + 1 + r) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0 + 1 + r) + 8) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 10) true) : Nat) : Int) = ((2 ^ (5 * r + 10) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (24 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hlv : (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + r) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false, [true] ++ (rf (2 * r + 2) true ++ ([false, false])), ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag false (0 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem corr_0001h7_z0_v0 : CorrStep f_0001h7_z0_v0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_z0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_z0_v0_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_z0_v0_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_z0_v1_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, false] ++ (Y))))) .O flag true 0 p d = some (p + (0 + 1 + r) + 1, false, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, false] ++ (Y)))) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
    rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag true (0 + 1) (p) (d) := rfl
      _ = walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_z0_v1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_z0_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_z0_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
        rw [hX, show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 4) = 16 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (24 * 2 ^ (2 * r) + 0) = W
      have fW : W + (24 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 := by omega
      have := val_replicate_true (5 * r + 10); have := two_le_pow2 (5 * r + 10) (by omega)
      have key : ((val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false : Nat) : Int) = ((2 ^ ((rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0 + 1 + r)
        have et0 : ((termStop (0 + 1 + r) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0 + 1 + r) + 8) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 10) true) : Nat) : Int) = ((2 ^ (5 * r + 10) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 3 - (24 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hlv : (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + r) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false, [false] ++ (rf (2 * r + 2) false ++ ([true, false])), ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag true (0 + 1) (p) (d) := rfl
            _ = walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem mp_0001h7_z0_v1_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, false] ++ (Y))))) .O flag false 0 p d = some (p + (0 + 1 + r) + 1, false, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, false] ++ (Y)))) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
    rw [show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag false (0 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_z0_v1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_z0_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_z0_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 2) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) := by
        rw [hR, show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 4) = 16 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (24 * 2 ^ (2 * r) + 0) = W
      have fW : W + (24 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 := by omega
      have := val_replicate_true (5 * r + 10); have := two_le_pow2 (5 * r + 10) (by omega)
      have key : ((val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false : Nat) : Int) = ((2 ^ ((rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0 + 1 + r)
        have et0 : ((termStop (0 + 1 + r) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0 + 1 + r) + 8) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 10) true) : Nat) : Int) = ((2 ^ (5 * r + 10) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 3 - (24 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hlv : (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + r) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 10) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 10) true ++ [false, false]) + 2 ^ (rf (5 * r + 10) true ++ [false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) false, [true] ++ (rf (2 * r + 2) true ++ ([false, false])), ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail))) .O flag false (0 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem corr_0001h7_z0_v1 : CorrStep f_0001h7_z0_v1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_z0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_z0_v1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_z0_v1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_z1_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, true] ++ (Y))))) .O flag true 0 p d = some (p + (0 + 1 + r) + 1, true, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) true) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 2) false ++ ([true, true] ++ (Y)))) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail))) := by
    rw [show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail)))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail))) .O flag true (0 + 1) (p) (d) := rfl
      _ = walkAux ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_z1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_z1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_z1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: (rf r (false, false) ++ ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail))) := by
        rw [hX, show rf (2 * r + 2) false = rf 1 false ++ (rf (2 * r) false ++ rf 1 false) from rf_split3 r 1 1 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0) = W
      have fW : W + (24 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have key : ((val (rf (5 * r + 10) false ++ [true, false]) + 2 ^ (rf (5 * r + 10) false ++ [true, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) true : Nat) : Int) = ((2 ^ ((rf (5 * r + 10) false ++ [true, false]).length + (lv + 0)) : Nat) : Int) := by
        have := termStop_T_add (0 + 1 + r)
        have et0 : ((termStop (0 + 1 + r) true : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + r) + 8) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + r) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (24 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : (rf (5 * r + 10) false ++ [true, false]).length + (lv + 0) = n + 5 * (p + (0 + 1 + r) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 10) false ++ [true, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 10) false ++ [true, false]) + 2 ^ (rf (5 * r + 10) false ++ [true, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) true, [false] ++ (rf (2 * r + 2) false ++ ([true, true])), ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: (rf r (false, false) ++ ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail)))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail))) .O flag true (0 + 1) (p) (d) := rfl
            _ = walkAux ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag true (0 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem mp_0001h7_z1_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, true] ++ (Y))))) .O flag false 0 p d = some (p + (0 + 1 + r) + 1, true, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) true) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 2) true ++ ([false, true] ++ (Y)))) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail))) := by
    rw [show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail)))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail))) .O flag false (0 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_z1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_z1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_z1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 2) R ([true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: (rf r (true, true) ++ ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail))) := by
        rw [hR, show rf (2 * r + 2) true = rf 1 true ++ (rf (2 * r) true ++ rf 1 true) from rf_split3 r 1 1 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (24 * 2 ^ (2 * r) + 0) = W
      have fW : W + (24 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
      have key : ((val (rf (5 * r + 10) false ++ [true, false]) + 2 ^ (rf (5 * r + 10) false ++ [true, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) true : Nat) : Int) = ((2 ^ ((rf (5 * r + 10) false ++ [true, false]).length + (lv + 0)) : Nat) : Int) := by
        have := termStop_T_add (0 + 1 + r)
        have et0 : ((termStop (0 + 1 + r) true : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + r) + 8) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + r) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (24 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : (rf (5 * r + 10) false ++ [true, false]).length + (lv + 0) = n + 5 * (p + (0 + 1 + r) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 10) false ++ [true, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 10) false ++ [true, false]) + 2 ^ (rf (5 * r + 10) false ++ [true, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + r + 1)) + termStop (0 + 1 + r) true, [true] ++ (rf (2 * r + 2) true ++ ([false, true])), ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: (rf r (true, true) ++ ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail)))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail))) .O flag false (0 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag false (0 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem corr_0001h7_z1 : CorrStep f_0001h7_z1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_z1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_z1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_z1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_a0_v0_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, false] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, false] ++ (Y)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a0_v0_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a0_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_a0_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 13); have := two_le_pow2 (5 * r + 13) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 13) true) : Nat) : Int) = ((2 ^ (5 * r + 13) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [false] ++ (rf (2 * r + 3) false ++ ([true, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_a0_v0_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, false] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, false] ++ (Y)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((false, false) :: (pairsOf ([false] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a0_v0_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a0_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_a0_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 3) R ([false, false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y)))))) := by
        rw [hR, show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 13); have := two_le_pow2 (5 * r + 13) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 13) true) : Nat) : Int) = ((2 ^ (5 * r + 13) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [true] ++ (rf (2 * r + 3) true ++ ([false, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((false, false) :: (pairsOf ([false] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_a0_v0 : CorrStep f_0001h7_a0_v0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_a0_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_a0_v0_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_a0_v0_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_a0_v1_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, false] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, false] ++ (Y)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a0_v1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a0_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_a0_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 := by omega
      have := val_replicate_true (5 * r + 13); have := two_le_pow2 (5 * r + 13) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 13) true) : Nat) : Int) = ((2 ^ (5 * r + 13) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 3 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [false] ++ (rf (2 * r + 3) false ++ ([true, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([false] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_a0_v1_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, false] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, false] ++ (Y)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((false, false) :: (pairsOf ([false] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a0_v1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a0_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_a0_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 3) R ([false, false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y)))))) := by
        rw [hR, show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 := by omega
      have := val_replicate_true (5 * r + 13); have := two_le_pow2 (5 * r + 13) (by omega)
      have key : (4 : Int) * (((2 ^ ((rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 13) true) : Nat) : Int) = ((2 ^ (5 * r + 13) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 3 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize (rf (5 * r + 13) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val (rf (5 * r + 13) true ++ [false, false]) + 2 ^ (rf (5 * r + 13) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [true] ++ (rf (2 * r + 3) true ++ ([false, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((false, false) :: (pairsOf ([false] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_a0_v1 : CorrStep f_0001h7_a0_v1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_a0_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_a0_v1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_a0_v1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_a1_v0_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, true] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, true] ++ (Y)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a1_v0_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a1_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_a1_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [false] ++ (rf (2 * r + 3) false ++ ([true, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_a1_v0_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, true] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, true] ++ (Y)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((false, false) :: (pairsOf ([true] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a1_v0_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a1_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_a1_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 3) R ([false, true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y)))))) := by
        rw [hR, show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 2 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [true] ++ (rf (2 * r + 3) true ++ ([false, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((false, false) :: (pairsOf ([true] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_a1_v0 : CorrStep f_0001h7_a1_v0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_a1_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_a1_v0_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_a1_v0_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_a1_v1_d (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, true] ++ (Y))))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, false, true] ++ (Y)))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a1_v1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a1_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_a1_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y)))))) := by
        rw [hX, show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 3 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [false] ++ (rf (2 * r + 3) false ++ ([true, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))))) .O flag true (0) (p) (d)
            _ = walkAux (rf r (false, false) ++ ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((true, false) :: (pairsOf ([true] ++ (Y)))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_a1_v1_e (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, true] ++ (Y))))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, false, true] ++ (Y)))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y)))))) := by
    rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((false, false) :: (pairsOf ([true] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_a1_v1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_a1_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_a1_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (2 * r + 3) R ([false, true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y)))))) := by
        rw [hR, show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      have hg : 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
      generalize hW : 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 - (48 * 2 ^ (2 * r) + 0) = W
      have fW : W + (48 * 2 ^ (2 * r) + 0) = 2 * (vv / 2) + 0 * 2 ^ (2 * r) + 3 := by omega
      have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
      have key : (4 : Int) * (((2 ^ (([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1 + 1 + r)
        have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
        have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 3 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ r = t at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, ev0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1 + 1 + r) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false] ++ rf (5 * r + 12) true ++ [false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false] ++ rf (5 * r + 12) true ++ [false, false]) + 2 ^ ([false] ++ rf (5 * r + 12) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [true] ++ (rf (2 * r + 3) true ++ ([false, false])), ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))))) .O flag false (0) (p) (d)
            _ = walkAux (rf r (true, true) ++ ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
            _ = walkAux ((false, false) :: (pairsOf ([true] ++ (Y)))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_a1_v1 : CorrStep f_0001h7_a1_v1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_a1_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_a1_v1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_a1_v1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_01_v0_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, false] ++ (Y))) .O flag true 0 p d = some (p + (0) + 1, false, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false) := by
  have hP : pairsOf ([false, true, false] ++ (Y)) = (false, true) :: ((false, Y.headD false) :: pairsOf Y.tail) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_01_v0_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_01_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_01_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((false, Y.headD false) :: pairsOf Y.tail) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : ((val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1)) + termStop (0) false : Nat) : Int) = ((2 ^ (([true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0)
        have et0 : ((termStop (0) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0) + 8) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false, [false, true, false], ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0) (p) (d)
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem mp_0001h7_01_v0_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, false] ++ (Y))) .O flag false 0 p d = some (p + (0) + 1, false, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false) := by
  have hP : pairsOf ([true, false, false] ++ (Y)) = (true, false) :: ((false, Y.headD false) :: pairsOf Y.tail) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_01_v0_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_01_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_01_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (0) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, false) :: ((false, Y.headD false) :: pairsOf Y.tail) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : ((val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1)) + termStop (0) false : Nat) : Int) = ((2 ^ (([true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0)
        have et0 : ((termStop (0) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0) + 8) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false, [true, false, false], ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0) (p) (d)
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem corr_0001h7_01_v0 : CorrStep f_0001h7_01_v0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_01_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_01_v0_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_01_v0_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_01_v1_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, false] ++ (Y))) .O flag true 0 p d = some (p + (0) + 1, false, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false) := by
  have hP : pairsOf ([false, true, false] ++ (Y)) = (false, true) :: ((false, Y.headD false) :: pairsOf Y.tail) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_01_v1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_01_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_01_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((false, Y.headD false) :: pairsOf Y.tail) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 3) = W
      have fW : W + (0 * 1 + 3) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : ((val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1)) + termStop (0) false : Nat) : Int) = ((2 ^ (([true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0)
        have et0 : ((termStop (0) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0) + 8) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 3) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false, [false, true, false], ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag true (0) (p) (d)
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem mp_0001h7_01_v1_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, false] ++ (Y))) .O flag false 0 p d = some (p + (0) + 1, false, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false) := by
  have hP : pairsOf ([true, false, false] ++ (Y)) = (true, false) :: ((false, Y.headD false) :: pairsOf Y.tail) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_01_v1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_01_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_01_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (0) R ([false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, false) :: ((false, Y.headD false) :: pairsOf Y.tail) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 3) = W
      have fW : W + (0 * 1 + 3) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : ((val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1)) + termStop (0) false : Nat) : Int) = ((2 ^ (([true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) := by
        have := termStop_F_add (0)
        have et0 : ((termStop (0) false : Nat) : Int) = 1 + 3 * ((2 ^ (7 * (0) + 8) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 3) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, false, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) false, [true, false, false], ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: ((false, Y.headD false) :: pairsOf Y.tail)) .O flag false (0) (p) (d)
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem corr_0001h7_01_v1 : CorrStep f_0001h7_01_v1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_01_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_01_v1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_01_v1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_11_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, true, true] ++ (Y))) .O flag true 0 p d = some (p + (0) + 1, true, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) true) := by
  have hP : pairsOf ([false, true, true] ++ (Y)) = (false, true) :: ((true, Y.headD false) :: pairsOf Y.tail) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_11_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_11 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_11 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, true) :: ((true, Y.headD false) :: pairsOf Y.tail) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 1 * vv + 0 * 1 + 0 := by omega
      have key : ((val ([false, false, false, false, false, true, false]) + 2 ^ ([false, false, false, false, false, true, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1)) + termStop (0) true : Nat) : Int) = ((2 ^ (([false, false, false, false, false, true, false]).length + (lv + 0)) : Nat) : Int) := by
        have := termStop_T_add (0)
        have et0 : ((termStop (0) true : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 8) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : ([false, false, false, false, false, true, false]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, false, false, false, true, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, false, false, false, false, true, false]) + 2 ^ ([false, false, false, false, false, true, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) true, [false, true, true], ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((false, true) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag true (0) (p) (d)
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem mp_0001h7_11_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, false, true] ++ (Y))) .O flag false 0 p d = some (p + (0) + 1, true, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) true) := by
  have hP : pairsOf ([true, false, true] ++ (Y)) = (true, false) :: ((true, Y.headD false) :: pairsOf Y.tail) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_11_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_11 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_11 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (0) R ([true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, false) :: ((true, Y.headD false) :: pairsOf Y.tail) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hcg := hc
      generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 4) = W
      have fW : W + (0 * 1 + 4) = 1 * vv + 0 * 1 + 0 := by omega
      have key : ((val ([false, false, false, false, false, true, false]) + 2 ^ ([false, false, false, false, false, true, false]).length * W : Nat) : Int) + (((d) * 2 ^ (5 * (0 + 1)) + termStop (0) true : Nat) : Int) = ((2 ^ (([false, false, false, false, false, true, false]).length + (lv + 0)) : Nat) : Int) := by
        have := termStop_T_add (0)
        have et0 : ((termStop (0) true : Nat) : Int) = 3 * ((2 ^ (7 * (0) + 8) : Nat) : Int) - ((2 ^ (5 * (0) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 4) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hlv : ([false, false, false, false, false, true, false]).length + (lv + 0) = n + 5 * (p + (0) + 1) + 3 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, false, false, false, false, true, false]).length + (lv + 0) = lv1 at key hlv ⊢
      generalize val ([false, false, false, false, false, true, false]) + 2 ^ ([false, false, false, false, false, true, false]).length * W = vv1 at key ⊢
      right
      refine ⟨p + (0) + 1, (d) * 2 ^ (5 * (0 + 1)) + termStop (0) true, [true, false, true], ?_, rfl, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hP]
        calc walkAux ((true, false) :: ((true, Y.headD false) :: pairsOf Y.tail)) .O flag false (0) (p) (d)
            _ = _ := rfl
      · dsimp only; omega
      · dsimp only; rw [← hlv]; omega
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    next => cases H
  next => cases H

theorem corr_0001h7_11 : CorrStep f_0001h7_11 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_11 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_11_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_11_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_0010_v0_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, true, false, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([false, false, true, false, false] ++ (Y)) = (false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_0010_v0_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_0010_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_0010_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10) = W
      have fW : W + (0 * 1 + 10) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 10) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [false, false, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_0010_v0_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, false, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([true, true, false, false, false] ++ (Y)) = (true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_0010_v0_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_0010_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_0010_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (1) R ([false, false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10) = W
      have fW : W + (0 * 1 + 10) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 10) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_0010_v0 : CorrStep f_0001h7_0010_v0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_0010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_0010_v0_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_0010_v0_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_0010_v1_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, true, false, false] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([false, false, true, false, false] ++ (Y)) = (false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_0010_v1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_0010_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_0010_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9) = W
      have fW : W + (0 * 1 + 9) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 9) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [false, false, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([false] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_0010_v1_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, false, false] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([false] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([true, true, false, false, false] ++ (Y)) = (true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_0010_v1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_0010_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_0010_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (1) R ([false, false] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y)))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9) = W
      have fW : W + (0 * 1 + 9) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 8 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 9) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([true, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([true, true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[false] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, false], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; right; left; exact ⟨rfl, rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([false] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_0010_v1 : CorrStep f_0001h7_0010_v1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_0010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_0010_v1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_0010_v1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_1010_v0_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, true, false, true] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([false, false, true, false, true] ++ (Y)) = (false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_1010_v0_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_1010_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_1010_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10) = W
      have fW : W + (0 * 1 + 10) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 10) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [false, false, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_1010_v0_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, false, true] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([true, true, false, false, true] ++ (Y)) = (true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_1010_v0_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_1010_v0 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_1010_v0 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (1) R ([false, true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 10) = W
      have fW : W + (0 * 1 + 10) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 10) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 0 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_1010_v0 : CorrStep f_0001h7_1010_v0 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_1010_v0 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_1010_v0_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_1010_v0_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_1010_v1_d (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, true, false, true] ++ (Y))) .O flag true 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([false, false, true, false, true] ++ (Y)) = (false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_1010_v1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_1010_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_1010_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hP : pairsOf (false :: X) = (false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9) = W
      have fW : W + (0 * 1 + 9) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 9) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [false, false, true, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((false, false) :: ((true, false) :: (pairsOf ([true] ++ (Y))))) .O flag true (0) (p) (d)
            _ = _ := rfl
      · rw [hX] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem mp_0001h7_1010_v1_e (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, false, true] ++ (Y))) .O flag false 0 p d = walkAux (pairsOf ([true] ++ (Y))) .O flag true 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([true, true, false, false, true] ++ (Y)) = (true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y)))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_1010_v1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_1010_v1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_1010_v1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next hc =>
      simp only [Option.some.injEq] at H; subst H
      have hR := inc_eq_rf (1) R ([false, true] ++ Y) (by rw [← hXi, hX] <;> rfl)
      have hP : pairsOf (true :: R) = (true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y)))) := by
        rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
      have hc1 := hc.1; have hl1 := hc.2.1; have hcg := hc.2.2
      generalize hW : 2 * (vv / 2) + 0 * 1 + 0 - (0 * 1 + 9) = W
      have fW : W + (0 * 1 + 9) = 2 * (vv / 2) + 0 * 1 + 0 := by omega
      have key : (4 : Int) * (((2 ^ (([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1)) : Nat) : Int) - ((val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 12 := by
        have := termO_add (0 + 1)
        have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
        have eW : (W : Int) = 2 * ((vv / 2 : Nat) : Int) + 0 * 1 + 0 - (0 * 1 + 9) := by omega
        have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - 2 * ((vv / 2 : Nat) : Int) - 1 := by omega
        have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
        rw [Nat.sub_add_cancel hl1]
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
        simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
        generalize 2 ^ lv = T at *
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
        simp only [et0, eW, eD, ed]
        grind
      have hm1 : 1 ≤ val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W := by
        simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
      have hlv : ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = n + 5 * (p + (0 + 1) + 1) + 1 := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      generalize ([false, true, true, true, true, true, true, true, false, false]).length + ((lv - 1) + 1) = lv1 at key hlv ⊢
      generalize val ([false, true, true, true, true, true, true, true, false, false]) + 2 ^ ([false, true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
      left
      refine ⟨[true] ++ (Y), .O, flag, true, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [true, true, false, false], ?_, ?_, ?_, ?_, by omega, ?_⟩
      · refine ⟨[false, false, true], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
        dsimp only
        refine ⟨by omega, ?_⟩
        right; right; left; exact ⟨rfl, rfl, rfl, by omega, by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true]; omega⟩
      · rw [hP]
        calc walkAux ((true, true) :: ((false, false) :: (pairsOf ([true] ++ (Y))))) .O flag false (0) (p) (d)
            _ = _ := rfl
      · rw [hR] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · intro hd h0
        have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
        exact b0
    next => cases H
  next => cases H

theorem corr_0001h7_1010_v1 : CorrStep f_0001h7_1010_v1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_1010_v1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_1010_v1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_1010_v1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_c_d (r : Nat) (s : Nat) (Z : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, true] ++ (rf s true ++ ([false] ++ (Z))))))) .O flag true 0 p d = walkAux (pairsOf (rf s true ++ ([false] ++ (Z)))) .Q false false 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([false] ++ (rf (2 * r + 3) false ++ ([true, true] ++ (rf s true ++ ([false] ++ (Z)))))) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))))) := by
    rw [show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))))) .O flag true (0) (p) (d)
      _ = walkAux (rf r (false, false) ++ ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_c_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_c [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_c at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next s Z hmc =>
      have hY := matchC_ok _ _ _ hmc
      split at H
      next hc =>
        simp only [Option.some.injEq] at H; subst H
        have hP : pairsOf (false :: X) = (false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))))) := by
          rw [hX, hY, show rf (2 * r + 3) false = rf 3 false ++ (rf (2 * r) false ++ rf 0 false) from rf_split3 r 3 0 false] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
        have hcg := hc
        have hg : 2 ^ (2 * r + 6) = 64 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
        generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0) = W
        have fW : W + (48 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
        have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
        have key : (8 : Int) * (((2 ^ ((rf (5 * r + 12) true ++ [false, false]).length + (lv + 0)) : Nat) : Int) - ((val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 16 := by
          have := termO_add (0 + 1 + 1 + r)
          have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
          have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
          have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
          have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
          have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
          simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
          generalize 2 ^ r = t at *
          generalize 2 ^ lv = T at *
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
          simp only [et0, ev0, eW, eD, ed]
          grind
        have hm1 : 1 ≤ val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * W := by
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
        have hlv : (rf (5 * r + 12) true ++ [false, false]).length + (lv + 0) = n + 5 * (p + (0 + 1 + 1 + r) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        generalize (rf (5 * r + 12) true ++ [false, false]).length + (lv + 0) = lv1 at key hlv ⊢
        generalize val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
        left
        refine ⟨rf s true ++ ([false] ++ (Z)), .Q, false, false, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [false] ++ (rf (2 * r + 3) false ++ ([true, true])), ?_, ?_, ?_, ?_, by omega, ?_⟩
        · refine ⟨[], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
          dsimp only
          refine ⟨by omega, ?_⟩
          left; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, inc_rf_true], by omega, by omega⟩
        · rw [hP]
          calc walkAux ((false, false) :: ((false, false) :: (rf r (false, false) ++ ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))))) .O flag true (0) (p) (d)
              _ = walkAux (rf r (false, false) ++ ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag true (0 + 1 + 1) (p) (d) := rfl
              _ = walkAux ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) .O flag true (0 + 1 + 1 + r) (p) (d) := walkAux_skip00 _ _ _ _ _ _ _
              _ = _ := rfl
        · rw [hX, hY] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
        · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        · intro hd h0
          have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
          exact b0
      next => cases H
    next => cases H
  next => cases H

theorem mp_0001h7_c_e (r : Nat) (s : Nat) (Z : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, true] ++ (rf s true ++ ([false] ++ (Z))))))) .O flag false 0 p d = walkAux (pairsOf (rf s true ++ ([false] ++ (Z)))) .Q false false 0 (p + (0 + 1 + 1 + r) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r)) := by
  have hP : pairsOf ([true] ++ (rf (2 * r + 3) true ++ ([false, true] ++ (rf s true ++ ([false] ++ (Z)))))) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))))) := by
    rw [show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))))) .O flag false (0) (p) (d)
      _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
      _ = walkAux ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
      _ = _ := rfl

theorem cs_0001h7_c_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_c [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_c at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next r Y hm =>
    have hX := matchRun_ok _ _ _ _ _ _ hm
    split at H
    next s Z hmc =>
      have hY := matchC_ok _ _ _ hmc
      split at H
      next hc =>
        simp only [Option.some.injEq] at H; subst H
        have hR := inc_eq_rf (2 * r + 3) R (Y) (by rw [← hXi, hX] <;> rfl)
        have hP : pairsOf (true :: R) = (true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))))) := by
          rw [hR, hY, show rf (2 * r + 3) true = rf 3 true ++ (rf (2 * r) true ++ rf 0 true) from rf_split3 r 3 0 true] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
        have hcg := hc
        have hg : 2 ^ (2 * r + 6) = 64 * 2 ^ (2 * r) := by rw [Nat.pow_add, Nat.mul_comm] <;> rfl
        generalize hW : 1 * vv + 0 * 2 ^ (2 * r) + 2 - (48 * 2 ^ (2 * r) + 0) = W
        have fW : W + (48 * 2 ^ (2 * r) + 0) = 1 * vv + 0 * 2 ^ (2 * r) + 2 := by omega
        have := val_replicate_true (5 * r + 12); have := two_le_pow2 (5 * r + 12) (by omega)
        have key : (8 : Int) * (((2 ^ ((rf (5 * r + 12) true ++ [false, false]).length + (lv + 0)) : Nat) : Int) - ((val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r) : Nat) : Int) + 16 := by
          have := termO_add (0 + 1 + 1 + r)
          have et0 : ((termO (0 + 1 + 1 + r) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1 + 1 + r) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1 + 1 + r) + 5) : Nat) : Int) := by omega
          have ev0 : ((val (rf (5 * r + 12) true) : Nat) : Int) = ((2 ^ (5 * r + 12) : Nat) : Int) - 1 := by omega
          have eW : (W : Int) = 1 * (vv : Int) + 0 * ((2 ^ (2 * r) : Nat) : Int) + 2 - (48 * ((2 ^ (2 * r) : Nat) : Int) + 0) := by omega
          have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
          have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
          simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
          generalize 2 ^ r = t at *
          generalize 2 ^ lv = T at *
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
          simp only [et0, ev0, eW, eD, ed]
          grind
        have hm1 : 1 ≤ val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * W := by
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
        have hlv : (rf (5 * r + 12) true ++ [false, false]).length + (lv + 0) = n + 5 * (p + (0 + 1 + 1 + r) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        generalize (rf (5 * r + 12) true ++ [false, false]).length + (lv + 0) = lv1 at key hlv ⊢
        generalize val (rf (5 * r + 12) true ++ [false, false]) + 2 ^ (rf (5 * r + 12) true ++ [false, false]).length * W = vv1 at key hm1 ⊢
        left
        refine ⟨rf s true ++ ([false] ++ (Z)), .Q, false, false, p + (0 + 1 + 1 + r) + 1, (d) * 2 ^ (5 * (0 + 1 + 1 + r + 1)) + termO (0 + 1 + 1 + r), [true] ++ (rf (2 * r + 3) true ++ ([false, true])), ?_, ?_, ?_, ?_, by omega, ?_⟩
        · refine ⟨[], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
          dsimp only
          refine ⟨by omega, ?_⟩
          left; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, inc_rf_true], by omega, by omega⟩
        · rw [hP]
          calc walkAux ((true, true) :: ((true, true) :: (rf r (true, true) ++ ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))))) .O flag false (0) (p) (d)
              _ = walkAux (rf r (true, true) ++ ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag false (0 + 1 + 1) (p) (d) := rfl
              _ = walkAux ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) .O flag false (0 + 1 + 1 + r) (p) (d) := walkAux_skip11 _ _ _ _ _ _ _
              _ = _ := rfl
        · rw [hR, hY] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
        · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        · intro hd h0
          have b0 := step_lt (d) (termO (0 + 1 + 1 + r)) (0 + 1 + 1 + r) (p) hd h0 (termO_lt _)
          exact b0
      next => cases H
    next => cases H
  next => cases H

theorem corr_0001h7_c : CorrStep f_0001h7_c := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_c at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_c_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_c_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

theorem mp_0001h7_c1_d (s : Nat) (Z : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([false, false, true, true] ++ (rf s true ++ ([false] ++ (Z))))) .O flag true 0 p d = walkAux (pairsOf (rf s true ++ ([false] ++ (Z)))) .Q false false 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([false, false, true, true] ++ (rf s true ++ ([false] ++ (Z)))) = (false, false) :: ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((false, false) :: ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag true (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_c1_d (n lv vv : Nat) (X : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_c1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (false :: X) .O flag true p d := by
  unfold f_0001h7_c1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next s Z hmc =>
      have hY := matchC_ok _ _ _ hmc
      split at H
      next hc =>
        simp only [Option.some.injEq] at H; subst H
        have hP : pairsOf (false :: X) = (false, false) :: ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) := by
          rw [hX, hY] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
        have hcg := hc
        generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 10) = W
        have fW : W + (0 * 1 + 10) = 1 * vv + 0 * 1 + 0 := by omega
        have key : (8 : Int) * (((2 ^ (([true, true, true, true, true, true, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 16 := by
          have := termO_add (0 + 1)
          have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
          have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 10) := by omega
          have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
          have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
          simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
          generalize 2 ^ lv = T at *
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
          simp only [et0, eW, eD, ed]
          grind
        have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * W := by
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
        have hlv : ([true, true, true, true, true, true, true, false, false]).length + (lv + 0) = n + 5 * (p + (0 + 1) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        generalize ([true, true, true, true, true, true, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
        generalize val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
        left
        refine ⟨rf s true ++ ([false] ++ (Z)), .Q, false, false, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [false, false, true, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
        · refine ⟨[], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
          dsimp only
          refine ⟨by omega, ?_⟩
          left; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, inc_rf_true], by omega, by omega⟩
        · rw [hP]
          calc walkAux ((false, false) :: ((true, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag true (0) (p) (d)
              _ = _ := rfl
        · rw [hX, hY] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
        · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        · intro hd h0
          have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
          exact b0
      next => cases H
    next => cases H
  next => cases H

theorem mp_0001h7_c1_e (s : Nat) (Z : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf ([true, true, false, true] ++ (rf s true ++ ([false] ++ (Z))))) .O flag false 0 p d = walkAux (pairsOf (rf s true ++ ([false] ++ (Z)))) .Q false false 0 (p + (0 + 1) + 1) ((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1)) := by
  have hP : pairsOf ([true, true, false, true] ++ (rf s true ++ ([false] ++ (Z)))) = (true, true) :: ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) := by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
  rw [hP]
  calc walkAux ((true, true) :: ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag false (0) (p) (d)
      _ = _ := rfl

theorem cs_0001h7_c1_e (n lv vv : Nat) (X : List Bool) (R : List Bool) (flag : Bool) (p d D : Nat) (o : Out)
    (hT : vv + D = 2 ^ lv) (hXi : X = inc R) (hl : lv = n + 5 * p + 1) (hD : 4 * D = d + 8)
    (H : f_0001h7_c1 [true, false, false, false] true X lv vv = some o) :
    MapNext n o (true :: R) .O flag false p d := by
  unfold f_0001h7_c1 at H
  rw [if_pos ⟨rfl, rfl⟩] at H
  split at H
  next Y hm =>
    have hX := stripL_ok _ _ _ hm
    split at H
    next s Z hmc =>
      have hY := matchC_ok _ _ _ hmc
      split at H
      next hc =>
        simp only [Option.some.injEq] at H; subst H
        have hR := inc_eq_rf (1) R (Y) (by rw [← hXi, hX] <;> rfl)
        have hP : pairsOf (true :: R) = (true, true) :: ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z))))) := by
          rw [hR, hY] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, pairsOf, pairsOf_rf, pairsOf_cons1, List.headD_cons, List.tail_cons]
        have hcg := hc
        generalize hW : 1 * vv + 0 * 1 + 0 - (0 * 1 + 10) = W
        have fW : W + (0 * 1 + 10) = 1 * vv + 0 * 1 + 0 := by omega
        have key : (8 : Int) * (((2 ^ (([true, true, true, true, true, true, true, false, false]).length + (lv + 0)) : Nat) : Int) - ((val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * W : Nat) : Int) + 1) = (((d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1) : Nat) : Int) + 16 := by
          have := termO_add (0 + 1)
          have et0 : ((termO (0 + 1) : Nat) : Int) = 3 * ((2 ^ (7 * (0 + 1) + 7) : Nat) : Int) - ((2 ^ (5 * (0 + 1) + 5) : Nat) : Int) := by omega
          have eW : (W : Int) = 1 * (vv : Int) + 0 * 1 + 0 - (0 * 1 + 10) := by omega
          have eD : (D : Int) = ((2 ^ lv : Nat) : Int) - (vv : Int) := by omega
          have ed : (d : Int) = 4 * (D : Int) - 8 := by omega
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at *
          simp only [Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true] at *
          generalize 2 ^ lv = T at *
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at *
          simp only [et0, eW, eD, ed]
          grind
        have hm1 : 1 ≤ val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * W := by
          simp only [val_append, val, val_replicate_false, List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.mul_add, Nat.add_mul, Nat.pow_add, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul, Nat.mul_one, Nat.one_mul, two_pow_mul_r, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, ite_true, ite_false, Bool.false_eq_true]; omega
        have hlv : ([true, true, true, true, true, true, true, false, false]).length + (lv + 0) = n + 5 * (p + (0 + 1) + 1) := by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        generalize ([true, true, true, true, true, true, true, false, false]).length + (lv + 0) = lv1 at key hlv ⊢
        generalize val ([true, true, true, true, true, true, true, false, false]) + 2 ^ ([true, true, true, true, true, true, true, false, false]).length * W = vv1 at key hm1 ⊢
        left
        refine ⟨rf s true ++ ([false] ++ (Z)), .Q, false, false, p + (0 + 1) + 1, (d) * 2 ^ (5 * (0 + 1 + 1)) + termO (0 + 1), [true, true, false, true], ?_, ?_, ?_, ?_, by omega, ?_⟩
        · refine ⟨[], rfl, hm1, 2 ^ lv1 - (vv1 - 1), ?_⟩
          dsimp only
          refine ⟨by omega, ?_⟩
          left; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append, inc_rf_true], by omega, by omega⟩
        · rw [hP]
          calc walkAux ((true, true) :: ((false, true) :: (pairsOf (rf s true ++ ([false] ++ (Z)))))) .O flag false (0) (p) (d)
              _ = _ := rfl
        · rw [hR, hY] <;> simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.append_assoc, List.append_nil, List.singleton_append]
        · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
        · intro hd h0
          have b0 := step_lt (d) (termO (0 + 1)) (0 + 1) (p) hd h0 (termO_lt _)
          exact b0
      next => cases H
    next => cases H
  next => cases H

theorem corr_0001h7_c1 : CorrStep f_0001h7_c1 := by
  intro n S h X lv vv R mode flag borrow p d o hC H
  obtain ⟨D, hT, hc⟩ := hC
  rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, hX, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl, hD⟩ |
    ⟨rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, hl, hD⟩ | ⟨rfl, rfl, rfl, rfl, ⟨R', rfl, hX⟩, hl, hD⟩
  · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
  · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h <;> cases borrow
    · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
    · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
  · cases h
    · (unfold f_0001h7_c1 at H; rw [if_neg (by decide)] at H; cases H)
    · exact cs_0001h7_c1_d _ _ _ _ _ _ _ _ _ hT hl (by simp only [ite_true, ite_false, Bool.false_eq_true, eq_self_iff_true] at hD; exact hD) H
  · exact cs_0001h7_c1_e _ _ _ _ _ _ _ _ _ _ hT hX hl hD H

end H49767
