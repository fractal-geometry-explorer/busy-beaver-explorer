import RowsBase
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
namespace H65140
open TM

theorem xanu_rows_0 {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) ([]) = some ⟨W', a', G'⟩ → okS ([]) = true → nmis (flat ([])) + 2 * nz (flat ([])) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat ([])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat ([])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat ([])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat ([]))) ∧ kn20 G' + 1 ≤ kn0 (flat ([])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_1 {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: []) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: []) = true → nmis (flat (.two (m0 + 1) :: [])) + 2 * nz (flat (.two (m0 + 1) :: [])) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_2 (k1 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .five (k1 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .five (k1 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .five (k1 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_3 (q1 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .big q1 :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .big q1 :: S) = true → nmis (flat (.two (m0 + 1) :: .big q1 :: S)) + 2 * nz (flat (.two (m0 + 1) :: .big q1 :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .big q1 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .big q1 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .big q1 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .big q1 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .big q1 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_4 {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 0 :: []) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: []) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: [])) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: [])) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_5 (m2 : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: []) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: []) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_6 (m2 k3 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_7 (m2 q3 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_8 (k2 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_9 (q2 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 0 :: .big q2 :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .big q2 :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_10 (q1 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.two (m0 + 1) :: .m1 (q1 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 (q1 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_11 (k0 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.five (k0 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.five (k0 + 1) :: S) = true → nmis (flat (.five (k0 + 1) :: S)) + 2 * nz (flat (.five (k0 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.five (k0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.five (k0 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.five (k0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.five (k0 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.five (k0 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_12 (q0 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.big q0 :: S) = some ⟨W', a', G'⟩ → okS (.big q0 :: S) = true → nmis (flat (.big q0 :: S)) + 2 * nz (flat (.big q0 :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.big q0 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.big q0 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.big q0 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.big q0 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.big q0 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_13 {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 0 :: []) = some ⟨W', a', G'⟩ → okS (.m1 0 :: []) = true → nmis (flat (.m1 0 :: [])) + 2 * nz (flat (.m1 0 :: [])) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_14 (m4 : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 0 :: .two (m4 + 1) :: []) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .two (m4 + 1) :: []) = true → nmis (flat (.m1 0 :: .two (m4 + 1) :: [])) + 2 * nz (flat (.m1 0 :: .two (m4 + 1) :: [])) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .two (m4 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m4 + 1) :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .two (m4 + 1) :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_15 (m4 k5 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S) = true → nmis (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 2 * nz (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_16 (m4 q5 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 0 :: .two (m4 + 1) :: .big q5 :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .two (m4 + 1) :: .big q5 :: S) = true → nmis (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 2 * nz (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_17 (k4 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 0 :: .five (k4 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .five (k4 + 1) :: S) = true → nmis (flat (.m1 0 :: .five (k4 + 1) :: S)) + 2 * nz (flat (.m1 0 :: .five (k4 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .five (k4 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .five (k4 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .five (k4 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .five (k4 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .five (k4 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_18 (q4 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 0 :: .big q4 :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .big q4 :: S) = true → nmis (flat (.m1 0 :: .big q4 :: S)) + 2 * nz (flat (.m1 0 :: .big q4 :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .big q4 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .big q4 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .big q4 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .big q4 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .big q4 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_19 (q0 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu (0) (.m1 (q0 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.m1 (q0 + 1) :: S) = true → nmis (flat (.m1 (q0 + 1) :: S)) + 2 * nz (flat (.m1 (q0 + 1) :: S)) ≤ 1 →
    W' = (if (0) = 0 then [6] else 5 :: (List.replicate ((0) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 (q0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 (q0 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 (q0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 (q0 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 (q0 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_20 (c : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) ([]) = some ⟨W', a', G'⟩ → okS ([]) = true → nmis (flat ([])) + 2 * nz (flat ([])) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat ([])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat ([])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat ([])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat ([]))) ∧ kn20 G' + 1 ≤ kn0 (flat ([])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_21 (c : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: []) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: []) = true → nmis (flat (.two (m0 + 1) :: [])) + 2 * nz (flat (.two (m0 + 1) :: [])) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_22 (c k1 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .five (k1 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .five (k1 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .five (k1 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .five (k1 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_23 (c q1 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .big q1 :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .big q1 :: S) = true → nmis (flat (.two (m0 + 1) :: .big q1 :: S)) + 2 * nz (flat (.two (m0 + 1) :: .big q1 :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .big q1 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .big q1 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .big q1 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .big q1 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .big q1 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_24 (c : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 0 :: []) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: []) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: [])) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: [])) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_25 (c m2 : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: []) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: []) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_26 (c m2 k3 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_27 (c m2 q3 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_28 (c k2 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_29 (c q2 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 0 :: .big q2 :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 0 :: .big q2 :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 0 :: .big q2 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_30 (c q1 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.two (m0 + 1) :: .m1 (q1 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.two (m0 + 1) :: .m1 (q1 + 1) :: S) = true → nmis (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 2 * nz (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.two (m0 + 1) :: .m1 (q1 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_31 (c k0 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.five (k0 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.five (k0 + 1) :: S) = true → nmis (flat (.five (k0 + 1) :: S)) + 2 * nz (flat (.five (k0 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.five (k0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.five (k0 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.five (k0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.five (k0 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.five (k0 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_32 (c q0 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.big q0 :: S) = some ⟨W', a', G'⟩ → okS (.big q0 :: S) = true → nmis (flat (.big q0 :: S)) + 2 * nz (flat (.big q0 :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.big q0 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.big q0 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.big q0 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.big q0 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.big q0 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_33 (c : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 0 :: []) = some ⟨W', a', G'⟩ → okS (.m1 0 :: []) = true → nmis (flat (.m1 0 :: [])) + 2 * nz (flat (.m1 0 :: [])) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_34 (c m4 : Nat) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 0 :: .two (m4 + 1) :: []) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .two (m4 + 1) :: []) = true → nmis (flat (.m1 0 :: .two (m4 + 1) :: [])) + 2 * nz (flat (.m1 0 :: .two (m4 + 1) :: [])) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: [])) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .two (m4 + 1) :: [])) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m4 + 1) :: []))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .two (m4 + 1) :: [])))) := by
  intro h h1 h2
  cases h
  revert h2 
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_35 (c m4 k5 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S) = true → nmis (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 2 * nz (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_36 (c m4 q5 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 0 :: .two (m4 + 1) :: .big q5 :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .two (m4 + 1) :: .big q5 :: S) = true → nmis (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 2 * nz (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .two (m4 + 1) :: .big q5 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_37 (c k4 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 0 :: .five (k4 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .five (k4 + 1) :: S) = true → nmis (flat (.m1 0 :: .five (k4 + 1) :: S)) + 2 * nz (flat (.m1 0 :: .five (k4 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .five (k4 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .five (k4 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .five (k4 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .five (k4 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .five (k4 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_38 (c q4 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 0 :: .big q4 :: S) = some ⟨W', a', G'⟩ → okS (.m1 0 :: .big q4 :: S) = true → nmis (flat (.m1 0 :: .big q4 :: S)) + 2 * nz (flat (.m1 0 :: .big q4 :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 0 :: .big q4 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 0 :: .big q4 :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 0 :: .big q4 :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .big q4 :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 0 :: .big q4 :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows_39 (c q0 : Nat) (S : List Sg) {W' : List Nat} {a' : Nat} {G' : List Nat} :
    xanu ((c + 1)) (.m1 (q0 + 1) :: S) = some ⟨W', a', G'⟩ → okS (.m1 (q0 + 1) :: S) = true → nmis (flat (.m1 (q0 + 1) :: S)) + 2 * nz (flat (.m1 (q0 + 1) :: S)) ≤ 1 →
    W' = (if ((c + 1)) = 0 then [6] else 5 :: (List.replicate (((c + 1)) - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat (.m1 (q0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat (.m1 (q0 + 1) :: S)) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat (.m1 (q0 + 1) :: S)) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 (q0 + 1) :: S))) ∧ kn20 G' + 1 ≤ kn0 (flat (.m1 (q0 + 1) :: S)))) := by
  intro h h1 h2
  cases h
  have mf := mfacts (flat S)
  revert h2  mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xanu_rows : ∀ {c : Nat} {S : List Sg} {W' : List Nat} {a' : Nat} {G' : List Nat},
    xanu c S = some ⟨W', a', G'⟩ → okS S = true → nmis (flat S) + 2 * nz (flat S) ≤ 1 →
    W' = (if c = 0 then [6] else 5 :: (List.replicate (c - 1) 1 ++ [] ++ [2])) ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (flat S) + 2 ∧
    (mc (mres G') = 1 ∨ 2 * vh 1 G' ≤ vh 1 (flat S) + 3) ∧
    mc (mres G') ≠ 2 ∧ lowv 1 G' = 1 ∧
    psum G' ≤ psum (flat S) + 2 ∧
    (mc (mres G') = 1 ∨ mc (mres2 G') = 2) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat S)) ∧ kn20 G' + 1 ≤ kn0 (flat S)))
  | 0, [], _, _, _, h, h1, h2 => xanu_rows_0  h h1 h2
  | 0, .two 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: [], _, _, _, h, h1, h2 => xanu_rows_1  h h1 h2
  | 0, .two (m0 + 1) :: .two _ :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: .five (k1 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_2 k1 S h h1 h2
  | 0, .two (m0 + 1) :: .big q1 :: S, _, _, _, h, h1, h2 => xanu_rows_3 q1 S h h1 h2
  | 0, .two (m0 + 1) :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (m0 + 1) :: .m1 0 :: [], _, _, _, h, h1, h2 => xanu_rows_4  h h1 h2
  | 0, .two (m0 + 1) :: .m1 0 :: .two 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [], _, _, _, h, h1, h2 => xanu_rows_5 m2 h h1 h2
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .two _ :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_6 m2 k3 S h h1 h2
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S, _, _, _, h, h1, h2 => xanu_rows_7 m2 q3 S h h1 h2
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (m0 + 1) :: .m1 0 :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_8 k2 S h h1 h2
  | 0, .two (m0 + 1) :: .m1 0 :: .big q2 :: S, _, _, _, h, h1, h2 => xanu_rows_9 q2 S h h1 h2
  | 0, .two (m0 + 1) :: .m1 0 :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (m0 + 1) :: .m1 0 :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (m0 + 1) :: .m1 (q1 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_10 q1 S h h1 h2
  | 0, .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .five (k0 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_11 k0 S h h1 h2
  | 0, .big q0 :: S, _, _, _, h, h1, h2 => xanu_rows_12 q0 S h h1 h2
  | 0, .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: [], _, _, _, h, h1, h2 => xanu_rows_13  h h1 h2
  | 0, .m1 0 :: .two 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .two (m4 + 1) :: [], _, _, _, h, h1, h2 => xanu_rows_14 m4 h h1 h2
  | 0, .m1 0 :: .two (m4 + 1) :: .two _ :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .two (m4 + 1) :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_15 m4 k5 S h h1 h2
  | 0, .m1 0 :: .two (m4 + 1) :: .big q5 :: S, _, _, _, h, h1, h2 => xanu_rows_16 m4 q5 S h h1 h2
  | 0, .m1 0 :: .two (m4 + 1) :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: .two (m4 + 1) :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .five (k4 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_17 k4 S h h1 h2
  | 0, .m1 0 :: .big q4 :: S, _, _, _, h, h1, h2 => xanu_rows_18 q4 S h h1 h2
  | 0, .m1 0 :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 (q0 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_19 q0 S h h1 h2
  | (c + 1), [], _, _, _, h, h1, h2 => xanu_rows_20 c h h1 h2
  | (c + 1), .two 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: [], _, _, _, h, h1, h2 => xanu_rows_21 c h h1 h2
  | (c + 1), .two (m0 + 1) :: .two _ :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: .five (k1 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_22 c k1 S h h1 h2
  | (c + 1), .two (m0 + 1) :: .big q1 :: S, _, _, _, h, h1, h2 => xanu_rows_23 c q1 S h h1 h2
  | (c + 1), .two (m0 + 1) :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .two (m0 + 1) :: .m1 0 :: [], _, _, _, h, h1, h2 => xanu_rows_24 c h h1 h2
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: [], _, _, _, h, h1, h2 => xanu_rows_25 c m2 h h1 h2
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .two _ :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .five (k3 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_26 c m2 k3 S h h1 h2
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .big q3 :: S, _, _, _, h, h1, h2 => xanu_rows_27 c m2 q3 S h h1 h2
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .two (m2 + 1) :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .five (k2 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_28 c k2 S h h1 h2
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .big q2 :: S, _, _, _, h, h1, h2 => xanu_rows_29 c q2 S h h1 h2
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .two (m0 + 1) :: .m1 0 :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .two (m0 + 1) :: .m1 (q1 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_30 c q1 S h h1 h2
  | (c + 1), .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .five (k0 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_31 c k0 S h h1 h2
  | (c + 1), .big q0 :: S, _, _, _, h, h1, h2 => xanu_rows_32 c q0 S h h1 h2
  | (c + 1), .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .m1 0 :: [], _, _, _, h, h1, h2 => xanu_rows_33 c h h1 h2
  | (c + 1), .m1 0 :: .two 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .m1 0 :: .two (m4 + 1) :: [], _, _, _, h, h1, h2 => xanu_rows_34 c m4 h h1 h2
  | (c + 1), .m1 0 :: .two (m4 + 1) :: .two _ :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .m1 0 :: .two (m4 + 1) :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .m1 0 :: .two (m4 + 1) :: .five (k5 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_35 c m4 k5 S h h1 h2
  | (c + 1), .m1 0 :: .two (m4 + 1) :: .big q5 :: S, _, _, _, h, h1, h2 => xanu_rows_36 c m4 q5 S h h1 h2
  | (c + 1), .m1 0 :: .two (m4 + 1) :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .m1 0 :: .two (m4 + 1) :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .m1 0 :: .five 0 :: _, _, _, _, h, h1, h2 => by simp [okS, notTwo, notFive] at h1
  | (c + 1), .m1 0 :: .five (k4 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_37 c k4 S h h1 h2
  | (c + 1), .m1 0 :: .big q4 :: S, _, _, _, h, h1, h2 => xanu_rows_38 c q4 S h h1 h2
  | (c + 1), .m1 0 :: .m0 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .m1 0 :: .m1 _ :: _, _, _, _, h, h1, h2 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, nz_append, nz, nz_rep, List.cons_append,
      List.nil_append, List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (c + 1), .m1 (q0 + 1) :: S, _, _, _, h, h1, h2 => xanu_rows_39 c q0 S h h1 h2

end H65140
