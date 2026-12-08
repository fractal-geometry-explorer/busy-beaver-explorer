import RowsBase
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
namespace H65140
open TM

theorem xg11B_rows_0 (s n1 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) ([]) = some (C, a', G', j) → okS ([]) = true → nmis (flat ([])) ≤ 1 → zs ([]) = none → mc (mres (flat ([]))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat ([])) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat ([])) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat ([])) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat ([]))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat ([])))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat ([]))) ≠ 2 ∧ 1 ≤ kn0 (flat ([])))) := by
  intro h h1 h2 h3 hx0
  cases h
  revert h2 hx0
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_1 (s n1 u : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: []) = some (C, a', G', j) → okS (.two (u + 1) :: []) = true → nmis (flat (.two (u + 1) :: [])) ≤ 1 → zs (.two (u + 1) :: []) = none → mc (mres (flat (.two (u + 1) :: []))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: [])) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: [])) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: [])) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: []))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: [])))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: []))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: [])))) := by
  intro h h1 h2 h3 hx0
  cases h
  revert h2 hx0
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_2 (s n1 u k25 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .five (k25 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .five (k25 + 1) :: S) = true → nmis (flat (.two (u + 1) :: .five (k25 + 1) :: S)) ≤ 1 → zs (.two (u + 1) :: .five (k25 + 1) :: S) = none → mc (mres (flat (.two (u + 1) :: .five (k25 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .five (k25 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .five (k25 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .five (k25 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .five (k25 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .five (k25 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .five (k25 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .five (k25 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_3 (s n1 u q25 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .big q25 :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .big q25 :: S) = true → nmis (flat (.two (u + 1) :: .big q25 :: S)) ≤ 1 → zs (.two (u + 1) :: .big q25 :: S) = none → mc (mres (flat (.two (u + 1) :: .big q25 :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .big q25 :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .big q25 :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .big q25 :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .big q25 :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .big q25 :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .big q25 :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .big q25 :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_4 (s n1 u q25 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m0 (q25 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .m0 (q25 + 1) :: S) = true → nmis (flat (.two (u + 1) :: .m0 (q25 + 1) :: S)) ≤ 1 → zs (.two (u + 1) :: .m0 (q25 + 1) :: S) = none → mc (mres (flat (.two (u + 1) :: .m0 (q25 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m0 (q25 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m0 (q25 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m0 (q25 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m0 (q25 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m0 (q25 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m0 (q25 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m0 (q25 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_5 (s n1 u : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 0 :: []) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 0 :: []) = true → nmis (flat (.two (u + 1) :: .m1 0 :: [])) ≤ 1 → zs (.two (u + 1) :: .m1 0 :: []) = none → mc (mres (flat (.two (u + 1) :: .m1 0 :: []))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: [])) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: [])) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 0 :: [])) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 0 :: []))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 0 :: [])))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 0 :: []))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 0 :: [])))) := by
  intro h h1 h2 h3 hx0
  cases h
  revert h2 hx0
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_6 (s n1 u m34 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: []) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: []) = true → nmis (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [])) ≤ 1 → zs (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: []) = none → mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: []))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [])) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [])) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [])) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: []))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [])))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: []))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [])))) := by
  intro h h1 h2 h3 hx0
  cases h
  revert h2 hx0
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_7 (s n1 u m34 k35 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S) = true → nmis (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S)) ≤ 1 → zs (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S) = none → mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_8 (s n1 u m34 q35 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S) = true → nmis (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S)) ≤ 1 → zs (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S) = none → mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_9 (s n1 u k34 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S) = true → nmis (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S)) ≤ 1 → zs (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S) = none → mc (mres (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_10 (s n1 u q34 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 0 :: .big q34 :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 0 :: .big q34 :: S) = true → nmis (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S)) ≤ 1 → zs (.two (u + 1) :: .m1 0 :: .big q34 :: S) = none → mc (mres (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .big q34 :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 0 :: .big q34 :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 0 :: .big q34 :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_11 (s n1 u q25 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.two (u + 1) :: .m1 (q25 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 1) :: .m1 (q25 + 1) :: S) = true → nmis (flat (.two (u + 1) :: .m1 (q25 + 1) :: S)) ≤ 1 → zs (.two (u + 1) :: .m1 (q25 + 1) :: S) = none → mc (mres (flat (.two (u + 1) :: .m1 (q25 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 (q25 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.two (u + 1) :: .m1 (q25 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.two (u + 1) :: .m1 (q25 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.two (u + 1) :: .m1 (q25 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.two (u + 1) :: .m1 (q25 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.two (u + 1) :: .m1 (q25 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.two (u + 1) :: .m1 (q25 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_12 (s n1 k0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.five (k0 + 1) :: S) = some (C, a', G', j) → okS (.five (k0 + 1) :: S) = true → nmis (flat (.five (k0 + 1) :: S)) ≤ 1 → zs (.five (k0 + 1) :: S) = none → mc (mres (flat (.five (k0 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.five (k0 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.five (k0 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.five (k0 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.five (k0 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.five (k0 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.five (k0 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.five (k0 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_13 (s n1 q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.big q0 :: S) = some (C, a', G', j) → okS (.big q0 :: S) = true → nmis (flat (.big q0 :: S)) ≤ 1 → zs (.big q0 :: S) = none → mc (mres (flat (.big q0 :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.big q0 :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.big q0 :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.big q0 :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.big q0 :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.big q0 :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.big q0 :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.big q0 :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_14 (s n1 q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m0 (q0 + 1) :: S) = some (C, a', G', j) → okS (.m0 (q0 + 1) :: S) = true → nmis (flat (.m0 (q0 + 1) :: S)) ≤ 1 → zs (.m0 (q0 + 1) :: S) = none → mc (mres (flat (.m0 (q0 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m0 (q0 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m0 (q0 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m0 (q0 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m0 (q0 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m0 (q0 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m0 (q0 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m0 (q0 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_15 (s n1 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 0 :: []) = some (C, a', G', j) → okS (.m1 0 :: []) = true → nmis (flat (.m1 0 :: [])) ≤ 1 → zs (.m1 0 :: []) = none → mc (mres (flat (.m1 0 :: []))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: [])) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: [])) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 0 :: [])) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: []))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 0 :: [])))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 0 :: []))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 0 :: [])))) := by
  intro h h1 h2 h3 hx0
  cases h
  revert h2 hx0
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_16 (s n1 m9 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 0 :: .two (m9 + 1) :: []) = some (C, a', G', j) → okS (.m1 0 :: .two (m9 + 1) :: []) = true → nmis (flat (.m1 0 :: .two (m9 + 1) :: [])) ≤ 1 → zs (.m1 0 :: .two (m9 + 1) :: []) = none → mc (mres (flat (.m1 0 :: .two (m9 + 1) :: []))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .two (m9 + 1) :: [])) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .two (m9 + 1) :: [])) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 0 :: .two (m9 + 1) :: [])) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m9 + 1) :: []))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 0 :: .two (m9 + 1) :: [])))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 0 :: .two (m9 + 1) :: []))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 0 :: .two (m9 + 1) :: [])))) := by
  intro h h1 h2 h3 hx0
  cases h
  revert h2 hx0
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_17 (s n1 m9 k10 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S) = some (C, a', G', j) → okS (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S) = true → nmis (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S)) ≤ 1 → zs (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S) = none → mc (mres (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_18 (s n1 m9 q10 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 0 :: .two (m9 + 1) :: .big q10 :: S) = some (C, a', G', j) → okS (.m1 0 :: .two (m9 + 1) :: .big q10 :: S) = true → nmis (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S)) ≤ 1 → zs (.m1 0 :: .two (m9 + 1) :: .big q10 :: S) = none → mc (mres (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 0 :: .two (m9 + 1) :: .big q10 :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_19 (s n1 k9 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 0 :: .five (k9 + 1) :: S) = some (C, a', G', j) → okS (.m1 0 :: .five (k9 + 1) :: S) = true → nmis (flat (.m1 0 :: .five (k9 + 1) :: S)) ≤ 1 → zs (.m1 0 :: .five (k9 + 1) :: S) = none → mc (mres (flat (.m1 0 :: .five (k9 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .five (k9 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .five (k9 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 0 :: .five (k9 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .five (k9 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 0 :: .five (k9 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 0 :: .five (k9 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 0 :: .five (k9 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_20 (s n1 q9 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 0 :: .big q9 :: S) = some (C, a', G', j) → okS (.m1 0 :: .big q9 :: S) = true → nmis (flat (.m1 0 :: .big q9 :: S)) ≤ 1 → zs (.m1 0 :: .big q9 :: S) = none → mc (mres (flat (.m1 0 :: .big q9 :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .big q9 :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 0 :: .big q9 :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 0 :: .big q9 :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 0 :: .big q9 :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 0 :: .big q9 :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 0 :: .big q9 :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 0 :: .big q9 :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows_21 (s n1 q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg11B (s) (n1) (.m1 (q0 + 1) :: S) = some (C, a', G', j) → okS (.m1 (q0 + 1) :: S) = true → nmis (flat (.m1 (q0 + 1) :: S)) ≤ 1 → zs (.m1 (q0 + 1) :: S) = none → mc (mres (flat (.m1 (q0 + 1) :: S))) ≠ 0 →
    C = 3 :: List.replicate (n1) 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 (q0 + 1) :: S)) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * (s) + 1) 2 ++ 1 :: flat (.m1 (q0 + 1) :: S)) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * (s) + 1 + psum (flat (.m1 (q0 + 1) :: S)) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat (.m1 (q0 + 1) :: S))) ∧ kn20 G' ≤ 2 * (s) + 1 + kn0 (flat (.m1 (q0 + 1) :: S)))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat (.m1 (q0 + 1) :: S))) ≠ 2 ∧ 1 ≤ kn0 (flat (.m1 (q0 + 1) :: S)))) := by
  intro h h1 h2 h3 hx0
  cases h
  have mf := mfacts (flat S)
  revert h2 hx0 mf
  simp (disch := omega) only [flat, Sg.gs, List.cons_append, List.nil_append, List.singleton_append,
    List.append_assoc, List.append_nil, List.replicate_succ, psum, psum_append, psum_rep, nmis, nmis_append,
    nmis_rep, mc_mres_cons, mc_mres2_cons, mc_mres_nil, mc_mres2_nil, r2_mres, r2_mres2, r5_mres, r5_mres2, r2_kn0,
    r2_kn20, r5_kn0, r5_kn20, kn0_cons, kn20_cons, kn0_nil, kn20_nil, vh_r2, vh_r2', r2_mres', r2_mres2', r5_mres', r5_mres2', r2_kn0', r2_kn20', r5_kn0',
    r5_kn20', Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul, Nat.sub_self, Nat.add_sub_cancel, Nat.zero_add,
    Nat.add_zero, Nat.pow_zero, mc_none, mc_some, List.headD, Eb, Eb_append, Eb_rep, nz, nz_append, nz_rep, reduceIte, ite_true, ite_false, Nat.add_one_ne_zero, Nat.add_one_sub_one, vh, lowv, true_and, and_true, true_or, or_true, and_self]
  repeat' split
  all_goals (intros; pow_facts; omega)

theorem xg11B_rows : ∀ {s n : Nat} {S : List Sg} {C : List Nat} {a' j : Nat} {G' : List Nat},
    xg11B s n S = some (C, a', G', j) → okS S = true → nmis (flat S) ≤ 1 → zs S = none → mc (mres (flat S)) ≠ 0 →
    C = 3 :: List.replicate n 1 ∧ j = 2 ∧ a' = 1 ∧ nmis G' ≤ 2 ∧
    vh 1 G' ≤ vh 1 (List.replicate (2 * s + 1) 2 ++ 1 :: flat S) + 2 ∧
    2 * vh 1 G' ≤ vh 1 (List.replicate (2 * s + 1) 2 ++ 1 :: flat S) + 3 ∧
    mc (mres G') ≠ 1 ∧ (mc (mres G') = 2 ∨ lowv 1 G' = 1) ∧
    psum G' ≤ 2 * s + 1 + psum (flat S) + 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = mc (mres (flat S)) ∧ kn20 G' ≤ 2 * s + 1 + kn0 (flat S))) ∧
    (mc (mres2 G') = 2 ∨ (mc (mres (flat S)) ≠ 2 ∧ 1 ≤ kn0 (flat S)))
  | s, n1, [], _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_0 s n1 h h1 h2 h3 hx0
  | s, _, .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .two (u + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_1 s n1 u h h1 h2 h3 hx0
  | s, _, .two (u + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, _, .two (u + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .two (u + 1) :: .five (k25 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_2 s n1 u k25 S h h1 h2 h3 hx0
  | s, n1, .two (u + 1) :: .big q25 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_3 s n1 u q25 S h h1 h2 h3 hx0
  | s, _, .two (u + 1) :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | s, n1, .two (u + 1) :: .m0 (q25 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_4 s n1 u q25 S h h1 h2 h3 hx0
  | s, n1, .two (u + 1) :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_5 s n1 u h h1 h2 h3 hx0
  | s, _, .two (u + 1) :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_6 s n1 u m34 h h1 h2 h3 hx0
  | s, _, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, _, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .five (k35 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_7 s n1 u m34 k35 S h h1 h2 h3 hx0
  | s, n1, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .big q35 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_8 s n1 u m34 q35 S h h1 h2 h3 hx0
  | s, _, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, _, .two (u + 1) :: .m1 0 :: .two (m34 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, _, .two (u + 1) :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .two (u + 1) :: .m1 0 :: .five (k34 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_9 s n1 u k34 S h h1 h2 h3 hx0
  | s, n1, .two (u + 1) :: .m1 0 :: .big q34 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_10 s n1 u q34 S h h1 h2 h3 hx0
  | s, _, .two (u + 1) :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, _, .two (u + 1) :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, n1, .two (u + 1) :: .m1 (q25 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_11 s n1 u q25 S h h1 h2 h3 hx0
  | s, _, .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .five (k0 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_12 s n1 k0 S h h1 h2 h3 hx0
  | s, n1, .big q0 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_13 s n1 q0 S h h1 h2 h3 hx0
  | s, _, .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | s, n1, .m0 (q0 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_14 s n1 q0 S h h1 h2 h3 hx0
  | s, n1, .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_15 s n1 h h1 h2 h3 hx0
  | s, _, .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .m1 0 :: .two (m9 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_16 s n1 m9 h h1 h2 h3 hx0
  | s, _, .m1 0 :: .two (m9 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, _, .m1 0 :: .two (m9 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .m1 0 :: .two (m9 + 1) :: .five (k10 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_17 s n1 m9 k10 S h h1 h2 h3 hx0
  | s, n1, .m1 0 :: .two (m9 + 1) :: .big q10 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_18 s n1 m9 q10 S h h1 h2 h3 hx0
  | s, _, .m1 0 :: .two (m9 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, _, .m1 0 :: .two (m9 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, _, .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | s, n1, .m1 0 :: .five (k9 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_19 s n1 k9 S h h1 h2 h3 hx0
  | s, n1, .m1 0 :: .big q9 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_20 s n1 q9 S h h1 h2 h3 hx0
  | s, _, .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, _, .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | s, n1, .m1 (q0 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg11B_rows_21 s n1 q0 S h h1 h2 h3 hx0

end H65140
