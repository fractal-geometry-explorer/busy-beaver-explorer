import RowsBase
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
namespace H65140
open TM

theorem xg00_rows_0 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) ([]) = some (C, a', G', j) → okS ([]) = true → nmis (flat ([])) ≤ 1 → zs ([]) = none → mc (mres (flat ([]))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat ([])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat ([]))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat ([])) ∧ 2 ≤ kn0 (flat ([])))) := by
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

theorem xg00_rows_1 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: []) = some (C, a', G', j) → okS (.two 1 :: []) = true → nmis (flat (.two 1 :: [])) ≤ 1 → zs (.two 1 :: []) = none → mc (mres (flat (.two 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: [])))) := by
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

theorem xg00_rows_2 (k7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .five (k7 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .five (k7 + 1) :: S) = true → nmis (flat (.two 1 :: .five (k7 + 1) :: S)) ≤ 1 → zs (.two 1 :: .five (k7 + 1) :: S) = none → mc (mres (flat (.two 1 :: .five (k7 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .five (k7 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .five (k7 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .five (k7 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .five (k7 + 1) :: S)))) := by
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

theorem xg00_rows_3 (q7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .big q7 :: S) = some (C, a', G', j) → okS (.two 1 :: .big q7 :: S) = true → nmis (flat (.two 1 :: .big q7 :: S)) ≤ 1 → zs (.two 1 :: .big q7 :: S) = none → mc (mres (flat (.two 1 :: .big q7 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .big q7 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .big q7 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .big q7 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .big q7 :: S)))) := by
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

theorem xg00_rows_4 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 1 :: []) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: []) = true → nmis (flat (.two 1 :: .m0 1 :: [])) ≤ 1 → zs (.two 1 :: .m0 1 :: []) = none → mc (mres (flat (.two 1 :: .m0 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 1 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: [])))) := by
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

theorem xg00_rows_5 (m8 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 1 :: .two (m8 + 1) :: []) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .two (m8 + 1) :: []) = true → nmis (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])) ≤ 1 → zs (.two 1 :: .m0 1 :: .two (m8 + 1) :: []) = none → mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])))) := by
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

theorem xg00_rows_6 (m8 k9 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)))) := by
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

theorem xg00_rows_7 (m8 q9 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)))) := by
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

theorem xg00_rows_8 (k8 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 1 :: .five (k8 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .five (k8 + 1) :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .five (k8 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)))) := by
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

theorem xg00_rows_9 (q8 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 1 :: .big q8 :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .big q8 :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .big q8 :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .big q8 :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .big q8 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 1 :: .big q8 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .big q8 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .big q8 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .big q8 :: S)))) := by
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

theorem xg00_rows_10 (q7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m0 (q7 + 2) :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 (q7 + 2) :: S) = true → nmis (flat (.two 1 :: .m0 (q7 + 2) :: S)) ≤ 1 → zs (.two 1 :: .m0 (q7 + 2) :: S) = none → mc (mres (flat (.two 1 :: .m0 (q7 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m0 (q7 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 (q7 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m0 (q7 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 (q7 + 2) :: S)))) := by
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

theorem xg00_rows_11 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: []) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: []) = true → nmis (flat (.two 1 :: .m1 0 :: [])) ≤ 1 → zs (.two 1 :: .m1 0 :: []) = none → mc (mres (flat (.two 1 :: .m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: [])))) := by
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

theorem xg00_rows_12 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .two 1 :: []) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two 1 :: []) = true → nmis (flat (.two 1 :: .m1 0 :: .two 1 :: [])) ≤ 1 → zs (.two 1 :: .m1 0 :: .two 1 :: []) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .two 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: [])))) := by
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

theorem xg00_rows_13 (k11 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)))) := by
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

theorem xg00_rows_14 (q11 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)))) := by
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

theorem xg00_rows_15 (m10 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .two (m10 + 2) :: []) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two (m10 + 2) :: []) = true → nmis (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])) ≤ 1 → zs (.two 1 :: .m1 0 :: .two (m10 + 2) :: []) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])))) := by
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

theorem xg00_rows_16 (m10 k12 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)))) := by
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

theorem xg00_rows_17 (m10 q12 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)))) := by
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

theorem xg00_rows_18 (k10 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .five (k10 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .five (k10 + 1) :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .five (k10 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)))) := by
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

theorem xg00_rows_19 (q10 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 0 :: .big q10 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .big q10 :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .big q10 :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .big q10 :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .big q10 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 0 :: .big q10 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .big q10 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .big q10 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .big q10 :: S)))) := by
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

theorem xg00_rows_20 (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 1 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 1 :: S) = true → nmis (flat (.two 1 :: .m1 1 :: S)) ≤ 1 → zs (.two 1 :: .m1 1 :: S) = none → mc (mres (flat (.two 1 :: .m1 1 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 1 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 1 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 1 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 1 :: S)))) := by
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

theorem xg00_rows_21 (q7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 1 :: .m1 (q7 + 2) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 (q7 + 2) :: S) = true → nmis (flat (.two 1 :: .m1 (q7 + 2) :: S)) ≤ 1 → zs (.two 1 :: .m1 (q7 + 2) :: S) = none → mc (mres (flat (.two 1 :: .m1 (q7 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 1 :: .m1 (q7 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 (q7 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 1 :: .m1 (q7 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 (q7 + 2) :: S)))) := by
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

theorem xg00_rows_22 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: []) = some (C, a', G', j) → okS (.two 2 :: []) = true → nmis (flat (.two 2 :: [])) ≤ 1 → zs (.two 2 :: []) = none → mc (mres (flat (.two 2 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: [])) ∧ 2 ≤ kn0 (flat (.two 2 :: [])))) := by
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

theorem xg00_rows_23 (k13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .five (k13 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .five (k13 + 1) :: S) = true → nmis (flat (.two 2 :: .five (k13 + 1) :: S)) ≤ 1 → zs (.two 2 :: .five (k13 + 1) :: S) = none → mc (mres (flat (.two 2 :: .five (k13 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .five (k13 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .five (k13 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .five (k13 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .five (k13 + 1) :: S)))) := by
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

theorem xg00_rows_24 (q13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .big q13 :: S) = some (C, a', G', j) → okS (.two 2 :: .big q13 :: S) = true → nmis (flat (.two 2 :: .big q13 :: S)) ≤ 1 → zs (.two 2 :: .big q13 :: S) = none → mc (mres (flat (.two 2 :: .big q13 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .big q13 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .big q13 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .big q13 :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .big q13 :: S)))) := by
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

theorem xg00_rows_25 (q13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m0 (q13 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m0 (q13 + 1) :: S) = true → nmis (flat (.two 2 :: .m0 (q13 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m0 (q13 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m0 (q13 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m0 (q13 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m0 (q13 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m0 (q13 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m0 (q13 + 1) :: S)))) := by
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

theorem xg00_rows_26 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 0 :: []) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: []) = true → nmis (flat (.two 2 :: .m1 0 :: [])) ≤ 1 → zs (.two 2 :: .m1 0 :: []) = none → mc (mres (flat (.two 2 :: .m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: [])))) := by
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

theorem xg00_rows_27 (m14 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 0 :: .two (m14 + 1) :: []) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .two (m14 + 1) :: []) = true → nmis (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])) ≤ 1 → zs (.two 2 :: .m1 0 :: .two (m14 + 1) :: []) = none → mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])))) := by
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

theorem xg00_rows_28 (m14 k15 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)))) := by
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

theorem xg00_rows_29 (m14 q15 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)))) := by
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

theorem xg00_rows_30 (k14 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 0 :: .five (k14 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .five (k14 + 1) :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .five (k14 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)))) := by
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

theorem xg00_rows_31 (q14 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 0 :: .big q14 :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .big q14 :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .big q14 :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .big q14 :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .big q14 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 0 :: .big q14 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .big q14 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .big q14 :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .big q14 :: S)))) := by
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

theorem xg00_rows_32 (q13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two 2 :: .m1 (q13 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 (q13 + 1) :: S) = true → nmis (flat (.two 2 :: .m1 (q13 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m1 (q13 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m1 (q13 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two 2 :: .m1 (q13 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 (q13 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two 2 :: .m1 (q13 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 (q13 + 1) :: S)))) := by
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

theorem xg00_rows_33 (u : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: []) = some (C, a', G', j) → okS (.two (u + 3) :: []) = true → nmis (flat (.two (u + 3) :: [])) ≤ 1 → zs (.two (u + 3) :: []) = none → mc (mres (flat (.two (u + 3) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: [])) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: [])))) := by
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

theorem xg00_rows_34 (u k16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .five (k16 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .five (k16 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .five (k16 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .five (k16 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .five (k16 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .five (k16 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .five (k16 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .five (k16 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .five (k16 + 1) :: S)))) := by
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

theorem xg00_rows_35 (u q16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .big q16 :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .big q16 :: S) = true → nmis (flat (.two (u + 3) :: .big q16 :: S)) ≤ 1 → zs (.two (u + 3) :: .big q16 :: S) = none → mc (mres (flat (.two (u + 3) :: .big q16 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .big q16 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .big q16 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .big q16 :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .big q16 :: S)))) := by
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

theorem xg00_rows_36 (u q16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m0 (q16 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m0 (q16 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m0 (q16 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m0 (q16 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m0 (q16 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)))) := by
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

theorem xg00_rows_37 (u : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 0 :: []) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: []) = true → nmis (flat (.two (u + 3) :: .m1 0 :: [])) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: []) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: [])))) := by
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

theorem xg00_rows_38 (u m17 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])))) := by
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

theorem xg00_rows_39 (u m17 k18 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)))) := by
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

theorem xg00_rows_40 (u m17 q18 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)))) := by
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

theorem xg00_rows_41 (u k17 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)))) := by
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

theorem xg00_rows_42 (u q17 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 0 :: .big q17 :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .big q17 :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .big q17 :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)))) := by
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

theorem xg00_rows_43 (u q16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.two (u + 3) :: .m1 (q16 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 (q16 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 (q16 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 (q16 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 (q16 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)))) := by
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

theorem xg00_rows_44 (k0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.five (k0 + 1) :: S) = some (C, a', G', j) → okS (.five (k0 + 1) :: S) = true → nmis (flat (.five (k0 + 1) :: S)) ≤ 1 → zs (.five (k0 + 1) :: S) = none → mc (mres (flat (.five (k0 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.five (k0 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.five (k0 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.five (k0 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.five (k0 + 1) :: S)))) := by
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

theorem xg00_rows_45 (q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.big q0 :: S) = some (C, a', G', j) → okS (.big q0 :: S) = true → nmis (flat (.big q0 :: S)) ≤ 1 → zs (.big q0 :: S) = none → mc (mres (flat (.big q0 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.big q0 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.big q0 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.big q0 :: S)) ∧ 2 ≤ kn0 (flat (.big q0 :: S)))) := by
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

theorem xg00_rows_46 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 1 :: []) = some (C, a', G', j) → okS (.m0 1 :: []) = true → nmis (flat (.m0 1 :: [])) ≤ 1 → zs (.m0 1 :: []) = none → mc (mres (flat (.m0 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 1 :: [])) ∧ 2 ≤ kn0 (flat (.m0 1 :: [])))) := by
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

theorem xg00_rows_47 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 1 :: .two (m1 + 1) :: []) = some (C, a', G', j) → okS (.m0 1 :: .two (m1 + 1) :: []) = true → nmis (flat (.m0 1 :: .two (m1 + 1) :: [])) ≤ 1 → zs (.m0 1 :: .two (m1 + 1) :: []) = none → mc (mres (flat (.m0 1 :: .two (m1 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 1 :: .two (m1 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .two (m1 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 1 :: .two (m1 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.m0 1 :: .two (m1 + 1) :: [])))) := by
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

theorem xg00_rows_48 (k2 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S) = some (C, a', G', j) → okS (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S) = true → nmis (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)) ≤ 1 → zs (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S) = none → mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)))) := by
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

theorem xg00_rows_49 (q2 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 1 :: .two (m1 + 1) :: .big q2 :: S) = some (C, a', G', j) → okS (.m0 1 :: .two (m1 + 1) :: .big q2 :: S) = true → nmis (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)) ≤ 1 → zs (.m0 1 :: .two (m1 + 1) :: .big q2 :: S) = none → mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)))) := by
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

theorem xg00_rows_50 (k1 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 1 :: .five (k1 + 1) :: S) = some (C, a', G', j) → okS (.m0 1 :: .five (k1 + 1) :: S) = true → nmis (flat (.m0 1 :: .five (k1 + 1) :: S)) ≤ 1 → zs (.m0 1 :: .five (k1 + 1) :: S) = none → mc (mres (flat (.m0 1 :: .five (k1 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 1 :: .five (k1 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .five (k1 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 1 :: .five (k1 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .five (k1 + 1) :: S)))) := by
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

theorem xg00_rows_51 (q1 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 1 :: .big q1 :: S) = some (C, a', G', j) → okS (.m0 1 :: .big q1 :: S) = true → nmis (flat (.m0 1 :: .big q1 :: S)) ≤ 1 → zs (.m0 1 :: .big q1 :: S) = none → mc (mres (flat (.m0 1 :: .big q1 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 1 :: .big q1 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .big q1 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 1 :: .big q1 :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .big q1 :: S)))) := by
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

theorem xg00_rows_52 (q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m0 (q0 + 2) :: S) = some (C, a', G', j) → okS (.m0 (q0 + 2) :: S) = true → nmis (flat (.m0 (q0 + 2) :: S)) ≤ 1 → zs (.m0 (q0 + 2) :: S) = none → mc (mres (flat (.m0 (q0 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m0 (q0 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 (q0 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m0 (q0 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.m0 (q0 + 2) :: S)))) := by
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

theorem xg00_rows_53 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 0 :: []) = some (C, a', G', j) → okS (.m1 0 :: []) = true → nmis (flat (.m1 0 :: [])) ≤ 1 → zs (.m1 0 :: []) = none → mc (mres (flat (.m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.m1 0 :: [])))) := by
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

theorem xg00_rows_54 (m3 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 0 :: .two (m3 + 1) :: []) = some (C, a', G', j) → okS (.m1 0 :: .two (m3 + 1) :: []) = true → nmis (flat (.m1 0 :: .two (m3 + 1) :: [])) ≤ 1 → zs (.m1 0 :: .two (m3 + 1) :: []) = none → mc (mres (flat (.m1 0 :: .two (m3 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 0 :: .two (m3 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .two (m3 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 0 :: .two (m3 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.m1 0 :: .two (m3 + 1) :: [])))) := by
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

theorem xg00_rows_55 (m3 k4 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S) = some (C, a', G', j) → okS (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S) = true → nmis (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)) ≤ 1 → zs (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S) = none → mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)))) := by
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

theorem xg00_rows_56 (m3 q4 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 0 :: .two (m3 + 1) :: .big q4 :: S) = some (C, a', G', j) → okS (.m1 0 :: .two (m3 + 1) :: .big q4 :: S) = true → nmis (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)) ≤ 1 → zs (.m1 0 :: .two (m3 + 1) :: .big q4 :: S) = none → mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)))) := by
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

theorem xg00_rows_57 (k3 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 0 :: .five (k3 + 1) :: S) = some (C, a', G', j) → okS (.m1 0 :: .five (k3 + 1) :: S) = true → nmis (flat (.m1 0 :: .five (k3 + 1) :: S)) ≤ 1 → zs (.m1 0 :: .five (k3 + 1) :: S) = none → mc (mres (flat (.m1 0 :: .five (k3 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 0 :: .five (k3 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .five (k3 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 0 :: .five (k3 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .five (k3 + 1) :: S)))) := by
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

theorem xg00_rows_58 (q3 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 0 :: .big q3 :: S) = some (C, a', G', j) → okS (.m1 0 :: .big q3 :: S) = true → nmis (flat (.m1 0 :: .big q3 :: S)) ≤ 1 → zs (.m1 0 :: .big q3 :: S) = none → mc (mres (flat (.m1 0 :: .big q3 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 0 :: .big q3 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .big q3 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 0 :: .big q3 :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .big q3 :: S)))) := by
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

theorem xg00_rows_59 {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 1 :: []) = some (C, a', G', j) → okS (.m1 1 :: []) = true → nmis (flat (.m1 1 :: [])) ≤ 1 → zs (.m1 1 :: []) = none → mc (mres (flat (.m1 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 1 :: [])) ∧ 2 ≤ kn0 (flat (.m1 1 :: [])))) := by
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

theorem xg00_rows_60 (m5 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 1 :: .two (m5 + 1) :: []) = some (C, a', G', j) → okS (.m1 1 :: .two (m5 + 1) :: []) = true → nmis (flat (.m1 1 :: .two (m5 + 1) :: [])) ≤ 1 → zs (.m1 1 :: .two (m5 + 1) :: []) = none → mc (mres (flat (.m1 1 :: .two (m5 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 1 :: .two (m5 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .two (m5 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 1 :: .two (m5 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.m1 1 :: .two (m5 + 1) :: [])))) := by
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

theorem xg00_rows_61 (m5 k6 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S) = some (C, a', G', j) → okS (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S) = true → nmis (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)) ≤ 1 → zs (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S) = none → mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)))) := by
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

theorem xg00_rows_62 (m5 q6 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 1 :: .two (m5 + 1) :: .big q6 :: S) = some (C, a', G', j) → okS (.m1 1 :: .two (m5 + 1) :: .big q6 :: S) = true → nmis (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)) ≤ 1 → zs (.m1 1 :: .two (m5 + 1) :: .big q6 :: S) = none → mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)))) := by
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

theorem xg00_rows_63 (k5 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 1 :: .five (k5 + 1) :: S) = some (C, a', G', j) → okS (.m1 1 :: .five (k5 + 1) :: S) = true → nmis (flat (.m1 1 :: .five (k5 + 1) :: S)) ≤ 1 → zs (.m1 1 :: .five (k5 + 1) :: S) = none → mc (mres (flat (.m1 1 :: .five (k5 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 1 :: .five (k5 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .five (k5 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 1 :: .five (k5 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .five (k5 + 1) :: S)))) := by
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

theorem xg00_rows_64 (q5 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 1 :: .big q5 :: S) = some (C, a', G', j) → okS (.m1 1 :: .big q5 :: S) = true → nmis (flat (.m1 1 :: .big q5 :: S)) ≤ 1 → zs (.m1 1 :: .big q5 :: S) = none → mc (mres (flat (.m1 1 :: .big q5 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 1 :: .big q5 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .big q5 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 1 :: .big q5 :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .big q5 :: S)))) := by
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

theorem xg00_rows_65 (q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 (0) (.m1 (q0 + 2) :: S) = some (C, a', G', j) → okS (.m1 (q0 + 2) :: S) = true → nmis (flat (.m1 (q0 + 2) :: S)) ≤ 1 → zs (.m1 (q0 + 2) :: S) = none → mc (mres (flat (.m1 (q0 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * (0) + psum (flat (.m1 (q0 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 (q0 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * (0) + 1 + kn0 (flat (.m1 (q0 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.m1 (q0 + 2) :: S)))) := by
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

theorem xg00_rows_66 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) ([]) = some (C, a', G', j) → okS ([]) = true → nmis (flat ([])) ≤ 1 → zs ([]) = none → mc (mres (flat ([]))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat ([])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat ([]))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat ([])) ∧ 2 ≤ kn0 (flat ([])))) := by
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

theorem xg00_rows_67 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: []) = some (C, a', G', j) → okS (.two 1 :: []) = true → nmis (flat (.two 1 :: [])) ≤ 1 → zs (.two 1 :: []) = none → mc (mres (flat (.two 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: [])))) := by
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

theorem xg00_rows_68 (s k7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .five (k7 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .five (k7 + 1) :: S) = true → nmis (flat (.two 1 :: .five (k7 + 1) :: S)) ≤ 1 → zs (.two 1 :: .five (k7 + 1) :: S) = none → mc (mres (flat (.two 1 :: .five (k7 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .five (k7 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .five (k7 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .five (k7 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .five (k7 + 1) :: S)))) := by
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

theorem xg00_rows_69 (s q7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .big q7 :: S) = some (C, a', G', j) → okS (.two 1 :: .big q7 :: S) = true → nmis (flat (.two 1 :: .big q7 :: S)) ≤ 1 → zs (.two 1 :: .big q7 :: S) = none → mc (mres (flat (.two 1 :: .big q7 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .big q7 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .big q7 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .big q7 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .big q7 :: S)))) := by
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

theorem xg00_rows_70 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 1 :: []) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: []) = true → nmis (flat (.two 1 :: .m0 1 :: [])) ≤ 1 → zs (.two 1 :: .m0 1 :: []) = none → mc (mres (flat (.two 1 :: .m0 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 1 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: [])))) := by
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

theorem xg00_rows_71 (s m8 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 1 :: .two (m8 + 1) :: []) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .two (m8 + 1) :: []) = true → nmis (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])) ≤ 1 → zs (.two 1 :: .m0 1 :: .two (m8 + 1) :: []) = none → mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: [])))) := by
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

theorem xg00_rows_72 (s m8 k9 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S)))) := by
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

theorem xg00_rows_73 (s m8 q9 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S)))) := by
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

theorem xg00_rows_74 (s k8 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 1 :: .five (k8 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .five (k8 + 1) :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .five (k8 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .five (k8 + 1) :: S)))) := by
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

theorem xg00_rows_75 (s q8 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 1 :: .big q8 :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 1 :: .big q8 :: S) = true → nmis (flat (.two 1 :: .m0 1 :: .big q8 :: S)) ≤ 1 → zs (.two 1 :: .m0 1 :: .big q8 :: S) = none → mc (mres (flat (.two 1 :: .m0 1 :: .big q8 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 1 :: .big q8 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 1 :: .big q8 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 1 :: .big q8 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 1 :: .big q8 :: S)))) := by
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

theorem xg00_rows_76 (s q7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m0 (q7 + 2) :: S) = some (C, a', G', j) → okS (.two 1 :: .m0 (q7 + 2) :: S) = true → nmis (flat (.two 1 :: .m0 (q7 + 2) :: S)) ≤ 1 → zs (.two 1 :: .m0 (q7 + 2) :: S) = none → mc (mres (flat (.two 1 :: .m0 (q7 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m0 (q7 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m0 (q7 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m0 (q7 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m0 (q7 + 2) :: S)))) := by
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

theorem xg00_rows_77 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: []) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: []) = true → nmis (flat (.two 1 :: .m1 0 :: [])) ≤ 1 → zs (.two 1 :: .m1 0 :: []) = none → mc (mres (flat (.two 1 :: .m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: [])))) := by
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

theorem xg00_rows_78 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .two 1 :: []) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two 1 :: []) = true → nmis (flat (.two 1 :: .m1 0 :: .two 1 :: [])) ≤ 1 → zs (.two 1 :: .m1 0 :: .two 1 :: []) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .two 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: [])))) := by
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

theorem xg00_rows_79 (s k11 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S)))) := by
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

theorem xg00_rows_80 (s q11 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two 1 :: .big q11 :: S)))) := by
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

theorem xg00_rows_81 (s m10 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .two (m10 + 2) :: []) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two (m10 + 2) :: []) = true → nmis (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])) ≤ 1 → zs (.two 1 :: .m1 0 :: .two (m10 + 2) :: []) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: [])))) := by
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

theorem xg00_rows_82 (s m10 k12 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S)))) := by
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

theorem xg00_rows_83 (s m10 q12 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S)))) := by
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

theorem xg00_rows_84 (s k10 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .five (k10 + 1) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .five (k10 + 1) :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .five (k10 + 1) :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .five (k10 + 1) :: S)))) := by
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

theorem xg00_rows_85 (s q10 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 0 :: .big q10 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 0 :: .big q10 :: S) = true → nmis (flat (.two 1 :: .m1 0 :: .big q10 :: S)) ≤ 1 → zs (.two 1 :: .m1 0 :: .big q10 :: S) = none → mc (mres (flat (.two 1 :: .m1 0 :: .big q10 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 0 :: .big q10 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 0 :: .big q10 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 0 :: .big q10 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 0 :: .big q10 :: S)))) := by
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

theorem xg00_rows_86 (s : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 1 :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 1 :: S) = true → nmis (flat (.two 1 :: .m1 1 :: S)) ≤ 1 → zs (.two 1 :: .m1 1 :: S) = none → mc (mres (flat (.two 1 :: .m1 1 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 1 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 1 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 1 :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 1 :: S)))) := by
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

theorem xg00_rows_87 (s q7 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 1 :: .m1 (q7 + 2) :: S) = some (C, a', G', j) → okS (.two 1 :: .m1 (q7 + 2) :: S) = true → nmis (flat (.two 1 :: .m1 (q7 + 2) :: S)) ≤ 1 → zs (.two 1 :: .m1 (q7 + 2) :: S) = none → mc (mres (flat (.two 1 :: .m1 (q7 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 1 :: .m1 (q7 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 1 :: .m1 (q7 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 1 :: .m1 (q7 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.two 1 :: .m1 (q7 + 2) :: S)))) := by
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

theorem xg00_rows_88 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: []) = some (C, a', G', j) → okS (.two 2 :: []) = true → nmis (flat (.two 2 :: [])) ≤ 1 → zs (.two 2 :: []) = none → mc (mres (flat (.two 2 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: [])) ∧ 2 ≤ kn0 (flat (.two 2 :: [])))) := by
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

theorem xg00_rows_89 (s k13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .five (k13 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .five (k13 + 1) :: S) = true → nmis (flat (.two 2 :: .five (k13 + 1) :: S)) ≤ 1 → zs (.two 2 :: .five (k13 + 1) :: S) = none → mc (mres (flat (.two 2 :: .five (k13 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .five (k13 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .five (k13 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .five (k13 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .five (k13 + 1) :: S)))) := by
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

theorem xg00_rows_90 (s q13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .big q13 :: S) = some (C, a', G', j) → okS (.two 2 :: .big q13 :: S) = true → nmis (flat (.two 2 :: .big q13 :: S)) ≤ 1 → zs (.two 2 :: .big q13 :: S) = none → mc (mres (flat (.two 2 :: .big q13 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .big q13 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .big q13 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .big q13 :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .big q13 :: S)))) := by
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

theorem xg00_rows_91 (s q13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m0 (q13 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m0 (q13 + 1) :: S) = true → nmis (flat (.two 2 :: .m0 (q13 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m0 (q13 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m0 (q13 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m0 (q13 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m0 (q13 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m0 (q13 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m0 (q13 + 1) :: S)))) := by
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

theorem xg00_rows_92 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 0 :: []) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: []) = true → nmis (flat (.two 2 :: .m1 0 :: [])) ≤ 1 → zs (.two 2 :: .m1 0 :: []) = none → mc (mres (flat (.two 2 :: .m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: [])))) := by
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

theorem xg00_rows_93 (s m14 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 0 :: .two (m14 + 1) :: []) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .two (m14 + 1) :: []) = true → nmis (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])) ≤ 1 → zs (.two 2 :: .m1 0 :: .two (m14 + 1) :: []) = none → mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: [])))) := by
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

theorem xg00_rows_94 (s m14 k15 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S)))) := by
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

theorem xg00_rows_95 (s m14 q15 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S)))) := by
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

theorem xg00_rows_96 (s k14 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 0 :: .five (k14 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .five (k14 + 1) :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .five (k14 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .five (k14 + 1) :: S)))) := by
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

theorem xg00_rows_97 (s q14 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 0 :: .big q14 :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 0 :: .big q14 :: S) = true → nmis (flat (.two 2 :: .m1 0 :: .big q14 :: S)) ≤ 1 → zs (.two 2 :: .m1 0 :: .big q14 :: S) = none → mc (mres (flat (.two 2 :: .m1 0 :: .big q14 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 0 :: .big q14 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 0 :: .big q14 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 0 :: .big q14 :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 0 :: .big q14 :: S)))) := by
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

theorem xg00_rows_98 (s q13 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two 2 :: .m1 (q13 + 1) :: S) = some (C, a', G', j) → okS (.two 2 :: .m1 (q13 + 1) :: S) = true → nmis (flat (.two 2 :: .m1 (q13 + 1) :: S)) ≤ 1 → zs (.two 2 :: .m1 (q13 + 1) :: S) = none → mc (mres (flat (.two 2 :: .m1 (q13 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two 2 :: .m1 (q13 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two 2 :: .m1 (q13 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two 2 :: .m1 (q13 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two 2 :: .m1 (q13 + 1) :: S)))) := by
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

theorem xg00_rows_99 (s u : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: []) = some (C, a', G', j) → okS (.two (u + 3) :: []) = true → nmis (flat (.two (u + 3) :: [])) ≤ 1 → zs (.two (u + 3) :: []) = none → mc (mres (flat (.two (u + 3) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: [])) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: [])))) := by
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

theorem xg00_rows_100 (s u k16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .five (k16 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .five (k16 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .five (k16 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .five (k16 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .five (k16 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .five (k16 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .five (k16 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .five (k16 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .five (k16 + 1) :: S)))) := by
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

theorem xg00_rows_101 (s u q16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .big q16 :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .big q16 :: S) = true → nmis (flat (.two (u + 3) :: .big q16 :: S)) ≤ 1 → zs (.two (u + 3) :: .big q16 :: S) = none → mc (mres (flat (.two (u + 3) :: .big q16 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .big q16 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .big q16 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .big q16 :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .big q16 :: S)))) := by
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

theorem xg00_rows_102 (s u q16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m0 (q16 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m0 (q16 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m0 (q16 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m0 (q16 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m0 (q16 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m0 (q16 + 1) :: S)))) := by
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

theorem xg00_rows_103 (s u : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 0 :: []) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: []) = true → nmis (flat (.two (u + 3) :: .m1 0 :: [])) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: []) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: [])))) := by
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

theorem xg00_rows_104 (s u m17 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [])))) := by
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

theorem xg00_rows_105 (s u m17 k18 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S)))) := by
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

theorem xg00_rows_106 (s u m17 q18 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S)))) := by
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

theorem xg00_rows_107 (s u k17 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S)))) := by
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

theorem xg00_rows_108 (s u q17 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 0 :: .big q17 :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 0 :: .big q17 :: S) = true → nmis (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 0 :: .big q17 :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 0 :: .big q17 :: S)))) := by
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

theorem xg00_rows_109 (s u q16 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.two (u + 3) :: .m1 (q16 + 1) :: S) = some (C, a', G', j) → okS (.two (u + 3) :: .m1 (q16 + 1) :: S) = true → nmis (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)) ≤ 1 → zs (.two (u + 3) :: .m1 (q16 + 1) :: S) = none → mc (mres (flat (.two (u + 3) :: .m1 (q16 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.two (u + 3) :: .m1 (q16 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.two (u + 3) :: .m1 (q16 + 1) :: S)))) := by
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

theorem xg00_rows_110 (s k0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.five (k0 + 1) :: S) = some (C, a', G', j) → okS (.five (k0 + 1) :: S) = true → nmis (flat (.five (k0 + 1) :: S)) ≤ 1 → zs (.five (k0 + 1) :: S) = none → mc (mres (flat (.five (k0 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.five (k0 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.five (k0 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.five (k0 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.five (k0 + 1) :: S)))) := by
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

theorem xg00_rows_111 (s q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.big q0 :: S) = some (C, a', G', j) → okS (.big q0 :: S) = true → nmis (flat (.big q0 :: S)) ≤ 1 → zs (.big q0 :: S) = none → mc (mres (flat (.big q0 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.big q0 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.big q0 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.big q0 :: S)) ∧ 2 ≤ kn0 (flat (.big q0 :: S)))) := by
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

theorem xg00_rows_112 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 1 :: []) = some (C, a', G', j) → okS (.m0 1 :: []) = true → nmis (flat (.m0 1 :: [])) ≤ 1 → zs (.m0 1 :: []) = none → mc (mres (flat (.m0 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 1 :: [])) ∧ 2 ≤ kn0 (flat (.m0 1 :: [])))) := by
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

theorem xg00_rows_113 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 1 :: .two (m1 + 1) :: []) = some (C, a', G', j) → okS (.m0 1 :: .two (m1 + 1) :: []) = true → nmis (flat (.m0 1 :: .two (m1 + 1) :: [])) ≤ 1 → zs (.m0 1 :: .two (m1 + 1) :: []) = none → mc (mres (flat (.m0 1 :: .two (m1 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 1 :: .two (m1 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .two (m1 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 1 :: .two (m1 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.m0 1 :: .two (m1 + 1) :: [])))) := by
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

theorem xg00_rows_114 (s k2 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S) = some (C, a', G', j) → okS (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S) = true → nmis (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)) ≤ 1 → zs (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S) = none → mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S)))) := by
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

theorem xg00_rows_115 (s q2 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 1 :: .two (m1 + 1) :: .big q2 :: S) = some (C, a', G', j) → okS (.m0 1 :: .two (m1 + 1) :: .big q2 :: S) = true → nmis (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)) ≤ 1 → zs (.m0 1 :: .two (m1 + 1) :: .big q2 :: S) = none → mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .two (m1 + 1) :: .big q2 :: S)))) := by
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

theorem xg00_rows_116 (s k1 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 1 :: .five (k1 + 1) :: S) = some (C, a', G', j) → okS (.m0 1 :: .five (k1 + 1) :: S) = true → nmis (flat (.m0 1 :: .five (k1 + 1) :: S)) ≤ 1 → zs (.m0 1 :: .five (k1 + 1) :: S) = none → mc (mres (flat (.m0 1 :: .five (k1 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 1 :: .five (k1 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .five (k1 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 1 :: .five (k1 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .five (k1 + 1) :: S)))) := by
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

theorem xg00_rows_117 (s q1 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 1 :: .big q1 :: S) = some (C, a', G', j) → okS (.m0 1 :: .big q1 :: S) = true → nmis (flat (.m0 1 :: .big q1 :: S)) ≤ 1 → zs (.m0 1 :: .big q1 :: S) = none → mc (mres (flat (.m0 1 :: .big q1 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 1 :: .big q1 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 1 :: .big q1 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 1 :: .big q1 :: S)) ∧ 2 ≤ kn0 (flat (.m0 1 :: .big q1 :: S)))) := by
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

theorem xg00_rows_118 (s q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m0 (q0 + 2) :: S) = some (C, a', G', j) → okS (.m0 (q0 + 2) :: S) = true → nmis (flat (.m0 (q0 + 2) :: S)) ≤ 1 → zs (.m0 (q0 + 2) :: S) = none → mc (mres (flat (.m0 (q0 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m0 (q0 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m0 (q0 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m0 (q0 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.m0 (q0 + 2) :: S)))) := by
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

theorem xg00_rows_119 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 0 :: []) = some (C, a', G', j) → okS (.m1 0 :: []) = true → nmis (flat (.m1 0 :: [])) ≤ 1 → zs (.m1 0 :: []) = none → mc (mres (flat (.m1 0 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 0 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 0 :: [])) ∧ 2 ≤ kn0 (flat (.m1 0 :: [])))) := by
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

theorem xg00_rows_120 (s m3 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 0 :: .two (m3 + 1) :: []) = some (C, a', G', j) → okS (.m1 0 :: .two (m3 + 1) :: []) = true → nmis (flat (.m1 0 :: .two (m3 + 1) :: [])) ≤ 1 → zs (.m1 0 :: .two (m3 + 1) :: []) = none → mc (mres (flat (.m1 0 :: .two (m3 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 0 :: .two (m3 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .two (m3 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 0 :: .two (m3 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.m1 0 :: .two (m3 + 1) :: [])))) := by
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

theorem xg00_rows_121 (s m3 k4 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S) = some (C, a', G', j) → okS (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S) = true → nmis (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)) ≤ 1 → zs (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S) = none → mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S)))) := by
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

theorem xg00_rows_122 (s m3 q4 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 0 :: .two (m3 + 1) :: .big q4 :: S) = some (C, a', G', j) → okS (.m1 0 :: .two (m3 + 1) :: .big q4 :: S) = true → nmis (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)) ≤ 1 → zs (.m1 0 :: .two (m3 + 1) :: .big q4 :: S) = none → mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .two (m3 + 1) :: .big q4 :: S)))) := by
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

theorem xg00_rows_123 (s k3 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 0 :: .five (k3 + 1) :: S) = some (C, a', G', j) → okS (.m1 0 :: .five (k3 + 1) :: S) = true → nmis (flat (.m1 0 :: .five (k3 + 1) :: S)) ≤ 1 → zs (.m1 0 :: .five (k3 + 1) :: S) = none → mc (mres (flat (.m1 0 :: .five (k3 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 0 :: .five (k3 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .five (k3 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 0 :: .five (k3 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .five (k3 + 1) :: S)))) := by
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

theorem xg00_rows_124 (s q3 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 0 :: .big q3 :: S) = some (C, a', G', j) → okS (.m1 0 :: .big q3 :: S) = true → nmis (flat (.m1 0 :: .big q3 :: S)) ≤ 1 → zs (.m1 0 :: .big q3 :: S) = none → mc (mres (flat (.m1 0 :: .big q3 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 0 :: .big q3 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 0 :: .big q3 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 0 :: .big q3 :: S)) ∧ 2 ≤ kn0 (flat (.m1 0 :: .big q3 :: S)))) := by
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

theorem xg00_rows_125 (s : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 1 :: []) = some (C, a', G', j) → okS (.m1 1 :: []) = true → nmis (flat (.m1 1 :: [])) ≤ 1 → zs (.m1 1 :: []) = none → mc (mres (flat (.m1 1 :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 1 :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 1 :: [])) ∧ 2 ≤ kn0 (flat (.m1 1 :: [])))) := by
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

theorem xg00_rows_126 (s m5 : Nat) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 1 :: .two (m5 + 1) :: []) = some (C, a', G', j) → okS (.m1 1 :: .two (m5 + 1) :: []) = true → nmis (flat (.m1 1 :: .two (m5 + 1) :: [])) ≤ 1 → zs (.m1 1 :: .two (m5 + 1) :: []) = none → mc (mres (flat (.m1 1 :: .two (m5 + 1) :: []))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 1 :: .two (m5 + 1) :: [])) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .two (m5 + 1) :: []))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 1 :: .two (m5 + 1) :: [])) ∧ 2 ≤ kn0 (flat (.m1 1 :: .two (m5 + 1) :: [])))) := by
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

theorem xg00_rows_127 (s m5 k6 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S) = some (C, a', G', j) → okS (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S) = true → nmis (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)) ≤ 1 → zs (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S) = none → mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S)))) := by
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

theorem xg00_rows_128 (s m5 q6 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 1 :: .two (m5 + 1) :: .big q6 :: S) = some (C, a', G', j) → okS (.m1 1 :: .two (m5 + 1) :: .big q6 :: S) = true → nmis (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)) ≤ 1 → zs (.m1 1 :: .two (m5 + 1) :: .big q6 :: S) = none → mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .two (m5 + 1) :: .big q6 :: S)))) := by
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

theorem xg00_rows_129 (s k5 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 1 :: .five (k5 + 1) :: S) = some (C, a', G', j) → okS (.m1 1 :: .five (k5 + 1) :: S) = true → nmis (flat (.m1 1 :: .five (k5 + 1) :: S)) ≤ 1 → zs (.m1 1 :: .five (k5 + 1) :: S) = none → mc (mres (flat (.m1 1 :: .five (k5 + 1) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 1 :: .five (k5 + 1) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .five (k5 + 1) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 1 :: .five (k5 + 1) :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .five (k5 + 1) :: S)))) := by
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

theorem xg00_rows_130 (s q5 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 1 :: .big q5 :: S) = some (C, a', G', j) → okS (.m1 1 :: .big q5 :: S) = true → nmis (flat (.m1 1 :: .big q5 :: S)) ≤ 1 → zs (.m1 1 :: .big q5 :: S) = none → mc (mres (flat (.m1 1 :: .big q5 :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 1 :: .big q5 :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 1 :: .big q5 :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 1 :: .big q5 :: S)) ∧ 2 ≤ kn0 (flat (.m1 1 :: .big q5 :: S)))) := by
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

theorem xg00_rows_131 (s q0 : Nat) (S : List Sg) {C : List Nat} {a' j : Nat} {G' : List Nat} :
    xg00 ((s + 1)) (.m1 (q0 + 2) :: S) = some (C, a', G', j) → okS (.m1 (q0 + 2) :: S) = true → nmis (flat (.m1 (q0 + 2) :: S)) ≤ 1 → zs (.m1 (q0 + 2) :: S) = none → mc (mres (flat (.m1 (q0 + 2) :: S))) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * ((s + 1)) + psum (flat (.m1 (q0 + 2) :: S)) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat (.m1 (q0 + 2) :: S))) = 1 ∧
      a' + kn20 G' ≤ 2 * ((s + 1)) + 1 + kn0 (flat (.m1 (q0 + 2) :: S)) ∧ 2 ≤ kn0 (flat (.m1 (q0 + 2) :: S)))) := by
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

theorem xg00_rows : ∀ {s : Nat} {S : List Sg} {C : List Nat} {a' j : Nat} {G' : List Nat},
    xg00 s S = some (C, a', G', j) → okS S = true → nmis (flat S) ≤ 1 → zs S = none → mc (mres (flat S)) ≠ 0 →
    j % 2 = 0 ∧ C.headD 1 % 2 = 1 ∧ 3 ≤ Eb C + j / 2 ∧ 1 ≤ a' ∧ a' + psum G' ≤ 1 + 2 * s + psum (flat S) ∧ nmis G' ≤ 2 ∧
    (mc (mres2 G') = 2 ∨ (mc (mres2 G') = 1 ∧ mc (mres (flat S)) = 1 ∧
      a' + kn20 G' ≤ 2 * s + 1 + kn0 (flat S) ∧ 2 ≤ kn0 (flat S)))
  | 0, [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_0  h h1 h2 h3 hx0
  | 0, .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_1  h h1 h2 h3 hx0
  | 0, .two 1 :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .five (k7 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_2 k7 S h h1 h2 h3 hx0
  | 0, .two 1 :: .big q7 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_3 q7 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | 0, .two 1 :: .m0 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_4  h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 1 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_5 m8 h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_6 m8 k9 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_7 m8 q9 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m0 1 :: .two (m8 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m0 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m0 1 :: .five (k8 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_8 k8 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 1 :: .big q8 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_9 q8 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m0 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m0 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m0 (q7 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_10 q7 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_11  h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m1 0 :: .two 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_12  h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two 1 :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m1 0 :: .two 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_13 k11 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two 1 :: .big q11 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_14 q11 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m1 0 :: .two 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_15 m10 h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_16 m10 k12 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_17 m10 q12 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m1 0 :: .two (m10 + 2) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 1 :: .m1 0 :: .five (k10 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_18 k10 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .big q10 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_19 q10 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 1 :: .m1 1 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_20 S h h1 h2 h3 hx0
  | 0, .two 1 :: .m1 (q7 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_21 q7 S h h1 h2 h3 hx0
  | 0, .two 2 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_22  h h1 h2 h3 hx0
  | 0, .two 2 :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 2 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 2 :: .five (k13 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_23 k13 S h h1 h2 h3 hx0
  | 0, .two 2 :: .big q13 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_24 q13 S h h1 h2 h3 hx0
  | 0, .two 2 :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | 0, .two 2 :: .m0 (q13 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_25 q13 S h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_26  h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_27 m14 h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_28 m14 k15 S h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_29 m14 q15 S h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 2 :: .m1 0 :: .two (m14 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 2 :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two 2 :: .m1 0 :: .five (k14 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_30 k14 S h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: .big q14 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_31 q14 S h h1 h2 h3 hx0
  | 0, .two 2 :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 2 :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two 2 :: .m1 (q13 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_32 q13 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_33 u h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (u + 3) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (u + 3) :: .five (k16 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_34 u k16 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .big q16 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_35 u q16 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | 0, .two (u + 3) :: .m0 (q16 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_36 u q16 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_37 u h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_38 u m17 h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_39 u m17 k18 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_40 u m17 q18 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (u + 3) :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_41 u k17 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: .big q17 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_42 u q17 S h h1 h2 h3 hx0
  | 0, .two (u + 3) :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (u + 3) :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .two (u + 3) :: .m1 (q16 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_43 u q16 S h h1 h2 h3 hx0
  | 0, .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .five (k0 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_44 k0 S h h1 h2 h3 hx0
  | 0, .big q0 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_45 q0 S h h1 h2 h3 hx0
  | 0, .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | 0, .m0 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_46  h h1 h2 h3 hx0
  | 0, .m0 1 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m0 1 :: .two (m1 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_47  h h1 h2 h3 hx0
  | 0, .m0 1 :: .two (m1 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m0 1 :: .two (m1 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_48 k2 S h h1 h2 h3 hx0
  | 0, .m0 1 :: .two (m1 + 1) :: .big q2 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_49 q2 S h h1 h2 h3 hx0
  | 0, .m0 1 :: .two (m1 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m0 1 :: .two (m1 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m0 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m0 1 :: .five (k1 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_50 k1 S h h1 h2 h3 hx0
  | 0, .m0 1 :: .big q1 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_51 q1 S h h1 h2 h3 hx0
  | 0, .m0 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m0 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m0 (q0 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_52 q0 S h h1 h2 h3 hx0
  | 0, .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_53  h h1 h2 h3 hx0
  | 0, .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .two (m3 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_54 m3 h h1 h2 h3 hx0
  | 0, .m1 0 :: .two (m3 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .two (m3 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_55 m3 k4 S h h1 h2 h3 hx0
  | 0, .m1 0 :: .two (m3 + 1) :: .big q4 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_56 m3 q4 S h h1 h2 h3 hx0
  | 0, .m1 0 :: .two (m3 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: .two (m3 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 0 :: .five (k3 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_57 k3 S h h1 h2 h3 hx0
  | 0, .m1 0 :: .big q3 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_58 q3 S h h1 h2 h3 hx0
  | 0, .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_59  h h1 h2 h3 hx0
  | 0, .m1 1 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 1 :: .two (m5 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_60 m5 h h1 h2 h3 hx0
  | 0, .m1 1 :: .two (m5 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 1 :: .two (m5 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_61 m5 k6 S h h1 h2 h3 hx0
  | 0, .m1 1 :: .two (m5 + 1) :: .big q6 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_62 m5 q6 S h h1 h2 h3 hx0
  | 0, .m1 1 :: .two (m5 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 1 :: .two (m5 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | 0, .m1 1 :: .five (k5 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_63 k5 S h h1 h2 h3 hx0
  | 0, .m1 1 :: .big q5 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_64 q5 S h h1 h2 h3 hx0
  | 0, .m1 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | 0, .m1 (q0 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_65 q0 S h h1 h2 h3 hx0
  | (s + 1), [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_66 s h h1 h2 h3 hx0
  | (s + 1), .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_67 s h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .five (k7 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_68 s k7 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .big q7 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_69 s q7 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | (s + 1), .two 1 :: .m0 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_70 s h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 1 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_71 s m8 h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: .five (k9 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_72 s m8 k9 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: .big q9 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_73 s m8 q9 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m0 1 :: .two (m8 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m0 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m0 1 :: .five (k8 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_74 s k8 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 1 :: .big q8 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_75 s q8 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m0 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m0 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m0 (q7 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_76 s q7 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_77 s h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_78 s h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: .five (k11 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_79 s k11 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: .big q11 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_80 s q11 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m1 0 :: .two 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_81 s m10 h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: .five (k12 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_82 s m10 k12 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: .big q12 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_83 s m10 q12 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m1 0 :: .two (m10 + 2) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 1 :: .m1 0 :: .five (k10 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_84 s k10 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .big q10 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_85 s q10 S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 1 :: .m1 1 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_86 s S h h1 h2 h3 hx0
  | (s + 1), .two 1 :: .m1 (q7 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_87 s q7 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_88 s h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 2 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 2 :: .five (k13 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_89 s k13 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .big q13 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_90 s q13 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | (s + 1), .two 2 :: .m0 (q13 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_91 s q13 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_92 s h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_93 s m14 h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: .five (k15 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_94 s m14 k15 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: .big q15 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_95 s m14 q15 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 2 :: .m1 0 :: .two (m14 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 2 :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two 2 :: .m1 0 :: .five (k14 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_96 s k14 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: .big q14 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_97 s q14 S h h1 h2 h3 hx0
  | (s + 1), .two 2 :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 2 :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two 2 :: .m1 (q13 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_98 s q13 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_99 s u h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two (u + 3) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two (u + 3) :: .five (k16 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_100 s u k16 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .big q16 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_101 s u q16 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | (s + 1), .two (u + 3) :: .m0 (q16 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_102 s u q16 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_103 s u h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_104 s u m17 h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .five (k18 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_105 s u m17 k18 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .big q18 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_106 s u m17 q18 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two (u + 3) :: .m1 0 :: .two (m17 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two (u + 3) :: .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .two (u + 3) :: .m1 0 :: .five (k17 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_107 s u k17 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: .big q17 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_108 s u q17 S h h1 h2 h3 hx0
  | (s + 1), .two (u + 3) :: .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two (u + 3) :: .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .two (u + 3) :: .m1 (q16 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_109 s u q16 S h h1 h2 h3 hx0
  | (s + 1), .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .five (k0 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_110 s k0 S h h1 h2 h3 hx0
  | (s + 1), .big q0 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_111 s q0 S h h1 h2 h3 hx0
  | (s + 1), .m0 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [zs] at h3
  | (s + 1), .m0 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_112 s h h1 h2 h3 hx0
  | (s + 1), .m0 1 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m0 1 :: .two (m1 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_113 s h h1 h2 h3 hx0
  | (s + 1), .m0 1 :: .two (m1 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m0 1 :: .two (m1 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m0 1 :: .two (m1 + 1) :: .five (k2 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_114 s k2 S h h1 h2 h3 hx0
  | (s + 1), .m0 1 :: .two (m1 + 1) :: .big q2 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_115 s q2 S h h1 h2 h3 hx0
  | (s + 1), .m0 1 :: .two (m1 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m0 1 :: .two (m1 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m0 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m0 1 :: .five (k1 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_116 s k1 S h h1 h2 h3 hx0
  | (s + 1), .m0 1 :: .big q1 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_117 s q1 S h h1 h2 h3 hx0
  | (s + 1), .m0 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m0 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m0 (q0 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_118 s q0 S h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_119 s h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 0 :: .two (m3 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_120 s m3 h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: .two (m3 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 0 :: .two (m3 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 0 :: .two (m3 + 1) :: .five (k4 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_121 s m3 k4 S h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: .two (m3 + 1) :: .big q4 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_122 s m3 q4 S h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: .two (m3 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 0 :: .two (m3 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 0 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 0 :: .five (k3 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_123 s k3 S h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: .big q3 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_124 s q3 S h h1 h2 h3 hx0
  | (s + 1), .m1 0 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 0 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 1 :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_125 s h h1 h2 h3 hx0
  | (s + 1), .m1 1 :: .two 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 1 :: .two (m5 + 1) :: [], _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_126 s m5 h h1 h2 h3 hx0
  | (s + 1), .m1 1 :: .two (m5 + 1) :: .two _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 1 :: .two (m5 + 1) :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 1 :: .two (m5 + 1) :: .five (k6 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_127 s m5 k6 S h h1 h2 h3 hx0
  | (s + 1), .m1 1 :: .two (m5 + 1) :: .big q6 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_128 s m5 q6 S h h1 h2 h3 hx0
  | (s + 1), .m1 1 :: .two (m5 + 1) :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 1 :: .two (m5 + 1) :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 1 :: .five 0 :: _, _, _, _, _, h, h1, h2, h3, hx0 => by simp [okS, notTwo, notFive] at h1
  | (s + 1), .m1 1 :: .five (k5 + 1) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_129 s k5 S h h1 h2 h3 hx0
  | (s + 1), .m1 1 :: .big q5 :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_130 s q5 S h h1 h2 h3 hx0
  | (s + 1), .m1 1 :: .m0 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 1 :: .m1 _ :: _, _, _, _, _, h, h1, h2, h3, hx0 => by
    simp only [flat, Sg.gs, nmis_append, nmis, nmis_rep, List.cons_append, List.nil_append,
      List.singleton_append, List.append_assoc] at h2
    repeat' split at h2
    all_goals omega
  | (s + 1), .m1 (q0 + 2) :: S, _, _, _, _, h, h1, h2, h3, hx0 => xg00_rows_131 s q0 S h h1 h2 h3 hx0

end H65140
