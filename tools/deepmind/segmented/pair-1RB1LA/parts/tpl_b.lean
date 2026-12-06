/-! ## Successor steps with explicit targets

DeepMind's lemmas below state `∃ c', c ⊢⁺ c' ∧ Inv c'`. Here each one names its target
`evalCfg (n… args)` with the shared successor functions, and `Inv` is replaced by `ValidSeg`
(the same three conditions). The proofs are DeepMind's, with the target equations added. -/

theorem step_default_to_mode0 (w_new : List Bool)
    (h_len2 : w_new.length ≥ 2) (h_rem3 : rem w_new ≥ 3) :
    ((Conf w_new default) [target_tm]⊢⁺ evalCfg (nToMode0 w_new)) ∧ ValidSeg (nToMode0 w_new) := by
  have h_in : (default : zB) = rdataOn [false] default := by
    simp [rdataOn, rblock, rd0_default]
  have h1 : (Conf w_new default) [target_tm]⊢⁺ (Conf (incB w_new) (rdata [true])) := by
    rw [h_in]
    exact step_inc_on w_new [false] default (by omega) (by decide)
  refine ⟨h1, vmk (by decide) ?_ ?_⟩
  · rw [length_incB w_new (by omega)]; simp; omega
  · rw [rem_incB w_new (by omega)]; simp; omega

theorem ones3_1100_step (K : Nat) (w_2 s : List Bool)
    (h_len : w_2.length ≥ s.length + 1)
    (h_rem : rem w_2 ≥ 2 ^ s.length - 1)
    (h_cap : K ≥ 1 ∨ (w_2.length ≥ 2 ∧ rem w_2 ≥ 1)) :
    (((ones3 ^ K +> ([0] +> data w_2)) {{|Q_B|}}> ([1, 1, 0, 0] +> rdata s)) [target_tm]⊢⁺
      evalCfg (nOnes K w_2 s)) ∧ ValidSeg (nOnes K w_2 s) := by
  have hs_pos := pow2_pos s.length
  have hK_par : (∃ q, K = q + q) ∨ (∃ p, K = 2 * p + 1) := by
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · exact Or.inl ⟨K / 2, by omega⟩
    · exact Or.inr ⟨K / 2, by omega⟩
  rcases hK_par with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · have hq2 : q + q = 2 * q := by omega
    rw [hq2] at h_cap ⊢
    have e1 : 2 * q % 2 = 0 := by omega
    have e2 : 2 * q / 2 = q := by omega
    have h1 := step_B_11 (ones3 ^ (2 * q) +> ([0] +> data w_2)) (rdata s)
    rw [ones3_even_data q w_2] at h1
    set w_new := List.replicate (3 * q) true ++ (false :: w_2)
    have hw_new_len : w_new.length = 3 * q + 1 + w_2.length := by
      simp only [w_new, List.length_append, List.length_replicate, List.length_cons]; omega
    have hw_new_len2 : w_new.length ≥ 2 := by
      rcases h_cap with hq | ⟨hw2, _⟩ <;> omega
    have hp_3q := pow2_pos (3 * q)
    have hw_new_rem : rem w_new = 2 ^ (3 * q) * (2 * rem w_2 + 1) := by
      simp only [w_new, rem_append, List.length_replicate, rem_replicate_true, rem]; omega
    have hw_new_ge_s : rem w_new ≥ 2 ^ s.length := by
      have : 1 * (2 * rem w_2 + 1) ≤ 2 ^ (3 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul_right _ hp_3q
      omega
    have hw_new_ge_3 : rem w_new ≥ 3 := by
      rcases h_cap with hq | ⟨_, hr2⟩
      · have hq1 : 1 ≤ q := by omega
        have h3q : 3 * q = 3 * (q - 1) + 3 := by omega
        have hp_sub := pow2_pos (3 * (q - 1))
        have h_pow8 : 8 ≤ 2 ^ (3 * q) := by
          rw [h3q, Nat.pow_add]
          change 8 ≤ 2 ^ (3 * (q - 1)) * 8
          omega
        have : 8 * 1 ≤ 2 ^ (3 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul h_pow8 (by omega)
        omega
      · have : 1 * (2 * rem w_2 + 1) ≤ 2 ^ (3 * q) * (2 * rem w_2 + 1) := Nat.mul_le_mul_right _ hp_3q
        omega
    by_cases hs : true ∈ s
    · have hN : nOnes (2 * q) w_2 s = (.mode2, w_new, s) := by
        unfold nOnes; rw [if_pos e1, if_pos hs, e2]
      rw [hN]
      exact ⟨h1, vmk hs (by omega) hw_new_ge_s⟩
    · have hN : nOnes (2 * q) w_2 s = nToMode0 w_new := by
        unfold nOnes; rw [if_pos e1, if_neg hs, e2]
      rw [hN]
      have hs_def : ([0, 0] +> rdata s) = default := by
        rw [eq_replicate_false_of_not_mem_true hs, rdata_replicate_false]
        simp [z00]
      rw [hs_def] at h1
      obtain ⟨h2, hv⟩ := step_default_to_mode0 w_new hw_new_len2 hw_new_ge_3
      exact ⟨zPt h1 h2, hv⟩
  · have e1 : ¬ ((2 * p + 1) % 2 = 0) := by omega
    have e2 : (2 * p + 1) / 2 = p := by omega
    have h1 := odd_ones3_QB_to_pad1 p w_2 (rdata s)
    set w_new := List.replicate (3 * p + 2) false ++ (true :: w_2)
    have hw_new_len : w_new.length = 3 * p + 3 + w_2.length := by
      simp only [w_new, List.length_append, List.length_replicate, List.length_cons]; omega
    have hp_3p2 : 4 ≤ 2 ^ (3 * p + 2) := by
      rw [Nat.pow_add]
      have := pow2_pos (3 * p)
      change 4 ≤ 2 ^ (3 * p) * 4
      omega
    have hw_new_rem : rem w_new = 2 ^ (3 * p + 2) * (2 * rem w_2) + (2 ^ (3 * p + 2) - 1) := by
      simp only [w_new, rem_append, List.length_replicate, rem_replicate_false, rem]
    have hw_new_ge_s : rem w_new ≥ 2 ^ s.length := by
      have : 4 * (2 * rem w_2) ≤ 2 ^ (3 * p + 2) * (2 * rem w_2) := Nat.mul_le_mul_right _ hp_3p2
      omega
    have hw_new_ge_3 : rem w_new ≥ 3 := by omega
    by_cases hs : true ∈ s
    · have hN : nOnes (2 * p + 1) w_2 s = (.mode1, w_new, s) := by
        unfold nOnes; rw [if_neg e1, if_pos hs, e2]
      rw [hN]
      exact ⟨h1, vmk hs (by omega) hw_new_ge_s⟩
    · have hN : nOnes (2 * p + 1) w_2 s = nToMode0 w_new := by
        unfold nOnes; rw [if_neg e1, if_neg hs, e2]
      rw [hN]
      have hs_def : ([0] +> rdata s) = default := by
        rw [eq_replicate_false_of_not_mem_true hs, rdata_replicate_false]
        simp [z00]
      rw [hs_def] at h1
      obtain ⟨h2, hv⟩ := step_default_to_mode0 w_new (by omega) hw_new_ge_3
      exact ⟨zPt h1 h2, hv⟩

theorem step_one_rdata_true (w0 s' : List Bool)
    (h_len : w0.length ≥ s'.length) (h_len1 : w0.length ≥ 1)
    (h_rem : 2 * rem w0 + 1 ≥ 2 ^ s'.length) (h_rem1 : rem w0 ≥ 1) :
    ((Conf w0 ([1] +> rdata (true :: s'))) [target_tm]⊢⁺ evalCfg (nOneT w0 s')) ∧
      ValidSeg (nOneT w0 s') := by
  have h1 : (Conf w0 ([1] +> rdata (true :: s'))) [target_tm]⊢⁺
      (Conf (false :: w0) ([0, 0] +> rdata s')) :=
    push_false_step w0 ([0, 0] +> rdata s')
  set w_new := false :: w0
  have hw_new_len : w_new.length = w0.length + 1 := rfl
  have hw_new_rem : rem w_new = 2 * rem w0 + 1 := rfl
  by_cases hs' : true ∈ s'
  · have hN : nOneT w0 s' = (.mode2, w_new, s') := by
      unfold nOneT; rw [if_pos hs']
    rw [hN]
    exact ⟨h1, vmk hs' (by omega) (by omega)⟩
  · have hN : nOneT w0 s' = nToMode0 w_new := by
      unfold nOneT; rw [if_neg hs']
    rw [hN]
    have hs'_def : ([0, 0] +> rdata s') = default := by
      rw [eq_replicate_false_of_not_mem_true hs', rdata_replicate_false]
      simp [z00]
    rw [hs'_def] at h1
    obtain ⟨h2, hv⟩ := step_default_to_mode0 w_new (by omega) (by omega)
    exact ⟨zPt h1 h2, hv⟩

theorem step_one_rdata_false (k0 : Nat) (w0 s' : List Bool)
    (h_len : w0.length ≥ s'.length + 1)
    (h_rem : rem w0 ≥ (2 ^ (k0 + 2) - 2) + (2 ^ s'.length - 1)) :
    ((Conf w0 ([1] +> rdata (false :: List.replicate k0 false ++ (true :: s')))) [target_tm]⊢⁺
      evalCfg (nOneF k0 w0 s')) ∧ ValidSeg (nOneF k0 w0 s') := by
  have h_eq : (false :: List.replicate k0 false ++ (true :: s')) =
      List.replicate (k0 + 1) false ++ (true :: s') := rfl
  rw [h_eq, rdata_one_replicate_false_succ k0 s']
  have h1 := default_count k0 w0 ([1] +> ([0, 0] +> rdata s')) (by omega)
  unfold nOneF
  set w_2 := iterInc (2 ^ (k0 + 2) - 2) w0
  have hw2_len : w_2.length = w0.length := length_iterInc _ _ (by omega)
  have hw2_rem : rem w_2 = rem w0 - (2 ^ (k0 + 2) - 2) := rem_iterInc _ _ (by omega)
  have h2 := d_scan_true (k0 + 1) ([0] +> data w_2) ([1, 1, 0, 0] +> rdata s')
  obtain ⟨h3, hv⟩ := ones3_1100_step (k0 + 1) w_2 s' (by omega) (by omega) (Or.inl (by omega))
  exact ⟨z03 (zSt h1 h2) h3, hv⟩

theorem mode1_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    ((Conf w ([0] +> rdata z)) [target_tm]⊢⁺ evalCfg (nMode1 w z)) ∧ ValidSeg (nMode1 w z) := by
  rcases exists_split_first_true hz with ⟨k, s, rfl⟩
  have hN : nMode1 w (List.replicate k false ++ (true :: s)) =
      nOnes k (iterInc (2 ^ (k + 1) - 1) w) s := by
    unfold nMode1; rw [splitT_eq]
  rw [hN]
  have hz_len : (List.replicate k false ++ (true :: s)).length = (k + 1) + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have hs_pos := pow2_pos s.length
  have hk_pos := pow2_pos k
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_2k1 : 2 ^ (k + 1) - 1 ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rdata : ([0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([1, 0, 0] +> rdata s)) := by
    rw [rdata, rdataOn_append, zero1_rdataOn_replicate_false]
    rfl
  rw [h_rdata]
  have h1 := mode2_count k w ([1, 0, 0] +> rdata s) h_rem_2k1
  set w_2 := iterInc (2 ^ (k + 1) - 1) w
  have hw2_len : w_2.length = w.length := length_iterInc _ _ h_rem_2k1
  have hw2_rem : rem w_2 = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_2k1
  have hw2_ge : rem w_2 ≥ 2 ^ (s.length + 1) - 1 := by
    have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (k + 1) * (2 ^ s.length - 1) := Nat.mul_le_mul_right _ h_2k1_ge
    have h_dist : 2 ^ (k + 1) * (2 ^ s.length - 1) = 2 ^ (k + 1) * 2 ^ s.length - 2 ^ (k + 1) * 1 :=
      Nat.mul_sub_left_distrib (2 ^ (k + 1)) (2 ^ s.length) 1
    have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    rw [Nat.pow_succ]
    omega
  have h2 := d_scan_true k ([0] +> data w_2) ([1, 1, 0, 0] +> rdata s)
  have h_s1 : 2 ^ s.length ≤ 2 ^ (s.length + 1) := by rw [Nat.pow_succ]; omega
  obtain ⟨h3, hv⟩ := ones3_1100_step k w_2 s (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩)
  exact ⟨z03 (zSt h1 h2) h3, hv⟩

theorem mode2_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    ((Conf w ([0, 0] +> rdata z)) [target_tm]⊢⁺ evalCfg (nMode2 w z)) ∧ ValidSeg (nMode2 w z) := by
  rcases exists_split_first_true hz with ⟨k, s, rfl⟩
  have hN0 : nMode2 w (List.replicate k false ++ (true :: s)) =
      nMode2Body k (iterInc (2 ^ (k + 1) - 1) w) (incB (s ++ [false])) := by
    unfold nMode2; rw [splitT_eq]
  rw [hN0]
  have hz_len : (List.replicate k false ++ (true :: s)).length = (k + 1) + s.length := by
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  have h_pow_z : 2 ^ (List.replicate k false ++ (true :: s)).length = 2 ^ (k + 1) * 2 ^ s.length := by
    rw [hz_len, Nat.pow_add]
  have hs_pos := pow2_pos s.length
  have hk_pos := pow2_pos k
  have h_2k1_ge : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have h_rem_2k1 : 2 ^ (k + 1) - 1 ≤ rem w := by
    have : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_rdata : ([0, 0] +> rdata (List.replicate k false ++ (true :: s))) =
      rdataOn (List.replicate k false) ([0] +> ([0, 1, 0, 0] +> rdata s)) := by
    rw [rdata, rdataOn_append, zero2_rdataOn_replicate_false]
    rfl
  rw [h_rdata]
  have h1 := mode2_count k w ([0, 1, 0, 0] +> rdata s) h_rem_2k1
  set w_inc := iterInc (2 ^ (k + 1) - 1) w
  have hw_inc_len : w_inc.length = w.length := length_iterInc _ _ h_rem_2k1
  have hw_inc_rem : rem w_inc = rem w - (2 ^ (k + 1) - 1) := rem_iterInc _ _ h_rem_2k1
  have hw_inc_ge : rem w_inc ≥ 2 ^ (k + 1) * (2 ^ s.length - 1) + 1 := by
    have h_dist : 2 ^ (k + 1) * (2 ^ s.length - 1) = 2 ^ (k + 1) * 2 ^ s.length - 2 ^ (k + 1) * 1 :=
      Nat.mul_sub_left_distrib (2 ^ (k + 1)) (2 ^ s.length) 1
    have h_le_pow : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * 2 ^ s.length := Nat.mul_le_mul_left _ hs_pos
    omega
  have h_sf_rem : rem (s ++ [false]) = 2 ^ s.length + rem s := by
    rw [rem_append]; simp [rem]
  have h_sf_pos : 0 < rem (s ++ [false]) := by omega
  have h_rdata_sf : rdata s = rdataOn (s ++ [false]) default := by
    change rdata s = rdata (s ++ List.replicate 1 false)
    exact (rdata_append_replicate_false s 1).symm
  have h2 := R101_on_core k w_inc (s ++ [false]) h_sf_pos default
  rw [← h_rdata_sf] at h2
  set z1 := incB (s ++ [false])
  have hz1_len : z1.length = s.length + 1 := by
    simp only [z1, length_incB _ h_sf_pos, List.length_append, List.length_singleton]
  have hz1_rem : rem z1 = 2 ^ s.length + rem s - 1 := by
    simp only [z1, rem_incB _ h_sf_pos, h_sf_rem]
  have hz1_mem : true ∈ z1 := by
    apply true_mem_of_rem_lt
    have hs_le := rem_le s
    rw [hz1_len, hz1_rem, Nat.pow_succ]
    omega
  have h_step12 := z03 h1 h2
  have hk_par : (∃ m, k = m + m) ∨ (∃ m, k = 2 * m + 1) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact Or.inl ⟨k / 2, by omega⟩
    · exact Or.inr ⟨k / 2, by omega⟩
  rcases hk_par with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm2 : m + m = 2 * m := by omega
    rw [hm2] at h_step12 hw_inc_ge h_len hz_len h_2k1_ge ⊢
    have h_pow_split : ones3 ^ (2 * m + 1) +> rdataOn z1 default =
        ones3 ^ (2 * m) +> ([1, 1] +> ([1] +> rdata z1)) := by
      rw [z09' ones3 (2 * m), append_assoc]; rfl
    rw [h_pow_split] at h_step12
    have h3a := push_ones3_pair m (true :: w_inc) ([1, 1] +> ([1] +> rdata z1))
    have h3b := push_false_step (List.replicate (3 * m) false ++ (true :: w_inc)) ([1] +> rdata z1)
    have h_w0_eq : false :: (List.replicate (3 * m) false ++ (true :: w_inc)) =
        List.replicate (3 * m + 1) false ++ (true :: w_inc) := by
      rw [← List.cons_append, ← List.replicate_succ]
    rw [h_w0_eq] at h3b
    set w0 := List.replicate (3 * m + 1) false ++ (true :: w_inc)
    have h_to_w0 := zPt h_step12 (z03 h3a h3b)
    have hw0_len : w0.length = 3 * m + 2 + w.length := by
      simp only [w0, List.length_append, List.length_replicate, List.length_cons, hw_inc_len]; omega
    have hp_3m1 : 2 ≤ 2 ^ (3 * m + 1) := by
      rw [Nat.pow_succ]; have := pow2_pos (3 * m); omega
    have hw0_rem : rem w0 = 2 ^ (3 * m + 1) * (2 * rem w_inc) + (2 ^ (3 * m + 1) - 1) := by
      simp only [w0, rem_append, List.length_replicate, rem_replicate_false, rem]
    have hw0_ge_4 : rem w0 ≥ 4 * rem w_inc + 1 := by
      have : 2 * (2 * rem w_inc) ≤ 2 ^ (3 * m + 1) * (2 * rem w_inc) := Nat.mul_le_mul_right _ hp_3m1
      omega
    rcases exists_split_first_true hz1_mem with ⟨k1, s', hz1_eq⟩
    have hz1_split_len : k1 + 1 + s'.length = s.length + 1 := by
      have := congrArg List.length hz1_eq
      simp only [List.length_append, List.length_replicate, List.length_cons] at this
      omega
    have hNe : nMode2Body (2 * m) w_inc z1 = nMode2Even w0 k1 s' := by
      have e1 : 2 * m % 2 = 0 := by omega
      have e2 : 2 * m / 2 = m := by omega
      unfold nMode2Body; rw [if_pos e1, e2, hz1_eq, splitT_eq]
    rw [hNe]
    rw [hz1_eq] at h_to_w0
    cases k1 with
    | zero =>
      simp only [List.replicate, List.nil_append] at h_to_w0 hz1_split_len
      have hs'_len : s'.length = s.length := by omega
      have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (2 * m + 1) * (2 ^ s.length - 1) :=
        Nat.mul_le_mul_right _ h_2k1_ge
      obtain ⟨h4, hv⟩ := step_one_rdata_true w0 s' (by omega) (by omega) (by rw [hs'_len]; omega) (by omega)
      exact ⟨zPt h_to_w0 h4, hv⟩
    | succ k0 =>
      simp only [List.replicate_succ, List.cons_append] at h_to_w0
      have hs_split : s.length = (k0 + 1) + s'.length := by omega
      have h_pow_s : 2 ^ s.length = 2 ^ (k0 + 1) * 2 ^ s'.length := by rw [hs_split, Nat.pow_add]
      have hp_k01 : 2 ≤ 2 ^ (k0 + 1) := by rw [Nat.pow_succ]; have := pow2_pos k0; omega
      have hp_k02 : 2 ^ (k0 + 2) = 2 * 2 ^ (k0 + 1) := by rw [Nat.pow_succ]; omega
      have hp_s' := pow2_pos s'.length
      have h_mul_2m1 : 2 * (2 ^ s.length - 1) ≤ 2 ^ (2 * m + 1) * (2 ^ s.length - 1) :=
        Nat.mul_le_mul_right _ h_2k1_ge
      have h_ge_k02 : 2 ^ (k0 + 2) * 1 ≤ 2 ^ (k0 + 2) * 2 ^ s'.length := Nat.mul_le_mul_left _ hp_s'
      have h_ge_s' : 4 * 2 ^ s'.length ≤ 2 ^ (k0 + 2) * 2 ^ s'.length := by
        apply Nat.mul_le_mul_right; omega
      have h_2s : 2 * (2 ^ s.length - 1) = 2 ^ (k0 + 2) * 2 ^ s'.length - 2 := by
        rw [Nat.mul_sub_left_distrib, h_pow_s, ← Nat.mul_assoc, ← hp_k02, Nat.mul_one]
      have h_w_inc_bound : rem w_inc ≥ 2 ^ (k0 + 2) * 2 ^ s'.length - 1 := by omega
      obtain ⟨h4, hv⟩ := step_one_rdata_false k0 w0 s' (by omega) (by omega)
      exact ⟨zPt h_to_w0 h4, hv⟩
  · have hNo : nMode2Body (2 * m + 1) w_inc z1 =
        (.mode0, List.replicate (3 * (m + 1)) false ++ (true :: w_inc), z1) := by
      have e1 : ¬ ((2 * m + 1) % 2 = 0) := by omega
      have e2 : (2 * m + 1) / 2 = m := by omega
      unfold nMode2Body; rw [if_neg e1, e2]
    rw [hNo]
    have h_even : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [h_even] at h_step12
    have h3 := push_ones3_pair (m + 1) (true :: w_inc) (rdata z1)
    set w_new := List.replicate (3 * (m + 1)) false ++ (true :: w_inc)
    have h_all := z02 h_step12 h3
    refine ⟨h_all, vmk hz1_mem ?_ ?_⟩
    · simp only [w_new, List.length_append, List.length_replicate, List.length_cons, hw_inc_len, hz1_len]
      omega
    · simp only [w_new, rem_append, List.length_replicate, rem_replicate_false, rem, hz1_len]
      have hp_3m := pow2_pos (3 * (m + 1))
      have : 1 * (2 * rem w_inc) ≤ 2 ^ (3 * (m + 1)) * (2 * rem w_inc) := Nat.mul_le_mul_right _ hp_3m
      have h_mul : 2 * (2 ^ s.length - 1) ≤ 2 ^ (2 * m + 1 + 1) * (2 ^ s.length - 1) :=
        Nat.mul_le_mul_right _ h_2k1_ge
      rw [Nat.pow_succ]
      omega

/-! ## Exact Halting Trajectory on the Overflow Boundary (`mode2_overflow_halts`) -/

