/-! ## Mode 0 step: successor or halt -/

theorem mode0_step (w z : List Bool)
    (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) :
    (∀ s', nMode0 w z = some s' →
      ((Conf w (rdata z)) [target_tm]⊢⁺ evalCfg s') ∧ ValidSeg s') ∧
    (nMode0 w z = none → ∃ c', ((Conf w (rdata z)) [target_tm]⊢⁺ c') ∧ (step target_tm c').isNone) := by
  have hN0 : nMode0 w z = nMode0Body w.length (splitT (iterInc (rem w + 1)
      ((z ++ List.replicate (w.length - z.length) false) ++ [false]))) := rfl
  rw [hN0]
  set L := w.length
  have hz_pos : 1 ≤ z.length := by
    cases z with
    | nil => cases hz
    | cons _ _ => simp
  have hL_ge2 : 2 ≤ L := by omega
  set d := L - z.length
  have hd_pos : 1 ≤ d := by omega
  set v := z ++ List.replicate d false
  set u := v ++ [false]
  have hv_len : v.length = L := by
    simp only [v, List.length_append, List.length_replicate]; omega
  have hu_len : u.length = L + 1 := by
    simp only [u, List.length_append, List.length_singleton, hv_len]
  have hu_eq : z ++ List.replicate (d + 1) false = u := by
    simp only [u, v, List.append_assoc]
    congr 1
    rw [List.replicate_add]
    rfl
  have hrdata_u : rdata u = rdata z := by
    rw [← hu_eq, rdata_append_replicate_false]
  have h_rem_v_lt : rem v < 2 ^ L - 1 := by
    by_contra h_ge
    have hv_le := rem_le v
    rw [hv_len] at hv_le
    have hv_eq : v = List.replicate L false := by
      apply eq_of_rem_eq_of_length_eq
      · rw [hv_len, List.length_replicate]
      · rw [rem_replicate_false L]; omega
    have h_mem : true ∈ List.replicate L false := by
      rw [← hv_eq]
      exact List.mem_append_left _ hz
    exact Bool.noConfusion (List.eq_of_mem_replicate h_mem)
  have h_rem_u : rem u = 2 ^ L + rem v := by
    change rem (v ++ [false]) = 2 ^ L + rem v
    rw [rem_append, hv_len]
    simp [rem]
  have hw_le : rem w ≤ 2 ^ L - 1 := rem_le w
  have h_w_lt_u : rem w < rem u := by omega
  have h1 := steps_inc_on (rem w) w u default (le_refl _) (by omega)
  rw [show rdataOn u default = rdata u from rfl, hrdata_u, iterInc_rem_eq w] at h1
  have h_rem_iter_u : 0 < rem (iterInc (rem w) u) := by
    rw [rem_iterInc _ _ (by omega)]; omega
  have h2 := LOverflow_default L (iterInc (rem w) u) h_rem_iter_u
  have h_inc_iter : incB (iterInc (rem w) u) = iterInc (rem w + 1) u := rfl
  rw [h_inc_iter] at h2
  set z1 := iterInc (rem w + 1) u
  have hz1_len : z1.length = L + 1 := by
    rw [length_iterInc _ _ (by omega), hu_len]
  have hz1_rem : rem z1 = rem u - (rem w + 1) := rem_iterInc _ _ (by omega)
  have hz1_mem : true ∈ z1 := by
    apply true_mem_of_rem_lt
    rw [hz1_len, hz1_rem, Nat.pow_succ]
    have := pow2_pos z.length
    omega
  have h_step12 := z03 h1 h2
  rcases exists_split_first_true hz1_mem with ⟨k1, s', hz1_eq⟩
  have hz1_split_len : k1 + 1 + s'.length = L + 1 := by
    have := congrArg List.length hz1_eq
    simp only [List.length_append, List.length_replicate, List.length_cons] at this
    omega
  rw [hz1_eq, splitT_eq]
  rw [hz1_eq] at h_step12
  cases k1 with
  | zero =>
    simp only [List.replicate, List.nil_append] at h_step12 hz1_split_len
    have hs'_len : s'.length = L := by omega
    have hp_L := pow2_pos L
    have h_rem_L : rem (List.replicate L false) = 2 ^ L - 1 := rem_replicate_false L
    have h_2L : 2 ≤ 2 ^ L := by
      have : L = (L - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; have := pow2_pos (L - 1); omega
    obtain ⟨h3, hv⟩ := step_one_rdata_true (List.replicate L false) s'
      (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
      (by rw [h_rem_L, hs'_len]; omega) (by rw [h_rem_L]; omega)
    refine ⟨fun s'' hs'' => ?_, fun h => by simp [nMode0Body] at h⟩
    simp only [nMode0Body, Option.some.injEq] at hs''
    subst hs''
    exact ⟨zPt h_step12 h3, hv⟩
  | succ k0 =>
    cases s' with
    | nil =>
      simp only [List.length_nil] at hz1_split_len
      have hk0_L : L = k0 + 1 := by omega
      rw [hk0_L] at h_step12
      refine ⟨fun s'' hs'' => by simp [nMode0Body] at hs'', fun _ => ?_⟩
      rcases mode2_overflow_halts k0 with ⟨cfg, h_halt, h_none⟩
      exact ⟨cfg, zPt h_step12 h_halt, h_none⟩
    | cons b s_tail =>
      simp only [List.replicate_succ, List.cons_append] at h_step12
      set s_ne := b :: s_tail
      have hs_ne_len : s_ne.length = s_tail.length + 1 := rfl
      have hL_split : L = (k0 + 1) + s_ne.length := by omega
      have h_pow_L : 2 ^ L = 2 ^ (k0 + 1) * 2 ^ s_ne.length := by rw [hL_split, Nat.pow_add]
      have hp_k01 := pow2_pos (k0 + 1)
      have hp_k02 : 2 ^ (k0 + 2) = 2 * 2 ^ (k0 + 1) := by rw [Nat.pow_succ]; omega
      have hp_sne : 2 ≤ 2 ^ s_ne.length := by
        rw [hs_ne_len, Nat.pow_succ]; have := pow2_pos s_tail.length; omega
      have h_mul_sne : 1 * (2 ^ s_ne.length - 2) ≤ 2 ^ (k0 + 1) * (2 ^ s_ne.length - 2) :=
        Nat.mul_le_mul_right _ hp_k01
      have h_dist : 2 ^ (k0 + 1) * (2 ^ s_ne.length - 2) = 2 ^ (k0 + 1) * 2 ^ s_ne.length - 2 ^ (k0 + 1) * 2 :=
        Nat.mul_sub_left_distrib _ _ _
      have h_le_mul2 : 2 ^ (k0 + 1) * 2 ≤ 2 ^ (k0 + 1) * 2 ^ s_ne.length :=
        Nat.mul_le_mul_left _ hp_sne
      have h_rem_L : rem (List.replicate L false) = 2 ^ L - 1 := rem_replicate_false L
      obtain ⟨h3, hv⟩ := step_one_rdata_false k0 (List.replicate L false) s_ne
        (by rw [List.length_replicate]; omega) (by rw [h_rem_L, h_pow_L]; omega)
      refine ⟨fun s'' hs'' => ?_, fun h => by simp [nMode0Body, s_ne] at h⟩
      simp only [nMode0Body, s_ne, Option.some.injEq] at hs''
      subst hs''
      exact ⟨zPt h_step12 h3, hv⟩

/-! ## The machine follows `next` -/

theorem next_sound (s : SegState) (h : ValidSeg s) :
    (∀ s', next s = some s' → ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')) ∧
    (next s = none → ∃ c', ((evalCfg s) [target_tm]⊢⁺ c') ∧ (step target_tm c').isNone) := by
  rcases s with ⟨m, w, z⟩
  obtain ⟨hz, h_len, h_rem⟩ := h
  cases m with
  | mode0 =>
    obtain ⟨hs, hn⟩ := mode0_step w z hz h_len h_rem
    exact ⟨fun s' h' => (hs s' h').symm, hn⟩
  | mode1 =>
    obtain ⟨h1, hv⟩ := mode1_step w z hz h_len h_rem
    refine ⟨fun s' h' => ?_, fun h' => by simp [next] at h'⟩
    simp only [next, Option.some.injEq] at h'
    subst h'
    exact ⟨hv, h1⟩
  | mode2 =>
    obtain ⟨h1, hv⟩ := mode2_step w z hz h_len h_rem
    refine ⟨fun s' h' => ?_, fun h' => by simp [next] at h'⟩
    simp only [next, Option.some.injEq] at h'
    subst h'
    exact ⟨hv, h1⟩

theorem init_reaches_s0 : (init []) [target_tm]⊢⁺ evalCfg s0 := by
  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = (default {{0}}> default) := rfl
  show ((init []) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (Conf [false, false] (rdata [true]))
  rw [h_init]
  unfold Conf rdata
  simp only [data_cons, data_nil, bit, rdataOn_cons, rdataOn_nil, rblock, rd1, append_cons, append_nil, z00]
  execute
