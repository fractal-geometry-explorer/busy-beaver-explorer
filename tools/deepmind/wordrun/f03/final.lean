-- ============================================================================
-- The two machines halt together
-- ============================================================================

/-- Every state of a word-run orbit is valid and reached from the blank tape in at least as many
raw steps as macro steps. -/
private theorem orbit_valid_reach {Γ Λ S : Type} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (V : S → Prop) (E : S → Cfg Γ Λ) (f : S → Option S) (s₀ : S)
    (hs : ∀ s s', V s → f s = some s' → V s' ∧ ∃ n, 1 ≤ n ∧ multiStep M (E s) n = some (E s'))
    (h₀ : V s₀) (hi : ∃ N, multiStep M (init []) N = some (E s₀)) :
    ∀ (m : ℕ) (s : S), iterWordMacro f m s₀ = some s →
      V s ∧ ∃ N, m ≤ N ∧ multiStep M (init []) N = some (E s)
  | 0, s, h => by
      simp only [iterWordMacro, Option.some.injEq] at h
      subst h
      obtain ⟨N, hN⟩ := hi
      exact ⟨h₀, N, Nat.zero_le _, hN⟩
  | m + 1, s, h => by
      rw [iterWordMacro_add f m 1] at h
      rcases hm : iterWordMacro f m s₀ with _ | sm
      · rw [hm] at h; nomatch h
      · rw [hm] at h
        have h1 : f sm = some s := by
          cases hf : f sm with
          | none => simp [iterWordMacro, hf] at h
          | some s' => simp [iterWordMacro, hf] at h; rw [h]
        obtain ⟨hv, N, hN, hr⟩ := orbit_valid_reach M V E f s₀ hs h₀ hi m sm hm
        obtain ⟨hv', n, hn, hr'⟩ := hs sm s hv h1
        exact ⟨hv', N + n, by omega, multiStep_trans hr hr'⟩

private theorem iter_none_extract {S : Type} (f : S → Option S) :
    ∀ (m : ℕ) (s₀ : S), iterWordMacro f m s₀ = none →
      ∃ j s, iterWordMacro f j s₀ = some s ∧ f s = none
  | 0, _, h => nomatch h
  | m + 1, s₀, h => by
      cases hfs : f s₀ with
      | none => exact ⟨0, s₀, rfl, hfs⟩
      | some s₁ =>
          have h' : iterWordMacro f m s₁ = none := by simpa [iterWordMacro, hfs] using h
          obtain ⟨j, s, hj, hn⟩ := iter_none_extract f m s₁ h'
          exact ⟨j + 1, s, by simp [iterWordMacro, hfs, hj], hn⟩

/-- A machine with a word-run orbit halts exactly when the orbit reaches `none`. -/
private theorem isHalt_iff_orbit_none {Γ Λ S : Type} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (V : S → Prop) (E : S → Cfg Γ Λ) (f : S → Option S) (s₀ : S)
    (hs : ∀ s s', V s → f s = some s' → V s' ∧ ∃ n, 1 ≤ n ∧ multiStep M (E s) n = some (E s'))
    (hn : ∀ s, V s → f s = none → ∃ n c, multiStep M (E s) n = some c ∧ (step M c).isNone)
    (h₀ : V s₀) (hi : ∃ N, multiStep M (init []) N = some (E s₀)) :
    IsHalt M ↔ ∃ k, iterWordMacro f k s₀ = none := by
  constructor
  · rintro ⟨cfg, ⟨T, hT⟩, hstop⟩
    refine Classical.byContradiction fun hno => ?_
    have hk : iterWordMacro f (T + 1) s₀ ≠ none := fun h => hno ⟨T + 1, h⟩
    rcases hit : iterWordMacro f (T + 1) s₀ with _ | s
    · exact hk hit
    · obtain ⟨_, N, hN, hr⟩ := orbit_valid_reach M V E f s₀ hs h₀ hi (T + 1) s hit
      obtain ⟨r, rfl⟩ : ∃ r, N = T + (r + 1) := ⟨N - T - 1, by omega⟩
      have hstop' : step M cfg = none := Option.isNone_iff_eq_none.mp hstop
      rw [multiStep_add, hT, Option.bind_some, multiStep_of_step_eq_none hstop'] at hr
      nomatch hr
  · rintro ⟨k, hk⟩
    obtain ⟨j, s, hj, hnone⟩ := iter_none_extract f k s₀ hk
    obtain ⟨hv, N, _, hr⟩ := orbit_valid_reach M V E f s₀ hs h₀ hi j s hj
    obtain ⟨n, c, hc, hstop⟩ := hn s hv hnone
    exact ⟨c, ⟨N + n, multiStep_trans hr hc⟩, hstop⟩

private theorem init_reach_A : ∃ N, multiStep target_tm (init []) N = some (evalCfg s0) :=
  ⟨59, chkLR 59 0 1 [] [] [0, 1, 0, 1, 0, 1, 1] [0, 0, 1] rfl
      (by
        simp only [s0, evalCfg, mkSys, qMode, encHalf, encRegs, encRegsAux, specL, specR,
          ← append_assoc_blank]
        rfl)
      (by decide)⟩

private theorem init_reach_B : ∃ N, multiStep target_tm_B (init []) N = some (evalCfg s0) :=
  ⟨59, chkLR_B 59 0 1 [] [] [0, 1, 0, 1, 0, 1, 1] [0, 0, 1] rfl
      (by
        simp only [s0, evalCfg, mkSys, qMode, encHalf, encRegs, encRegsAux, specL, specR,
          ← append_assoc_blank]
        rfl)
      (by decide)⟩

/-- **The two machines halt together.** `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` halts from the
blank tape if and only if `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` does: both halt exactly when
the one shared word-run orbit reaches `none`. -/
theorem halts_iff_pair :
    IsHalt BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.target ↔
      IsHalt target_B := by
  have hA := isHalt_iff_orbit_none target_tm ValidState evalCfg stepMacro s0
    (fun s s' hv h => by
      obtain ⟨hv', n, hp, hr⟩ := word_run_step_sound s s' hv h
      exact ⟨hv', n, hp.1, hr⟩)
    (fun s hv h => by
      obtain ⟨n, c, _, _, hr, hh⟩ := stepMacro_none_halts s hv h
      exact ⟨n, c, hr, hh⟩)
    valid_s0 init_reach_A
  have hB := isHalt_iff_orbit_none target_tm_B ValidState evalCfg stepMacro s0
    (fun s s' hv h => by
      obtain ⟨hv', n, hp, hr⟩ := word_run_step_sound_B s s' hv h
      exact ⟨hv', n, hp.1, hr⟩)
    (fun s hv h => by
      obtain ⟨n, c, _, _, hr, hh⟩ := stepMacro_none_halts_B s hv h
      exact ⟨n, c, hr, hh⟩)
    valid_s0 init_reach_B
  rw [target_eq_target_tm, target_eq_target_tm_B,
    hA, hB]
