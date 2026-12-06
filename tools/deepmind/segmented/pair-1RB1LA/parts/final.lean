
/-! ## The two machines halt together -/

theorem iterWordMacro_add' {S : Type} (f : S → Option S) :
    ∀ (m n : ℕ) (s : S),
      iterWordMacro f (m + n) s = (iterWordMacro f m s).bind (iterWordMacro f n)
  | 0, n, s => by simp [iterWordMacro]
  | m + 1, n, s => by
      rw [Nat.add_right_comm, iterWordMacro, iterWordMacro]
      cases f s with
      | none => rfl
      | some s' => exact iterWordMacro_add' f m n s'

theorem multiStep_of_plus {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {M : Machine Γ Λ}
    {c c' : Cfg Γ Λ} (h : c [M]⊢⁺ c') : ∃ n, 1 ≤ n ∧ multiStep M c n = some c' := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, h⟩

/-- Every state of an orbit is valid and reached from the blank tape in at least as many raw
steps as macro steps. -/
theorem orbit_valid_reach {Γ Λ S : Type} [Inhabited Γ] [Inhabited Λ]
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
      rw [iterWordMacro_add' f m 1] at h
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

theorem iter_none_extract {S : Type} (f : S → Option S) :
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

/-- A machine that follows a valid orbit halts exactly when the orbit reaches `none`. -/
theorem isHalt_iff_orbit_none {Γ Λ S : Type} [Inhabited Γ] [Inhabited Λ]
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

/-- `IsHalt` of each machine is the orbit of `next` reaching `none`. -/
theorem isHalt_A_iff : IsHalt A.target_tm ↔ ∃ k, iterWordMacro next k s0 = none :=
  isHalt_iff_orbit_none A.target_tm ValidSeg evalCfg next s0
    (fun s s' hv h => by
      obtain ⟨hv', hr⟩ := (A.next_sound s hv).1 s' h
      exact ⟨hv', multiStep_of_plus hr⟩)
    (fun s hv h => by
      obtain ⟨c, ⟨n, _, hr⟩, hh⟩ := (A.next_sound s hv).2 h
      exact ⟨n, c, hr, hh⟩)
    valid_s0 (by obtain ⟨n, _, h⟩ := A.init_reaches_s0; exact ⟨n, h⟩)

theorem isHalt_B_iff : IsHalt B.target_tm ↔ ∃ k, iterWordMacro next k s0 = none :=
  isHalt_iff_orbit_none B.target_tm ValidSeg evalCfg next s0
    (fun s s' hv h => by
      obtain ⟨hv', hr⟩ := (B.next_sound s hv).1 s' h
      exact ⟨hv', multiStep_of_plus hr⟩)
    (fun s hv h => by
      obtain ⟨c, ⟨n, _, hr⟩, hh⟩ := (B.next_sound s hv).2 h
      exact ⟨n, c, hr, hh⟩)
    valid_s0 (by obtain ⟨n, _, h⟩ := B.init_reaches_s0; exact ⟨n, h⟩)

/-- The `(6, 2)` machine `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`. -/
abbrev target_A : Machine (Fin 2) (Fin 6) :=
  (load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---" : ConjectureMachines.Machine 6 2).toBB

/-- The `(6, 2)` machine `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`. -/
abbrev target_B : Machine (Fin 2) (Fin 6) :=
  (load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---" : ConjectureMachines.Machine 6 2).toBB

theorem target_A_eq : target_A = A.target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

theorem target_B_eq : target_B = B.target_tm := by
  funext q s
  match q, s with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1
  | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 => rfl

/-- **The two machines halt together.** `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` halts from the
blank tape if and only if `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` does: both halt exactly when the
orbit of the shared map `next` from `s0` reaches `none`. -/
theorem halts_iff_pair : IsHalt target_A ↔ IsHalt target_B := by
  rw [target_A_eq, target_B_eq, isHalt_A_iff, isHalt_B_iff]

/-- Both machines halt exactly when `next`'s orbit reaches `none`. -/
theorem halts_iff_next : IsHalt target_A ↔ ∃ k, iterWordMacro next k s0 = none := by
  rw [target_A_eq, isHalt_A_iff]

