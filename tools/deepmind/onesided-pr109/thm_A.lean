
namespace BusyBeaver.OswsHaltsIff.@@NS@@

private theorem iter_zero {S : Type} (f : S → Option S) (s : S) : BusyBeaver.iterGuardedStack f 0 s = some s := rfl

private theorem iter_succ_left {S : Type} (f : S → Option S) (m : ℕ) (s : S) :
    BusyBeaver.iterGuardedStack f (m + 1) s = (f s).bind (BusyBeaver.iterGuardedStack f m) := by
  show Option.casesOn (motive := fun _ => Option S) (f s) none (BusyBeaver.iterGuardedStack f m) = _
  cases f s <;> rfl

private theorem iter_succ' {S : Type} (f : S → Option S) :
    ∀ (m : ℕ) (s : S), BusyBeaver.iterGuardedStack f (m + 1) s = (BusyBeaver.iterGuardedStack f m s).bind f
  | 0, s => by rw [iter_succ_left, iter_zero, Option.bind_some]; cases f s <;> rfl
  | m + 1, s => by
      rw [iter_succ_left, iter_succ_left]
      cases f s with
      | none => rfl
      | some s' => exact iter_succ' f m s'

private theorem orbit_reach {k : ℕ} {Λ S : Type} [Inhabited Λ]
    (M : BusyBeaver.Machine (Fin (k + 2)) Λ) (V : S → Prop) (E : S → BusyBeaver.Cfg (Fin (k + 2)) Λ) (f : S → Option S) (s₀ : S)
    (hs : ∀ s s', V s → f s = some s' → V s' ∧ ∃ n, 1 ≤ n ∧ BusyBeaver.multiStep M (E s) n = some (E s'))
    (h₀ : V s₀) (hi : ∃ N, BusyBeaver.multiStep M (BusyBeaver.init []) N = some (E s₀)) :
    ∀ (m : ℕ) (s : S), BusyBeaver.iterGuardedStack f m s₀ = some s →
      V s ∧ ∃ N, m ≤ N ∧ BusyBeaver.multiStep M (BusyBeaver.init []) N = some (E s)
  | 0, s, h => by
      have h' : some s₀ = some s := h
      cases h'
      obtain ⟨N, hN⟩ := hi
      exact ⟨h₀, N, Nat.zero_le _, hN⟩
  | m + 1, s, h => by
      rw [iter_succ'] at h
      rcases hm : BusyBeaver.iterGuardedStack f m s₀ with _ | sm
      · rw [hm] at h; nomatch h
      · rw [hm, Option.bind_some] at h
        obtain ⟨hv, N, hN, hr⟩ := orbit_reach M V E f s₀ hs h₀ hi m sm hm
        obtain ⟨hv', n, hn, hr'⟩ := hs sm s hv h
        exact ⟨hv', N + n, by omega, BusyBeaver.multiStep_trans hr hr'⟩

private theorem iter_none_extract {S : Type} (f : S → Option S) :
    ∀ (m : ℕ) (s₀ : S), BusyBeaver.iterGuardedStack f m s₀ = none →
      ∃ j s, BusyBeaver.iterGuardedStack f j s₀ = some s ∧ f s = none
  | 0, _, h => nomatch h
  | m + 1, s₀, h => by
      rw [iter_succ'] at h
      rcases hm : BusyBeaver.iterGuardedStack f m s₀ with _ | sm
      · exact iter_none_extract f m s₀ hm
      · rw [hm, Option.bind_some] at h
        exact ⟨m, sm, hm, h⟩

/-- A machine with a sound macro orbit halts exactly when the orbit reaches `none`. -/
theorem isHalt_iff_orbit_none {k : ℕ} {Λ S : Type} [Inhabited Λ]
    (M : BusyBeaver.Machine (Fin (k + 2)) Λ) (V : S → Prop) (E : S → BusyBeaver.Cfg (Fin (k + 2)) Λ) (f : S → Option S) (s₀ : S)
    (hs : ∀ s s', V s → f s = some s' → V s' ∧ ∃ n, 1 ≤ n ∧ BusyBeaver.multiStep M (E s) n = some (E s'))
    (hn : ∀ s, V s → f s = none → ∃ n c, BusyBeaver.multiStep M (E s) n = some c ∧ (BusyBeaver.step M c).isNone)
    (h₀ : V s₀) (hi : ∃ N, BusyBeaver.multiStep M (BusyBeaver.init []) N = some (E s₀)) :
    BusyBeaver.IsHalt M ↔ ∃ j, BusyBeaver.iterGuardedStack f j s₀ = none := by
  constructor
  · rintro ⟨cfg, ⟨T, hT⟩, hstop⟩
    refine Classical.byContradiction fun hno => ?_
    rcases hit : BusyBeaver.iterGuardedStack f (T + 1) s₀ with _ | s
    · exact hno ⟨T + 1, hit⟩
    · obtain ⟨_, N, hN, hr⟩ := orbit_reach M V E f s₀ hs h₀ hi (T + 1) s hit
      obtain ⟨r, rfl⟩ : ∃ r, N = T + (r + 1) := ⟨N - T - 1, by omega⟩
      have hstop' : BusyBeaver.step M cfg = none := Option.isNone_iff_eq_none.mp hstop
      rw [BusyBeaver.multiStep_add, hT, Option.bind_some, BusyBeaver.multiStep_of_step_eq_none hstop'] at hr
      nomatch hr
  · rintro ⟨j, hj⟩
    obtain ⟨i, s, hi', hnone⟩ := iter_none_extract f j s₀ hj
    obtain ⟨hv, N, _, hr⟩ := orbit_reach M V E f s₀ hs h₀ hi i s hi'
    obtain ⟨n, c, hc, hstop⟩ := hn s hv hnone
    exact ⟨c, ⟨N + n, BusyBeaver.multiStep_trans hr hc⟩, hstop⟩

end BusyBeaver.OswsHaltsIff.@@NS@@

namespace BusyBeaver.@@NS@@

/-- The halts-iff map on `@@TM@@`, from the soundness proofs inside the reduction's goal proof. -/
private theorem isHalt_iff_stack_orbit_tm :
    BusyBeaver.IsHalt @@TM@@ ↔ ∃ j, BusyBeaver.iterGuardedStack (@@STEP_FN@@) j (@@S0@@) = none := by
  refine BusyBeaver.OswsHaltsIff.@@NS@@.isHalt_iff_orbit_none @@TM@@ (fun s => evalOneSidedValid (@@GUARD@@) s = true)
    (@@EVAL@@) (@@STEP_FN@@) (@@S0@@) ?_ ?_ (osws_part% @@THM@@ 36) ?_
  · intro s s' hv h
    obtain ⟨hv', n, hJ, -, -, hr⟩ := (osws_part% @@THM@@ 31) s s' hv h
    exact ⟨hv', n, hJ.1, hr⟩
  · intro s hv h
    obtain ⟨n, c, -, hr, hh⟩ := (osws_part% @@THM@@ 32) s hv h
    exact ⟨n, c, hr, hh⟩
  · obtain ⟨N, -, hN⟩ := (osws_part% @@THM@@ 38 : BusyBeaver.ReachesPlus @@TM@@ (BusyBeaver.init []) ((@@EVAL@@) (@@S0@@)))
    exact ⟨N, hN⟩

#print axioms isHalt_iff_stack_orbit_tm

end BusyBeaver.@@NS@@
