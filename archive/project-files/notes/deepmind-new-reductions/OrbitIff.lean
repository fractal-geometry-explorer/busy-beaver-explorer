module

public import BusyBeaver.Basic

/-!
# Halting is reaching `none` on a sound macro orbit (`BusyBeaver.Equivalences.OrbitIff`)

Written for busy-beaver-explorer (not part of DeepMind's cryptids). If a computable macro step `f`
on abstract states is sound for a machine `M` (every `f s = some s'` is at least one raw step from
`E s` to `E s'`, and every `f s = none` reaches a halting configuration) and the blank tape reaches
`E s₀`, then `M` halts from the blank tape exactly when the orbit of `f` from `s₀` reaches `none`.

Two machines whose sound macro steps and starts are the same function and state therefore halt
together, whatever their encodings `E`.
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.Equivalences

/-- `k` iterations of a partial map. -/
def orbit {S : Type} (f : S → Option S) : ℕ → S → Option S
  | 0, s => some s
  | k + 1, s => (f s).bind (orbit f k)

theorem orbit_succ_right {S : Type} (f : S → Option S) :
    ∀ (k : ℕ) (s : S), orbit f (k + 1) s = (orbit f k s).bind f
  | 0, s => by cases h : f s <;> simp [orbit, h]
  | k + 1, s => by
      show (f s).bind (orbit f (k + 1)) = ((f s).bind (orbit f k)).bind f
      cases f s with
      | none => rfl
      | some s' => exact orbit_succ_right f k s'

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

private theorem orbit_reach (M : Machine Γ Λ) {S : Type} (V : S → Prop) (E : S → Cfg Γ Λ)
    (f : S → Option S) (s₀ : S)
    (hs : ∀ s s', V s → f s = some s' → V s' ∧ ReachesPlus M (E s) (E s'))
    (h₀ : V s₀) (N₀ : ℕ) (hi : multiStep M (init []) N₀ = some (E s₀)) :
    ∀ (k : ℕ) (s : S), orbit f k s₀ = some s →
      V s ∧ ∃ N, k ≤ N ∧ multiStep M (init []) N = some (E s)
  | 0, s, h => by
      simp only [orbit, Option.some.injEq] at h
      subst h
      exact ⟨h₀, N₀, Nat.zero_le _, hi⟩
  | k + 1, s, h => by
      rw [orbit_succ_right] at h
      rcases hk : orbit f k s₀ with _ | sk
      · rw [hk] at h; nomatch h
      · rw [hk, Option.bind_some] at h
        obtain ⟨hv, N, hN, hr⟩ := orbit_reach M V E f s₀ hs h₀ N₀ hi k sk hk
        obtain ⟨hv', n, hn, hr'⟩ := hs sk s hv h
        exact ⟨hv', N + n, by omega, multiStep_trans hr hr'⟩

private theorem orbit_none_first {S : Type} (f : S → Option S) :
    ∀ (k : ℕ) (s₀ : S), orbit f k s₀ = none → ∃ j s, orbit f j s₀ = some s ∧ f s = none
  | 0, _, h => nomatch h
  | k + 1, s₀, h => by
      cases hf : f s₀ with
      | none => exact ⟨0, s₀, rfl, hf⟩
      | some s₁ =>
          have h' : orbit f k s₁ = none := by simpa [orbit, hf] using h
          obtain ⟨j, s, hj, hn⟩ := orbit_none_first f k s₁ h'
          exact ⟨j + 1, s, by simp [orbit, hf, hj], hn⟩

/-- A machine with a sound macro orbit halts exactly when the orbit reaches `none`. -/
theorem isHalt_iff_orbit_none (M : Machine Γ Λ) {S : Type} (V : S → Prop) (E : S → Cfg Γ Λ)
    (f : S → Option S) (s₀ : S)
    (hs : ∀ s s', V s → f s = some s' → V s' ∧ ReachesPlus M (E s) (E s'))
    (hn : ∀ s, V s → f s = none → ∃ c, ReachesPlus M (E s) c ∧ (step M c).isNone)
    (h₀ : V s₀) (hi : ReachesPlus M (init []) (E s₀)) :
    IsHalt M ↔ ∃ k, orbit f k s₀ = none := by
  obtain ⟨N₀, -, hN₀⟩ := hi
  constructor
  · rintro ⟨cfg, ⟨T, hT⟩, hstop⟩
    refine Classical.byContradiction fun hno => ?_
    rcases hit : orbit f (T + 1) s₀ with _ | s
    · exact hno ⟨T + 1, hit⟩
    · obtain ⟨_, N, hN, hr⟩ := orbit_reach M V E f s₀ hs h₀ N₀ hN₀ (T + 1) s hit
      obtain ⟨r, rfl⟩ : ∃ r, N = T + (r + 1) := ⟨N - T - 1, by omega⟩
      have hstop' : step M cfg = none := Option.isNone_iff_eq_none.mp hstop
      rw [multiStep_add, hT, Option.bind_some, multiStep_of_step_eq_none hstop'] at hr
      nomatch hr
  · rintro ⟨k, hk⟩
    obtain ⟨j, s, hj, hnone⟩ := orbit_none_first f k s₀ hk
    obtain ⟨hv, N, _, hr⟩ := orbit_reach M V E f s₀ hs h₀ N₀ hN₀ j s hj
    obtain ⟨c, ⟨n, -, hc⟩, hstop⟩ := hn s hv hnone
    exact ⟨c, ⟨N + n, multiStep_trans hr hc⟩, hstop⟩

end BusyBeaver.Equivalences
