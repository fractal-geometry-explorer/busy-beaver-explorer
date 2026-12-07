module

public import BusyBeaver.Basic
public import BusyBeaver.Lead1.ASharp
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.Proof
public import BusyBeaver.BB6.Accelerations.SegmentedReduction.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.Proof
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-!
# `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` and `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` halt together

Written for busy-beaver-explorer, on top of DeepMind's cryptids library. The two machines differ only
in F0 (`0RB` against `1RC`). Whenever F reads 0 with a 0 to its right, both reach the same
configuration three steps later. `ASharp.halt_only_F` (DeepMind's proof rerun on a split machine)
shows that machine A never reads F0 with a 1 to its right. A macro step that jumps over each F0
read is then sound for both machines, and `isHalt_iff_orbit_none` gives `IsHalt A ↔ IsHalt B`.
-/

@[expose] public section

open Turing BusyBeaver

namespace BusyBeaver.Lead1

/-! ## Halting is reaching `none` on a sound macro orbit -/

/-- `k` iterations of a partial map. -/
def orbit {S : Type} (f : S → Option S) : ℕ → S → Option S
  | 0, s => some s
  | k + 1, s => (f s).bind (orbit f k)

theorem orbit_succ_right {S : Type} (f : S → Option S) :
    ∀ (k : ℕ) (s : S), orbit f (k + 1) s = (orbit f k s).bind f
  | 0, s => by cases h : f s <;> simp [orbit, h]
  | k + 1, s => by
      change (f s).bind (orbit f (k + 1)) = ((f s).bind (orbit f k)).bind f
      cases f s with
      | none => rfl
      | some s' => exact orbit_succ_right f k s'

section generic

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

/-- If a run is `none` at time `n`, it was at a halting configuration at some earlier time. -/
theorem exists_halt_of_multiStep_none (M : Machine Γ Λ) (c : Cfg Γ Λ) :
    ∀ n, multiStep M c n = none → ∃ m < n, ∃ h, multiStep M c m = some h ∧ step M h = none
  | 0, h => nomatch h
  | n + 1, h => by
      rw [multiStep_succ'] at h
      rcases hn : multiStep M c n with _ | d
      · obtain ⟨m, hm, e, he, hs⟩ := exists_halt_of_multiStep_none M c n hn
        exact ⟨m, by omega, e, he, hs⟩
      · rw [hn, Option.bind_some] at h
        exact ⟨n, by omega, d, hn, h⟩

end generic

/-! ## The machines -/

abbrev MA := BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target_tm
abbrev MB := BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.target_tm
abbrev MS := BusyBeaver.Lead1.ASharp.target_tm

abbrev C6 := Cfg (Fin 2) (Fin 6)
abbrev C7 := Cfg (Fin 2) (Fin 7)

/-- Forget the added state `G` of A♯ (it behaves as `B` does on 0). -/
def σ (q : Fin 7) : Fin 6 := if h : q.val < 6 then ⟨q.val, h⟩ else 1

def π (c : C7) : C6 := ⟨c.q.map σ, c.tape⟩

theorem step_sim (c : C7) (hc : ¬ (c.q = some 6 ∧ c.tape.head = 1)) :
    step MA (π c) = (step MS c).map π := by
  rcases c with ⟨_ | q, ⟨h, L, R⟩⟩
  · rfl
  · fin_cases q <;> fin_cases h <;> simp_all [step, π, σ, MA, MS,
      BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target_tm,
      BusyBeaver.Lead1.ASharp.target_tm]

theorem init_sim : π (init [] : C7) = (init [] : C6) := rfl

theorem run_sim : ∀ n (c : C7), multiStep MS (init []) n = some c →
    multiStep MA (init []) n = some (π c)
  | 0, c, h => by
      rw [multiStep_zero, Option.some.injEq] at h
      subst h
      rfl
  | n + 1, c, h => by
      rw [multiStep_succ'] at h
      rcases hn : multiStep MS (init []) n with _ | d
      · rw [hn] at h; nomatch h
      · rw [hn, Option.bind_some] at h
        have hd : ¬ (d.q = some 6 ∧ d.tape.head = 1) := by
          rintro ⟨hq, hh⟩
          rcases d with ⟨q, ⟨a, L, R⟩⟩
          simp only at hq hh
          subst hq hh
          simp [step, MS, BusyBeaver.Lead1.ASharp.target_tm] at h
        rw [multiStep_succ', run_sim n d hn, Option.bind_some, step_sim d hd, h]
        rfl

/-- Machine A never reads F0 with a 1 to its right. -/
theorem A_F0_right_zero (n : ℕ) (c : C6) (hrun : multiStep MA (init []) n = some c)
    (hq : c.q = some 5) (hh : c.tape.head = 0) : c.tape.right.head = 0 := by
  rcases hS : multiStep MS (init []) n with _ | cs
  · -- A♯ stopped before time n: it halted in state F, so A halted there too
    obtain ⟨m, hm, e, he, hstop⟩ := exists_halt_of_multiStep_none MS _ n hS
    have heF := BusyBeaver.Lead1.ASharp.halt_only_F m e he (by simp [hstop])
    have hAm := run_sim m e he
    have hAstop : step MA (π e) = none := by
      rcases e with ⟨q, ⟨a, L, R⟩⟩
      simp only at heF
      subst heF
      fin_cases a
      · simp [step, MS, BusyBeaver.Lead1.ASharp.target_tm] at hstop
      · rfl
    have := multiStep_eq_none_of_isNone hAm (by simp [hAstop]) (d := n - m) (by omega)
    rw [show m + (n - m) = n by omega, hrun] at this
    nomatch this
  · have hA := run_sim n cs hS
    rw [hrun, Option.some.injEq] at hA
    subst hA
    rcases cs with ⟨q, ⟨a, L, R⟩⟩
    simp only [π] at hq hh ⊢
    subst hh
    have hq5 : q = some 5 := by
      rcases q with _ | q
      · simp at hq
      · fin_cases q <;> simp_all [σ]
    subst hq5
    -- one more A♯ step lands in state G reading R.head; G1 would halt outside F
    by_contra hR
    have hR1 : R.head = 1 := by
      have : R.head ≠ 0 := hR
      revert this; generalize R.head = x; fin_cases x <;> simp
    have h1 : multiStep MS (init []) (n + 1) =
        some ⟨some 6, ⟨R.head, L.cons 0, R.tail⟩⟩ := by
      rw [multiStep_succ', hS, Option.bind_some]
      simp [step, MS, BusyBeaver.Lead1.ASharp.target_tm, Tape.write, Tape.move]
    have h2 := BusyBeaver.Lead1.ASharp.halt_only_F (n + 1) _ h1
      (by simp [step, hR1, BusyBeaver.Lead1.ASharp.target_tm])
    exact absurd (Option.some.inj h2 : (6 : Fin 7) = 5) (by decide)

/-! ## B agrees with A away from F0, and catches up three steps after an F0 read -/

theorem step_B_eq_A (c : C6) (hc : ¬ (c.q = some 5 ∧ c.tape.head = 0)) :
    step MB c = step MA c := by
  rcases c with ⟨_ | q, ⟨h, L, R⟩⟩
  · rfl
  · fin_cases q <;> fin_cases h <;> simp_all [step, MA, MB,
      BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target_tm,
      BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.target_tm]

/-- The configuration both machines reach three steps after F reads 0 with a 0 to its right. -/
def jump (L R : ListBlank (Fin 2)) : C6 :=
  ⟨some 0, (⟨(1 : Fin 2), L, R.tail.cons 1⟩ : Tape (Fin 2)).move Dir.left⟩

theorem A_jump (L R : ListBlank (Fin 2)) (hR : R.head = 0) :
    multiStep MA ⟨some 5, ⟨0, L, R⟩⟩ 3 = some (jump L R) := by
  simp [multiStep_succ, step, hR, MA, jump,
    BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target_tm, Tape.write, Tape.move]

theorem B_jump (L R : ListBlank (Fin 2)) (hR : R.head = 0) :
    multiStep MB ⟨some 5, ⟨0, L, R⟩⟩ 3 = some (jump L R) := by
  simp [multiStep_succ, step, hR, MB, jump,
    BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.target_tm, Tape.write, Tape.move]

theorem jump_live (L R : ListBlank (Fin 2)) : (step MA (jump L R)).isSome := by
  simp only [jump, Tape.move]
  generalize L.head = x
  fin_cases x <;> simp [step, MA,
    BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target_tm]

/-! ## The macro step and the theorem -/

/-- Configurations that machine A reaches and does not halt at. -/
def V (c : C6) : Prop := (∃ n, multiStep MA (init []) n = some c) ∧ (step MA c).isSome

open Classical in
/-- Jump over each F0 read; otherwise one step, or `none` when that step lands on a halt. -/
noncomputable def macroStep (c : C6) : Option C6 :=
  if c.q = some 5 ∧ c.tape.head = 0 then multiStep MA c 3
  else match step MA c with
    | some d => if (step MA d).isNone then none else some d
    | none => none

theorem halting_same (d : C6) (hd : (step MA d).isNone) : (step MB d).isNone := by
  by_cases h : d.q = some 5 ∧ d.tape.head = 0
  · rcases d with ⟨q, ⟨a, L, R⟩⟩
    simp only at h
    obtain ⟨rfl, rfl⟩ := h
    simp [step, MA, BusyBeaver.M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBHHH.target_tm] at hd
  · rw [step_B_eq_A d h]; exact hd

theorem macro_sound (M : Machine (Fin 2) (Fin 6)) (hM : M = MA ∨ M = MB) :
    (∀ s s', V s → macroStep s = some s' → V s' ∧ ReachesPlus M s s') ∧
    (∀ s, V s → macroStep s = none → ∃ c, ReachesPlus M s c ∧ (step M c).isNone) := by
  constructor
  · rintro s s' ⟨⟨n, hn⟩, hlive⟩ hf
    unfold macroStep at hf
    split_ifs at hf with hF
    · rcases s with ⟨q, ⟨a, L, R⟩⟩
      simp only at hF
      obtain ⟨rfl, rfl⟩ := hF
      have hR := A_F0_right_zero n _ hn rfl rfl
      simp only at hR
      rw [A_jump L R hR, Option.some.injEq] at hf
      subst hf
      refine ⟨⟨⟨n + 3, multiStep_trans hn (A_jump L R hR)⟩, jump_live L R⟩, 3, by omega, ?_⟩
      rcases hM with rfl | rfl
      · exact A_jump L R hR
      · exact B_jump L R hR
    · rcases hd : step MA s with _ | d
      · rw [hd] at hf; nomatch hf
      · rw [hd] at hf
        simp only at hf
        split_ifs at hf with hdn
        rw [Option.some.injEq] at hf
        subst hf
        refine ⟨⟨⟨n + 1, multiStep_trans hn (by simpa using hd)⟩, Option.ne_none_iff_isSome.mp (by simpa using hdn)⟩, 1, by omega, ?_⟩
        rcases hM with rfl | rfl
        · simpa using hd
        · rw [multiStep_one, step_B_eq_A s hF]; exact hd
  · rintro s ⟨⟨n, hn⟩, hlive⟩ hf
    unfold macroStep at hf
    split_ifs at hf with hF
    · rcases s with ⟨q, ⟨a, L, R⟩⟩
      simp only at hF
      obtain ⟨rfl, rfl⟩ := hF
      have hR := A_F0_right_zero n _ hn rfl rfl
      simp only at hR
      rw [A_jump L R hR] at hf
      nomatch hf
    · rcases hd : step MA s with _ | d
      · simp [hd] at hlive
      · rw [hd] at hf
        simp only at hf
        split_ifs at hf with hdn
        refine ⟨d, ⟨1, by omega, ?_⟩, ?_⟩
        · rcases hM with rfl | rfl
          · simpa using hd
          · rw [multiStep_one, step_B_eq_A s hF]; exact hd
        · rcases hM with rfl | rfl
          · exact hdn
          · exact halting_same d hdn

/-- The configuration after the first step (the same for both machines). -/
def s₀ : C6 := ⟨some 1, (Tape.mk₁ ([] : List (Fin 2)) |>.write 1).move Dir.right⟩

theorem start_A : ReachesPlus MA (init []) s₀ := ⟨1, by omega, rfl⟩
theorem start_B : ReachesPlus MB (init []) s₀ := ⟨1, by omega, rfl⟩
theorem start_V : V s₀ := ⟨⟨1, rfl⟩, rfl⟩

/-- **`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` halts iff
`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` halts.** -/
theorem halts_together : IsHalt MA ↔ IsHalt MB := by
  obtain ⟨hsA, hnA⟩ := macro_sound MA (Or.inl rfl)
  obtain ⟨hsB, hnB⟩ := macro_sound MB (Or.inr rfl)
  rw [isHalt_iff_orbit_none MA V id macroStep s₀ hsA hnA start_V start_A,
    isHalt_iff_orbit_none MB V id macroStep s₀ hsB hnB start_V start_B]

end BusyBeaver.Lead1
