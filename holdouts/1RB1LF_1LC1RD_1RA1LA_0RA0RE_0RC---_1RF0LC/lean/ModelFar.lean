import Siblings
import TM.PowSieve

/-!
# The integer model of 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC and its two siblings, run far

`far` iterates the integer model `mstepN` and checks on the way what the reduction asks for (`N ≥ 5`, no `K(0)` away from the
pile).  The steps are not counted: with a block of `N` copies of 110 the tape has a 1 at least `N` cells from the head, which
takes at least `N` steps from blank tape.
-/

namespace H3292

open TM

/-- `K` steps of the model from `(ws, N)`, with all checks, ending at a block of at least `B` copies. -/
def far (B : Nat) : Nat → List It → Nat → Bool
  | 0, _, N => decide (B ≤ N)
  | K + 1, ws, N =>
    if 5 ≤ N then
      match mstepN ws N with
      | none => false
      | some (ws', M) => if okO ws' then if 1 ≤ M then far B K ws' M else false else false
    else false

theorem far_reach {B : Nat} {c : Config} : ∀ (K : Nat) (ws : List It) (N n : Nat), good ws = true →
    steps n c = some (S (wl ws) N) → far B K ws N = true → ∃ n' ws' N', B ≤ N' ∧ steps n' c = some (S (wl ws') N') := by
  intro K
  induction K with
  | zero => intro ws N n _ h hf; exact ⟨n, ws, N, of_decide_eq_true hf, h⟩
  | succ K ih =>
    intro ws N n hg h hf
    simp only [far] at hf
    split at hf
    · rename_i hN
      split at hf
      · cases hf
      · rename_i ws' M e
        split at hf
        · rename_i ho
          split at hf
          · rename_i hM
            obtain ⟨om, orr, hm, -⟩ := mstepN_spec ws ws' N M e
            obtain ⟨m, -, hs⟩ := step_ok1 ws ws' N M (stepRes_complete ws ws' N M hg hN hM e)
            exact ih ws' M (n + m) (mstep_good ws _ ws' om orr hg hm ho) (steps_seq H3292.trans h hs) hf
          · cases hf
        · cases hf
    · cases hf

theorem block_at (X : Tape) : ∀ n : Nat, rep (n + 1) [true, true, false] X (3 * n) = true
  | 0 => rfl
  | n + 1 => block_at X n

/-- **Bounded run**, from the start state `q`. -/
theorem far_ok {B K n : Nat} {q : St} {ws : List It} {N : Nat} (h0 : steps n (blankCfg q) = some (S (wl ws) N))
    (hg : good ws = true) (h : far B K ws N = true) : ∀ t, t ≤ B → ∃ c, steps t (blankCfg q) = some c := by
  obtain ⟨m, ws', N', hB, hm⟩ := far_reach K ws N n hg h0 h
  refine TM.PowSieve.runs_to fun _ => ⟨m, _, ?_, hm⟩
  cases N' with
  | zero => omega
  | succ k =>
    have := TM.PowSieve.time_ge hm (i := 3 * k + 1) (Or.inr (block_at (cons true blank) k))
    omega

/-! ## The three holdouts -/

theorem main_far {K B : Nat} (h : far B K [.o 2] 48 = true) : ∀ t, t ≤ B → ∃ c, steps t init = some c :=
  far_ok (q := .A) (by rw [wl_start]; exact blank_to_start) rfl h

/-- No halt in the first 10^1760 steps, checked by the kernel. -/
theorem no_halt_kernel : ∀ t, t ≤ 10 ^ 1760 → ∃ c, steps t init = some c := main_far (K := 10000) (by decide +kernel)

/-- A map between two machines that commutes with a step carries runs back. -/
theorem runs_map {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} (f : TM.Cfg Q → Config)
    (hf : ∀ c, TM.step trans (f c) = (TM.step δ c).map f) : ∀ (n : Nat) (c : TM.Cfg Q) (d : Config),
    steps n (f c) = some d → ∃ e, TM.steps δ n c = some e := by
  intro n
  induction n with
  | zero => intro c d _; exact ⟨c, rfl⟩
  | succ n ih =>
    intro c d h
    simp only [H3292.steps, TM.steps] at h ⊢
    rw [hf] at h
    cases e1 : TM.step δ c with
    | none => rw [e1] at h; cases h
    | some c' => rw [e1] at h; exact ih c' d h

end H3292

theorem H22465.far {K B : Nat} (h : H3292.far B K [] 51 = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps H22465.trans t (TM.blankCfg .A) = some c := by
  intro t ht
  obtain ⟨c, hc⟩ := H3292.far_ok (q := .B) H3292.fromB_to_start rfl h t ht
  refine H3292.runs_map (TM.mirrorCfg H22465.f) (TM.step_mirrorCfg H22465.trans H3292.trans H22465.f H22465.hδ) t _ c ?_
  rw [show TM.mirrorCfg H22465.f (TM.blankCfg .A) = TM.blankCfg (H22465.f .A) from TM.mirrorCfg_blank H22465.f .A]
  exact hc

theorem H126070.far {K B : Nat} (h : H3292.far B K [] 52 = true) :
    ∀ t, t ≤ B → ∃ c, TM.steps H126070.trans t (TM.blankCfg .A) = some c := by
  intro t ht
  obtain ⟨c, hc⟩ := H3292.far_ok (q := .C) H3292.fromC_to_start rfl h t ht
  exact H3292.runs_map (TM.renameCfg H126070.f) (TM.step_renameCfg H126070.trans H3292.trans H126070.f H126070.hδ) t
    (TM.blankCfg .A) c hc
