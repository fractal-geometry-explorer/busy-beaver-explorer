import RoundFast
import Starts
import RoundStarts

/-!
# Long runs of the four holdouts of this table

The program `far` of `RoundFast.lean` does the first 97 rounds from each of the four first round words (`Round.lean`,
`RoundStarts.lean`), evaluated by `native_decide` with compiled code loaded (`check_big.sh`):

| holdout | no halt in the first | theorem |
|---|---|---|
| 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- | 10^3,842,000 steps | `still_running` |
| 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- | 10^2,906,000 steps | `startB_still_running` |
| 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- | 10^3,104,600 steps | `startC_still_running` |
| 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB--- | 10^3,616,500 steps | `startE_still_running` |

The step counts are lower bounds: only the largest count of the last round is used, one step per call.
-/

namespace H130046

open TM

set_option exponentiation.threshold 4000000

/-- `r` rounds from `u` are done, and a count of the last one has at least the size of 10^N. -/
def farOK (r : Nat) (u : List Tok) (N : Nat) : Bool :=
  match far 10 r u 0 with
  | some M => decide (10 ^ N ≤ 1 <<< M)
  | none => false

theorem farOK_sound {q : St} {m : Nat} {u : List Tok} (h0 : steps m (blankCfg q) = some (rcfg (cellsW u)))
    {r N : Nat} (hr : r ≠ 0) (h : farOK r u N = true) : ∃ n c, 10 ^ N ≤ n ∧ steps n (blankCfg q) = some c := by
  unfold farOK at h
  split at h
  next M hM =>
    obtain ⟨n, c, hn, e⟩ := far_sound 10 r u 0 M hr hM
    rw [decide_eq_true_eq, Nat.one_shiftLeft] at h
    exact ⟨m + n, c, by omega, steps_seq trans h0 e⟩
  next => cases h

/-- Two machines that move in step run together. -/
theorem steps_map {Q Q' : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (δ' : Q' → Bool → Option (Bool × Dir × Q'))
    (f : Cfg Q → Cfg Q') (h : ∀ c, TM.step δ' (f c) = (TM.step δ c).map f) (n : Nat) (c d : Cfg Q)
    (e : TM.steps δ n c = some d) : TM.steps δ' n (f c) = some (f d) := by
  induction n generalizing c with
  | zero => simp only [TM.steps, Option.some.injEq] at e ⊢; rw [e]
  | succ n ih =>
    simp only [TM.steps] at e ⊢
    rw [h c]
    cases hc : TM.step δ c with
    | none => rw [hc] at e; cases e
    | some c' => rw [hc] at e; exact ih c' e

theorem mirror_blank {Q Q' : Type} (f : Q → Q') (q : Q) : mirrorCfg f (blankCfg q) = blankCfg (f q) := by
  show (⟨tail blank, cons false blank, f q⟩ : Cfg Q') = ⟨blank, blank, f q⟩
  rw [cons_false_blank]; rfl

theorem farA : farOK 97 [.V, .K, .Q] 3842000 = true := by native_decide
theorem farB : farOK 97 [.K, .Q] 2906000 = true := by native_decide
theorem farC : farOK 97 [.K, .V, .Q] 3104600 = true := by native_decide
theorem farE : farOK 97 [.V, .Q, .Q] 3616500 = true := by native_decide

/-- **1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- makes at least 10^3,842,000 steps from blank tape.** -/
theorem still_running : ∃ n c, 10 ^ 3842000 ≤ n ∧ steps n (blankCfg .A) = some c :=
  farOK_sound blank_to_round0 (by decide) farA

/-- **1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB--- makes at least 10^2,906,000 steps from blank tape.** -/
theorem startB_still_running : ∃ n c, 10 ^ 2906000 ≤ n ∧ TM.steps startB n (blankCfg .A) = some c := by
  obtain ⟨n, c, hn, e⟩ := farOK_sound roundB (by decide) farB
  exact ⟨n, _, hn, steps_map trans startB (renameCfg toStartB) (step_renameCfg trans startB toStartB startB_table) n _ _ e⟩

/-- **1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- makes at least 10^3,104,600 steps from blank tape.** -/
theorem startC_still_running : ∃ n c, 10 ^ 3104600 ≤ n ∧ TM.steps startC n (blankCfg .A) = some c := by
  obtain ⟨n, c, hn, e⟩ := farOK_sound roundC (by decide) farC
  have h := steps_map trans startC (mirrorCfg toStartC) (step_mirrorCfg trans startC toStartC startC_table) n _ _ e
  rw [mirror_blank] at h
  exact ⟨n, _, hn, h⟩

/-- **1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB--- makes at least 10^3,616,500 steps from blank tape.** -/
theorem startE_still_running : ∃ n c, 10 ^ 3616500 ≤ n ∧ TM.steps startE n (blankCfg .A) = some c := by
  obtain ⟨n, c, hn, e⟩ := farOK_sound roundE (by decide) farE
  have h := steps_map trans startE (mirrorCfg toStartE) (step_mirrorCfg trans startE toStartE startE_table) n _ _ e
  rw [mirror_blank] at h
  exact ⟨n, _, hn, h⟩

end H130046
