# What others know about 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart1.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart6.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart6.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart0.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart2.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart7.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart7.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart5.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart5.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart4.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart4.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart3.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^152.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Provides the locked, strictly isolated `HasOneSidedWordStackReduction` specification and foundational
> lemmas for `m_1rb1rf_1lc0rb_1rd0lc_1le1ra_0rc1lb_hhh1re`:
> - 5 nullary modes (`StackMode`: `rA`, `rB`, `lC`, `rD`, `lE`), distinct TM states `{0, 1, 2, 3, 4}`,
>   eliminating `q_elim = 5 = F`, zero cushions (`modePfxL = []`, `modePfxR = []`).
> - Left nowhere-dense alphabet (`TokL = {LZ=[0], LO=[1], LW=[0,0,1,1,1]}`, all `stride=1, offset=1`,
>   `base=[]`, `tL = .LW`), forbidding `[0, 1, 0]` (`NoFactor [0, 1, 0]`) directly via `winOkL`.
> - Right dense universal alphabet (`TokR = {RZ=[0], RO=[1], RT=[0,0,1]}`, all `stride=1, offset=1`,
>   `base=[]`, `tR = .RT`), uniquely parsing every `ListBlank (Fin 2)` with `winOkR` forbidding
>   `t₁ = t₂` and `(RZ, d ≥ 1) :: RO`, and `tailOkR` forbidding trailing `RZ`.
> - Pure data-driven `guardSpec : OneSidedWordStackGuard StackMode TokL TokR 11` (`dfa := .leftSide`,
>   `topDown := true`, `12` states `≤ 48`) strictly isolated from `stepStack`, `tm676`, and `ListBlank`.
> - Core `ListBlank` / encoding / push-preservation / `evalOneSidedDfa` finite-prefix bridge /
>   4 inductive raw-TM sweeps (`sweep_rB_ones`, `sweep_lC_ones`, `sweep_rB_001`, `sweep_lC_00111`) /
>   `GSFinalStepDir`, `HalfUpdate`, and `UnifiedJBLU` modular helpers.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 8 longer or further statements are only in the file.

```text
init_reaches_tm676
    (init []) [tm676]⊢⁺ evalStackCfg startState
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg startState
tm_rB_00_step
    (L R : tape) : ((0 >> L) {{1}}> (0 >> (0 >> R))) [tm676]⊢^{4} (([111] +> L) {{1}}> R)
tm676_step_one
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : step tm676 c₁ = some c₂) : c₁ [tm676]⊢^{1} c₂
tm676_step_A0
    (L R : tape) : (L {{0}}> (0 >> R)) [tm676]⊢^{1} ((1 >> L) {{1}}> R)
tm676_step_A1
    (L R : tape) : (L {{0}}> (1 >> R)) [tm676]⊢^{1} ((1 >> L) {{5}}> R)
tm676_step_B0
    (L R : tape) : (L {{1}}> (0 >> R)) [tm676]⊢^{1} (L <{{2}} (1 >> R))
tm676_step_B1
    (L R : tape) : (L {{1}}> (1 >> R)) [tm676]⊢^{1} ((0 >> L) {{1}}> R)
tm676_step_B0_left
    (L R : tape) : ((0 >> L) <{{1}} R) [tm676]⊢^{1} (L <{{2}} (1 >> R))
tm676_step_B1_left
    (L R : tape) : ((1 >> L) <{{1}} R) [tm676]⊢^{1} ((0 >> L) {{1}}> R)
tm676_step_C0_left
    (L R : tape) : ((0 >> L) <{{2}} R) [tm676]⊢^{1} ((1 >> L) {{3}}> R)
tm676_step_C1_left
    (L R : tape) : ((1 >> L) <{{2}} R) [tm676]⊢^{1} (L <{{2}} (0 >> R))
tm676_step_C0_right
    (L R : tape) : (L {{2}}> (0 >> R)) [tm676]⊢^{1} ((1 >> L) {{3}}> R)
tm676_step_C1_right
    (L R : tape) : (L {{2}}> (1 >> R)) [tm676]⊢^{1} (L <{{2}} (0 >> R))
tm676_step_D0
    (L R : tape) : (L {{3}}> (0 >> R)) [tm676]⊢^{1} (L <{{4}} (1 >> R))
tm676_step_D1
    (L R : tape) : (L {{3}}> (1 >> R)) [tm676]⊢^{1} ((1 >> L) {{0}}> R)
tm676_step_E0_right
    (L R : tape) : (L {{4}}> (0 >> R)) [tm676]⊢^{1} ((0 >> L) {{2}}> R)
tm676_step_E1_right
    (L R : tape) : (L {{4}}> (1 >> R)) [tm676]⊢^{1} (L <{{1}} (1 >> R))
tm676_step_E1_left
    (L R : tape) : ((1 >> L) <{{4}} R) [tm676]⊢^{1} (L <{{1}} (1 >> R))
tm676_step_F1
    (L R : tape) : (L {{5}}> (1 >> R)) [tm676]⊢^{1} ((1 >> L) {{4}}> R)
sweep_rB_ones
    (k : ℕ) (L R : tape) : (L {{1}}> (([1] ^ k) +> R)) [tm676]⊢^{k} ((([0] ^ k) +> L) {{1}}> R)
sweep_lC_ones
    (k : ℕ) (L R : tape) : ((([1] ^ k) +> L) <{{2}} R) [tm676]⊢^{k} (L <{{2}} (([0] ^ k) +> R))
step_rB_001_one
    (L R : tape) : ((0 >> L) {{1}}> ([001] +> R)) [tm676]⊢^{5} ((0 >> ([111] +> L)) {{1}}> R)
sweep_rB_001
    (k : ℕ) (L R : tape) : ((0 >> L) {{1}}> (([001] ^ k) +> R)) [tm676]⊢^{5 * k} ((0 >> (([1] ^ (3 * k)) +> L)) {{1}}> R)
step_lC_00111_one
    (L R : tape) : (([00111] +> L) <{{2}} (0 >> R)) [tm676]⊢^{7} (L <{{2}} (0 >> ([00111] +> R)))
sweep_lC_00111
    (k : ℕ) (L R : tape) : ((([00111] ^ k) +> L) <{{2}} (0 >> R)) [tm676]⊢^{7 * k} (L <{{2}} (0 >> (([00111] ^ k) +> R)))
tm676_lE_three_steps_p6
    (l r : tape) : ((1 >> 0 >> 0 >> l) <{{4}} r) [tm676]⊢^{3} ((1 >> l) {{3}}> (1 >> 1 >> r))
halt_sound_tm676
    (s : GuardedStackState StackMode TokL TokR) (hs : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [tm676]⊢^{n_h} cfg_h) ∧ (step tm676 cfg_h).isNone
rE_000_steps
    (L0 R0 : tape) : ((L0 {{4}}> (0 >> (0 >> (0 >> R0)))) [tm676]⊢^{4} ((0 >> L0) <{{1}} (1 >> (1 >> R0)))) ∧ ((L0 {{4}}> (0 >> (0 >> (0 >> R0)))) [tm676]⊢^{5} (L0 <{{2}} (1 >> (1 >> (1 >> R0)))))
stepRE_sound_from_rA
    (dL : ℕ) (Lt : List (TokL × ℕ)) (Rt : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvalidL : validL ((.LO, dL + 1) :: Lt)) (hvalidR : validR ((.RO, 1) :: Rt)) (hstep : stepRE (pushLO 2 ((.LO, dL + 1) :: Lt)) Rt = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0 ((.LO, dL + 1) :: Lt) s'.L ((.RO, 1) :: Rt) s'.R n ∧ (true = true → modeIsRight s'.mode = false → GSFinalStepDir tm676 (evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, (.RO, 1) :: Rt⟩) n Dir.left) ∧ ((evalStackCfg ⟨.rA, (.LO, dL + 1) :: Lt, (.RO, 1) :: Rt⟩) [tm676]⊢^{n} evalStackCfg s')
step_rD_RO2_prefix
    (L : List (TokL × ℕ)) (Rt : List (TokR × ℕ)) : (evalStackCfg ⟨.rD, L, (.RO, 2) :: Rt⟩) [tm676]⊢^{3} ((encGuardedHalf specL (pushLO 3 L)) {{4}}> (encGuardedHalf specR Rt))
step_sound_rD_RO2
    (dL : ℕ) (Lt : List (TokL × ℕ)) (Rt : List (TokR × ℕ)) (hL : validL ((.LO, dL) :: Lt)) (hR : validR ((.RO, 2) :: Rt)) (s' : GuardedStackState StackMode TokL TokR) (hstep : stepRE (pushLO 3 ((.LO, dL) :: Lt)) Rt = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0 ((.LO, dL) :: Lt) s'.L ((.RO, 2) :: Rt) s'.R n ∧ (true ≠ modeIsRight s'.mode → GSFinalStepDir tm676 (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, (.RO, 2) :: Rt⟩) n (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧ (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, (.RO, 2) :: Rt⟩) [tm676]⊢^{n} (evalStackCfg s')
step_sound_rD_notRO
    (dL : ℕ) (Lt : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hdL : dL = 0 ∨ 3 ≤ dL) (hL : validL ((.LO, dL) :: Lt)) (hR : validR R) (hdfa : dfaOkProp .rD ((.LO, dL) :: Lt) R) (hnotRO : ∀ d rest, R ≠ (.RO, d) :: rest) (s' : GuardedStackState StackMode TokL TokR) (hstep : stepStack ⟨.rD, (.LO, dL) :: Lt, R⟩ = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 0 0 ((.LO, dL) :: Lt) s'.L R s'.R n ∧ (true ≠ modeIsRight s'.mode → GSFinalStepDir tm676 (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, R⟩) n (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧ (evalStackCfg ⟨.rD, (.LO, dL) :: Lt, R⟩) [tm676]⊢^{n} (evalStackCfg s')
step_sound_rD
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hs : evalOneSidedValid guardSpec ⟨.rD, L, R⟩ = true) (s' : GuardedStackState StackMode TokL TokR) (hstep : stepStack ⟨.rD, L, R⟩ = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight .rD) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL .rD) L) (gsEffCushionLen specR (modePfxR .rD) R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) L s'.L R s'.R n ∧ (modeIsRight .rD ≠ modeIsRight s'.mode → GSFinalStepDir tm676 (evalStackCfg ⟨.rD, L, R⟩) n (if modeIsRight s'.mode then Dir.right else Dir.left)) ∧ (evalStackCfg ⟨.rD, L, R⟩) [tm676]⊢^{n} (evalStackCfg s')
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 0` | 1 | 1 of 1 cells wrong, 1,667,170 times | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |
| `D> 1 1 0` | 2 | 1 of 2 cells wrong, 3,335,342 times | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |
| `0 0 E> 1 0` | 5 | 1 of 3 cells wrong, 5,228 times; always the cell 1 to the right | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |
| `1 1 D> 0 0 1 0` | 9 | 1 of 5 cells wrong, 672,914 times | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |
| `0 E> 0 0 0 0 0 1 1 0` | 13 | 2 of 8 cells wrong, 2,031 times | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |
| `0 0 0 1 1 1 0 0 1 1 1 0 0 D> 0 0 0 0 0 0 0 0 0 0 1 0` | 125 | 2 of 24 cells wrong, once | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |
| `00000011100111001110011100 D> 000000000000010` | 414 | 5 of 40 cells wrong, 7 times | `halt_sound_tm676`, `one_sided_word_stack_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A Long49-style counter behind doublers": does not touch the missing piece. One shape holds 0 1 1 0, the damaged doubler. The missing piece is a lower bound on how often the counter is called.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CTLv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CTLv1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Grows very slowly or stalls.
- Tracker: simulated to: 1.8e13 steps

## Used here

- DeepMind's map ran here for 56,623,103 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.5 steps (trusted).
- DeepMind states a deeper reach (10^152.3).
