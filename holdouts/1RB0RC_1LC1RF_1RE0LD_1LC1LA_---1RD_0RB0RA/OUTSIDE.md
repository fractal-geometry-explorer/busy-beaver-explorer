# What others know about 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RC_1LC1RF_1RE0LD_1LC1LA_HHH1RD_0RB0RA/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^176.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`
> with ZERO dependency on `PriorGuarded` or `set_option`:
> - **2 nullary control modes (`StackMode`, `2 ≤ 6`):** `mCL` (`q = 2`), `mFR` (`q = 5`),
>   eliminating 4 raw TM states (witness `q_elim = 1`).
> - **Zero cushions (`modePfxL = []`, `modePfxR = []`).**
> - **Dense word-stack alphabet (`3 ≤ 5`):** `R0 = [0]`, `R1 = [1]`, `R01 = [0, 1]` (designated).
> - **Nowhere-dense word-stack alphabet (`2 ≤ 5`, `NoFactor [0, 0, 1]`):** `L1 = [1]`, `L10 = [1, 0]` (designated).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** purely local window/head/tail invariants.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
sweep_C_triples
    ∀ (q : ℕ) (R L : zB), multiStep target_tm ((([111] ^ q) +> L) <{{2}} R) (5 * q) = some (L <{{2}} (([100] ^ q) +> R))
ms_mCL_10
    (R L : zB) : multiStep target_tm ((1 >> 0 >> L) <{{2}} R) 2 = some (L <{{2}} (1 >> 0 >> R))
ms_mCL_110
    (R L : zB) : multiStep target_tm ((1 >> 1 >> 0 >> L) <{{2}} R) 4 = some ((1 >> 1 >> L) {{5}}> (0 >> R)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 0 >> L) <{{2}} R) 4 Dir.right
ms_mCL_1110
    (R L : zB) : multiStep target_tm ((1 >> 1 >> 1 >> 0 >> L) <{{2}} R) 8 = some ((1 >> 1 >> L) <{{2}} (1 >> 0 >> R))
ms_mCL_nil_10
    (R : zB) : multiStep target_tm (default <{{2}} (1 >> 0 >> R)) 3 = some ((1 >> 1 >> default) <{{2}} (1 >> R))
ms_mCL_nil_10_to_mFR
    (R : zB) : multiStep target_tm (default <{{2}} (1 >> 0 >> R)) 7 = some ((1 >> 1 >> 0 >> default) {{5}}> (0 >> 1 >> R)) ∧ GLCFinalStepDir target_tm (default <{{2}} (1 >> 0 >> R)) 7 Dir.right
ms_mCL_nil_11
    (R : zB) : multiStep target_tm (default <{{2}} (1 >> 1 >> R)) 6 = some ((1 >> 0 >> default) <{{2}} (1 >> 0 >> R))
ms_mCL_nil_11_8
    (R : zB) : multiStep target_tm (default <{{2}} (1 >> 1 >> R)) 8 = some (default <{{2}} (1 >> 0 >> 1 >> 0 >> R))
ms_mFR_000
    (R L : zB) : multiStep target_tm (L {{5}}> (0 >> 0 >> 0 >> R)) 5 = some ((1 >> 1 >> L) <{{2}} (1 >> R)) ∧ GLCFinalStepDir target_tm (L {{5}}> (0 >> 0 >> 0 >> R)) 5 Dir.left
ms_mFR_001
    (R L : zB) : multiStep target_tm (L {{5}}> (0 >> 0 >> 1 >> R)) 8 = some ((1 >> L) <{{2}} (1 >> 0 >> R)) ∧ GLCFinalStepDir target_tm (L {{5}}> (0 >> 0 >> 1 >> R)) 8 Dir.left
ms_mFR_01
    (R L : zB) : multiStep target_tm (L {{5}}> (0 >> 1 >> R)) 2 = some ((1 >> 0 >> L) {{5}}> R)
ms_mFR_100
    (R L : zB) : multiStep target_tm (L {{5}}> (1 >> 0 >> 0 >> R)) 3 = some ((1 >> 0 >> L) <{{2}} (1 >> R)) ∧ GLCFinalStepDir target_tm (L {{5}}> (1 >> 0 >> 0 >> R)) 3 Dir.left
ms_mFR_101
    (R L : zB) : multiStep target_tm (L {{5}}> (1 >> 0 >> 1 >> R)) 3 = some ((1 >> 1 >> 0 >> L) {{5}}> R)
ms_mFR_1100_halt
    (R L : zB) : multiStep target_tm (L {{5}}> (1 >> 1 >> 0 >> 0 >> R)) 3 = some ((1 >> 0 >> 0 >> L) {{4}}> (0 >> R))
ms_mFR_111
    (R L : zB) : multiStep target_tm (L {{5}}> (1 >> 1 >> 1 >> R)) 7 = some ((1 >> 1 >> L) <{{2}} (1 >> R)) ∧ GLCFinalStepDir target_tm (L {{5}}> (1 >> 1 >> 1 >> R)) 7 Dir.left
ms_mFR_11010
    (R L : zB) : multiStep target_tm (L {{5}}> (1 >> 1 >> 0 >> 1 >> 0 >> R)) 9 = some ((1 >> 1 >> 0 >> L) {{5}}> (0 >> 1 >> R))
ms_mFR_11011
    (R L : zB) : multiStep target_tm (L {{5}}> (1 >> 1 >> 0 >> 1 >> 1 >> R)) 13 = some ((1 >> 1 >> L) <{{2}} (1 >> 1 >> 0 >> R)) ∧ GLCFinalStepDir target_tm (L {{5}}> (1 >> 1 >> 0 >> 1 >> 1 >> R)) 13 Dir.left
ms_mCL_nil_100000
    (R : zB) : multiStep target_tm (default <{{2}} (1 >> 0 >> 0 >> 0 >> 0 >> 0 >> R)) 27 = some ((1 >> 0 >> default) <{{2}} (1 >> 0 >> 0 >> 1 >> 0 >> 1 >> 0 >> R))
step_mCL_nil
    (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : validR R = true) (hstep : stepMacro ⟨.mCL, [], R⟩ = some s') : validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mCL, [], R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mCL, [], R⟩) k_step = some (evalListCounterCfg s')
step_mFR
    (R : List (TokR × ℕ)) (L : List (TokL × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : validR R = true) (hstep : stepMacro ⟨.mFR, L, R⟩ = some s') : validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mFR, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mFR, L, R⟩) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hstep : sys.stepMacro s = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hnone : sys.stepMacro s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone = true
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
sweep_main_10
    (k : ℕ) (D N : tape) : (((([10] ^ k) +> N) <{{2}} D)) [target_tm]⊢^{2 * k} (N <{{2}} (([10] ^ k) +> D))
sweep_main_111
    (k : ℕ) (D N : tape) : (((([111] ^ k) +> N) <{{2}} D)) [target_tm]⊢^{5 * k} (N <{{2}} (([100] ^ k) +> D))
sweep_main_11_10s
    (k : ℕ) (D N : tape) : ((1 >> 1 >> (([10] ^ k) +> N)) <{{2}} D) [target_tm]⊢^{8 * k} ((1 >> 1 >> N) <{{2}} (([10] ^ k) +> D))
sweep_alt_01
    (k : ℕ) (D N : tape) : (N {{5}}> (([01] ^ k) +> D)) [target_tm]⊢^{2 * k} (((([10] ^ k) +> N) {{5}}> D))
tm_main_nil_1
    ((blank <{{2}} (1 >> blank)) [target_tm]⊢^{3} ((1 >> 1 >> blank) <{{2}} (1 >> blank)))
tm_main_nil_1_01_0
    (D : tape) : ((blank <{{2}} (1 >> 0 >> 1 >> D)) [target_tm]⊢^{7} ((1 >> 1 >> blank) {{5}}> (0 >> 1 >> 1 >> D)))
tm_main_nil_1_01_k
    (D : tape) : ((blank <{{2}} (1 >> 0 >> 1 >> 0 >> 1 >> D)) [target_tm]⊢^{12} ((1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 1 >> blank) {{5}}> D))
tm_main_nil_1_0
    (D : tape) : ((blank <{{2}} (1 >> 0 >> D)) [target_tm]⊢^{7} ((1 >> 1 >> blank) {{5}}> (0 >> 1 >> D)))
tm_main_nil_1_0_ge4
    (D : tape) : ((blank <{{2}} (1 >> 0 >> 0 >> 0 >> 0 >> 0 >> D)) [target_tm]⊢^{27} ((1 >> blank) <{{2}} (1 >> 0 >> 0 >> 1 >> 0 >> 1 >> 0 >> D)))
tm_main_nil_11_empty
    ((blank <{{2}} (1 >> 1 >> blank)) [target_tm]⊢^{8} (blank <{{2}} (1 >> 0 >> 1 >> blank)))
tm_main_nil_11_rest
    (D : tape) : ((blank <{{2}} (1 >> 1 >> D)) [target_tm]⊢^{6} ((1 >> blank) <{{2}} (1 >> 0 >> D)))
tm_main_nil_1_2
    (D : tape) : ((blank <{{2}} (1 >> 1 >> 1 >> D)) [target_tm]⊢^{8} (blank <{{2}} (1 >> 0 >> 1 >> 0 >> 1 >> D)))
tm_main_R1_rem1
    (D N : tape) : (((1 >> 1 >> 0 >> N) <{{2}} D) [target_tm]⊢^{4} ((1 >> 1 >> N) {{5}}> (0 >> D)))
tm_alt_nil
    (N : tape) : ((N {{5}}> blank) [target_tm]⊢^{5} ((1 >> 1 >> N) <{{2}} (1 >> blank)))
tm_alt_D0_0
    (D N : tape) : ((N {{5}}> (0 >> 0 >> 1 >> D)) [target_tm]⊢^{8} ((1 >> N) <{{2}} (1 >> 0 >> D)))
tm_alt_D0_1
    (D N : tape) : ((N {{5}}> (0 >> 0 >> 0 >> 1 >> D)) [target_tm]⊢^{5} ((1 >> 1 >> N) <{{2}} (1 >> 1 >> D)))
tm_alt_D0_2
    (D N : tape) : ((N {{5}}> (0 >> 0 >> 0 >> D)) [target_tm]⊢^{5} ((1 >> 1 >> N) <{{2}} (1 >> D)))
tm_alt_D1_0_nil
    (N : tape) : ((N {{5}}> (1 >> blank)) [target_tm]⊢^{3} ((1 >> 0 >> N) <{{2}} (1 >> blank)))
tm_alt_D1_0_D0_0
    (D N : tape) : ((N {{5}}> (1 >> 0 >> 0 >> 1 >> D)) [target_tm]⊢^{3} ((1 >> 0 >> N) <{{2}} (1 >> 1 >> D)))
tm_alt_D1_0_D0_1
    (D N : tape) : ((N {{5}}> (1 >> 0 >> 0 >> D)) [target_tm]⊢^{3} ((1 >> 0 >> N) <{{2}} (1 >> D)))
tm_alt_D1_0_D01
    (D N : tape) : ((N {{5}}> (1 >> 0 >> 1 >> D)) [target_tm]⊢^{3} ((1 >> 1 >> 0 >> N) {{5}}> D))
tm_alt_D1_1_01_nil
    (N : tape) : ((N {{5}}> (1 >> 1 >> 0 >> 1 >> blank)) [target_tm]⊢^{9} ((1 >> 1 >> 0 >> N) {{5}}> (0 >> 1 >> blank)))
tm_alt_D1_1_01_D1
    (D N : tape) : ((N {{5}}> (1 >> 1 >> 0 >> 1 >> 1 >> D)) [target_tm]⊢^{13} ((1 >> 1 >> N) <{{2}} (1 >> 1 >> 0 >> D)))
tm_alt_D1_1_01_D0_0
    (D N : tape) : ((N {{5}}> (1 >> 1 >> 0 >> 1 >> 0 >> D)) [target_tm]⊢^{9} ((1 >> 1 >> 0 >> N) {{5}}> (0 >> 1 >> D)))
tm_alt_D1_1_01_D0_3
    (D N : tape) : ((N {{5}}> (1 >> 1 >> 0 >> 1 >> 0 >> 0 >> 0 >> 0 >> D)) [target_tm]⊢^{16} ((1 >> 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> N) <{{2}} (1 >> D)))
tm_alt_D1_1_01_1
    (D N : tape) : ((N {{5}}> (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> D)) [target_tm]⊢^{11} ((1 >> 0 >> 1 >> 1 >> 0 >> N) {{5}}> (1 >> D)))
tm_alt_D1_1_01_ge2
    (D N : tape) : ((N {{5}}> (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> D)) [target_tm]⊢^{14} ((1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 1 >> 0 >> N) {{5}}> D))
tm_alt_D1_ge2
    (D N : tape) : ((N {{5}}> (1 >> 1 >> 1 >> D)) [target_tm]⊢^{7} ((1 >> 1 >> N) <{{2}} (1 >> D)))
tm_halt_1100
    (D N : tape) : ∃ c_h, ((N {{5}}> (1 >> 1 >> 0 >> 0 >> D)) [target_tm]⊢^{3} c_h) ∧ step target_tm c_h = none
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ n_h c_h, n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧ (step target_tm c_h).isNone = true
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0` | 1 | 1 of 1 cells wrong, 1,071,267 times | `guarded_list_counter_halt_sound` |
| `F> 1 1 0 0` | 3 | 1 of 3 cells wrong, once; always the cell 1 to the right | `guarded_list_counter_halt_sound` |
| `0 0 0 C> 0 1 1 1 1 1 0 0` | 23 | 3 of 10 cells wrong, 188,371 times | `guarded_list_counter_halt_sound` |
| `0 0 F> 1 1 1 1 0 0 1 1 0 0` | 33 | 4 of 11 cells wrong, once | `guarded_list_counter_halt_sound` |
| `0 1 1 1 F> 1 1 1 1 1 1 0 0` | 37 | 4 of 11 cells wrong, 28 times | `guarded_list_counter_halt_sound` |
| `0 0 0 0 C> 0 1 1 1 1 1 1 1 1 1 0 0` | 65 | 5 of 15 cells wrong, 20 times | `guarded_list_counter_halt_sound` |
| `0 0 0 0 0 0 F> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0` | 195 | 10 of 23 cells wrong, once | `guarded_list_counter_halt_sound` |
| `000000001 F> 11111111111111100` | 286 | 10 of 25 cells wrong, 7 times | `guarded_list_counter_halt_sound` |

5 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Exact macro machine proved in Rocq for all sizes. A halt needs one rare event that real runs avoid. No invariant yet.
- Tracker: simulated to: 1.5e79 steps

## Used here

- DeepMind's map ran here for 704,643,071 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^26,605 steps (trusted).
