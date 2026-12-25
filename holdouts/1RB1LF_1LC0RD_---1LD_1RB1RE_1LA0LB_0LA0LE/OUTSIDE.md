# What others know about 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^147.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`
> with ZERO dependency on `PriorGuarded` or `set_option`:
> - **2 nullary control modes (`StackMode`, `2 ≤ 6`):** `mBR` (`q = 1`), `mFL` (`q = 5`),
>   eliminating 4 raw TM states (witness `q_elim = 0`).
> - **Zero cushions (`modePfxL = []`, `modePfxR = []`).**
> - **Dense word-stack alphabet (`3 ≤ 5`):** `L0 = [0]`, `L1 = [1]`, `L01 = [0, 1]` (designated).
> - **Nowhere-dense word-stack alphabet (`2 ≤ 5`, `NoFactor [0, 0, 1]`):** `R1 = [1]`, `R10 = [1, 0]` (designated).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** purely local window/head/tail invariants.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
sweep_B_triples
    ∀ (q : ℕ) (L R : zB), multiStep target_tm (L {{1}}> (([111] ^ q) +> R)) (5 * q) = some ((([100] ^ q) +> L) {{1}}> R)
ms_mBR_10
    (L R : zB) : multiStep target_tm (L {{1}}> (1 >> 0 >> R)) 2 = some ((1 >> 0 >> L) {{1}}> R)
ms_mBR_110
    (L R : zB) : multiStep target_tm (L {{1}}> (1 >> 1 >> 0 >> R)) 4 = some ((0 >> L) <{{5}} (1 >> 1 >> R)) ∧ GLCFinalStepDir target_tm (L {{1}}> (1 >> 1 >> 0 >> R)) 4 Dir.left
ms_mBR_1110
    (L R : zB) : multiStep target_tm (L {{1}}> (1 >> 1 >> 1 >> 0 >> R)) 8 = some ((1 >> 0 >> L) {{1}}> (1 >> 1 >> R))
ms_mBR_nil_10
    (L : zB) : multiStep target_tm ((1 >> 0 >> L) {{1}}> default) 3 = some ((1 >> L) {{1}}> (1 >> 1 >> default))
ms_mBR_nil_10_to_mFL
    (L : zB) : multiStep target_tm ((1 >> 0 >> L) {{1}}> default) 7 = some ((0 >> 1 >> L) <{{5}} (1 >> 1 >> 0 >> default)) ∧ GLCFinalStepDir target_tm ((1 >> 0 >> L) {{1}}> default) 7 Dir.left
ms_mBR_nil_11
    (L : zB) : multiStep target_tm ((1 >> 1 >> L) {{1}}> default) 6 = some ((1 >> 0 >> L) {{1}}> (1 >> 0 >> default))
ms_mBR_nil_11_8
    (L : zB) : multiStep target_tm ((1 >> 1 >> L) {{1}}> default) 8 = some ((1 >> 0 >> 1 >> 0 >> L) {{1}}> default)
ms_mFL_000
    (L R : zB) : multiStep target_tm ((0 >> 0 >> 0 >> L) <{{5}} R) 5 = some ((1 >> L) {{1}}> (1 >> 1 >> R)) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> 0 >> L) <{{5}} R) 5 Dir.right
ms_mFL_001
    (L R : zB) : multiStep target_tm ((0 >> 0 >> 1 >> L) <{{5}} R) 8 = some ((1 >> 0 >> L) {{1}}> (1 >> R)) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> 1 >> L) <{{5}} R) 8 Dir.right
ms_mFL_01
    (L R : zB) : multiStep target_tm ((0 >> 1 >> L) <{{5}} R) 2 = some (L <{{5}} (1 >> 0 >> R))
ms_mFL_100
    (L R : zB) : multiStep target_tm ((1 >> 0 >> 0 >> L) <{{5}} R) 3 = some ((1 >> L) {{1}}> (1 >> 0 >> R)) ∧ GLCFinalStepDir target_tm ((1 >> 0 >> 0 >> L) <{{5}} R) 3 Dir.right
ms_mFL_101
    (L R : zB) : multiStep target_tm ((1 >> 0 >> 1 >> L) <{{5}} R) 3 = some (L <{{5}} (1 >> 1 >> 0 >> R))
ms_mFL_1100_halt
    (L R : zB) : multiStep target_tm ((1 >> 1 >> 0 >> 0 >> L) <{{5}} R) 3 = some ((0 >> L) <{{2}} (1 >> 0 >> 0 >> R))
ms_mFL_111
    (L R : zB) : multiStep target_tm ((1 >> 1 >> 1 >> L) <{{5}} R) 7 = some ((1 >> L) {{1}}> (1 >> 1 >> R)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> L) <{{5}} R) 7 Dir.right
ms_mFL_11010
    (L R : zB) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> 0 >> L) <{{5}} R) 9 = some ((0 >> 1 >> L) <{{5}} (1 >> 1 >> 0 >> R))
ms_mFL_11011
    (L R : zB) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> 1 >> L) <{{5}} R) 13 = some ((1 >> 1 >> 0 >> L) {{1}}> (1 >> 1 >> R)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 0 >> 1 >> 1 >> L) <{{5}} R) 13 Dir.right
ms_mBR_nil_100000
    (L : zB) : multiStep target_tm ((1 >> 0 >> 0 >> 0 >> 0 >> 0 >> L) {{1}}> default) 27 = some ((1 >> 0 >> 0 >> 1 >> 0 >> 1 >> 0 >> L) {{1}}> (1 >> 0 >> default))
step_mBR_nil
    (L : List (TokL × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : validL L = true) (hstep : stepMacro ⟨.mBR, L, []⟩ = some s') : validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mBR, L, []⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mBR, L, []⟩) k_step = some (evalListCounterCfg s')
step_mFL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : validL L = true) (hstep : stepMacro ⟨.mFL, L, R⟩ = some s') : validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mFL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mFL, L, R⟩) k_step = some (evalListCounterCfg s')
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
    (k : ℕ) (D N : tape) : (D {{1}}> (([10] ^ k) +> N)) [target_tm]⊢^{2 * k} (((([10] ^ k) +> D) {{1}}> N))
sweep_main_111
    (k : ℕ) (D N : tape) : (D {{1}}> (([111] ^ k) +> N)) [target_tm]⊢^{5 * k} (((([100] ^ k) +> D) {{1}}> N))
sweep_main_11_10s
    (k : ℕ) (D N : tape) : (D {{1}}> (1 >> 1 >> (([10] ^ k) +> N))) [target_tm]⊢^{8 * k} (((([10] ^ k) +> D) {{1}}> (1 >> 1 >> N)))
sweep_alt_01
    (k : ℕ) (D N : tape) : (((([01] ^ k) +> D) <{{5}} N)) [target_tm]⊢^{2 * k} (D <{{5}} (([10] ^ k) +> N))
tm_main_nil_1
    (((1 >> blank) {{1}}> blank) [target_tm]⊢^{3} ((1 >> blank) {{1}}> (1 >> 1 >> blank)))
tm_main_nil_1_01_0
    (D : tape) : (((1 >> 0 >> 1 >> D) {{1}}> blank) [target_tm]⊢^{7} ((0 >> 1 >> 1 >> D) <{{5}} (1 >> 1 >> blank)))
tm_main_nil_1_01_k
    (D : tape) : (((1 >> 0 >> 1 >> 0 >> 1 >> D) {{1}}> blank) [target_tm]⊢^{12} (D <{{5}} (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 1 >> blank)))
tm_main_nil_1_0
    (D : tape) : (((1 >> 0 >> D) {{1}}> blank) [target_tm]⊢^{7} ((0 >> 1 >> D) <{{5}} (1 >> 1 >> blank)))
tm_main_nil_1_0_ge4
    (D : tape) : (((1 >> 0 >> 0 >> 0 >> 0 >> 0 >> D) {{1}}> blank) [target_tm]⊢^{27} ((1 >> 0 >> 0 >> 1 >> 0 >> 1 >> 0 >> D) {{1}}> (1 >> blank)))
tm_main_nil_11_empty
    (((1 >> 1 >> blank) {{1}}> blank) [target_tm]⊢^{8} ((1 >> 0 >> 1 >> blank) {{1}}> blank))
tm_main_nil_11_rest
    (D : tape) : (((1 >> 1 >> D) {{1}}> blank) [target_tm]⊢^{6} ((1 >> 0 >> D) {{1}}> (1 >> blank)))
tm_main_nil_1_2
    (D : tape) : (((1 >> 1 >> 1 >> D) {{1}}> blank) [target_tm]⊢^{8} ((1 >> 0 >> 1 >> 0 >> 1 >> D) {{1}}> blank))
tm_main_R1_rem1
    (D N : tape) : ((D {{1}}> (1 >> 1 >> 0 >> N)) [target_tm]⊢^{4} ((0 >> D) <{{5}} (1 >> 1 >> N)))
tm_alt_nil
    (N : tape) : ((blank <{{5}} N) [target_tm]⊢^{5} ((1 >> blank) {{1}}> (1 >> 1 >> N)))
tm_alt_D0_0
    (D N : tape) : (((0 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{8} ((1 >> 0 >> D) {{1}}> (1 >> N)))
tm_alt_D0_1
    (D N : tape) : (((0 >> 0 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{5} ((1 >> 1 >> D) {{1}}> (1 >> 1 >> N)))
tm_alt_D0_2
    (D N : tape) : (((0 >> 0 >> 0 >> D) <{{5}} N) [target_tm]⊢^{5} ((1 >> D) {{1}}> (1 >> 1 >> N)))
tm_alt_D1_0_nil
    (N : tape) : (((1 >> blank) <{{5}} N) [target_tm]⊢^{3} ((1 >> blank) {{1}}> (1 >> 0 >> N)))
tm_alt_D1_0_D0_0
    (D N : tape) : (((1 >> 0 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{3} ((1 >> 1 >> D) {{1}}> (1 >> 0 >> N)))
tm_alt_D1_0_D0_1
    (D N : tape) : (((1 >> 0 >> 0 >> D) <{{5}} N) [target_tm]⊢^{3} ((1 >> D) {{1}}> (1 >> 0 >> N)))
tm_alt_D1_0_D01
    (D N : tape) : (((1 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{3} (D <{{5}} (1 >> 1 >> 0 >> N)))
tm_alt_D1_1_01_nil
    (N : tape) : (((1 >> 1 >> 0 >> 1 >> blank) <{{5}} N) [target_tm]⊢^{9} ((0 >> 1 >> blank) <{{5}} (1 >> 1 >> 0 >> N)))
tm_alt_D1_1_01_D1
    (D N : tape) : (((1 >> 1 >> 0 >> 1 >> 1 >> D) <{{5}} N) [target_tm]⊢^{13} ((1 >> 1 >> 0 >> D) {{1}}> (1 >> 1 >> N)))
tm_alt_D1_1_01_D0_0
    (D N : tape) : (((1 >> 1 >> 0 >> 1 >> 0 >> D) <{{5}} N) [target_tm]⊢^{9} ((0 >> 1 >> D) <{{5}} (1 >> 1 >> 0 >> N)))
tm_alt_D1_1_01_D0_3
    (D N : tape) : (((1 >> 1 >> 0 >> 1 >> 0 >> 0 >> 0 >> 0 >> D) <{{5}} N) [target_tm]⊢^{16} ((1 >> D) {{1}}> (1 >> 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> N)))
tm_alt_D1_1_01_1
    (D N : tape) : (((1 >> 1 >> 0 >> 1 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{11} ((1 >> D) <{{5}} (1 >> 0 >> 1 >> 1 >> 0 >> N)))
tm_alt_D1_1_01_ge2
    (D N : tape) : (((1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{14} (D <{{5}} (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 1 >> 0 >> N)))
tm_alt_D1_ge2
    (D N : tape) : (((1 >> 1 >> 1 >> D) <{{5}} N) [target_tm]⊢^{7} ((1 >> D) {{1}}> (1 >> 1 >> N)))
tm_halt_1100
    (D N : tape) : ∃ c_h, (((1 >> 1 >> 0 >> 0 >> D) <{{5}} N) [target_tm]⊢^{3} c_h) ∧ step target_tm c_h = none
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ n_h c_h, n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧ (step target_tm c_h).isNone = true
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 0` | 1 | 1 of 1 cells wrong, 2,762,674 times | `guarded_list_counter_halt_sound` |
| `0 0 1 F> 1` | 3 | 2 of 3 cells wrong, 21,468 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 B> 0 0 0 0` | 23 | 3 of 10 cells wrong, 531,731 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 F> 1 1 1 1 0` | 37 | 4 of 11 cells wrong, 20 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 F> 1 1 1 0 1 1 0` | 41 | 6 of 13 cells wrong, 22 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 F> 1 1 0 1 1 0 0 0 0` | 54 | 4 of 14 cells wrong, 71 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 F> 1 1 1 1 1 0 1 1 0 0 0 0 0 0 0 0` | 143 | 6 of 22 cells wrong, once | `guarded_list_counter_halt_sound` |
| `0011110001111 F> 111101101100000000` | 235 | 9 of 30 cells wrong, 6 times | `guarded_list_counter_halt_sound` |

3 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 6730](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L6730): proved to halt together with `1RB1RD_1LC0RA_---1LA_1LE0LB_1RB1LF_0LE0LD`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Exact macro machine proved in Rocq for all sizes. A halt needs one rare event that real runs avoid. No invariant yet.
- Tracker: simulated to: 1.6e79 steps

## Used here

- DeepMind's map ran here for 704,643,071 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^27,878 steps (trusted).
