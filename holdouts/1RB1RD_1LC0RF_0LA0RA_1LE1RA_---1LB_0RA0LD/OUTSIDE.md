# What others know about 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^60.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
step_A_000
    (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> ([000] +> r)) 7 = some (([11] +> l) <{{2}} ([110] +> r))
step_A_001
    (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> ([001] +> r)) 5 = some (([11111] +> l) {{0}}> r)
step_A_01
    (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> ([01] +> r)) 4 = some ((1 >> l) <{{2}} ([110] +> r))
step_A_11
    (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> ([11] +> r)) 4 = some (([1101] +> l) {{0}}> r)
step_A_10_halt
    (l r : tape) : ∃ cfg_h, multiStep tm323 (([11] +> l) {{0}}> (1 >> 0 >> r)) 3 = some cfg_h ∧ (step tm323 cfg_h).isNone
step_A_RW_one
    (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> ([0011111] +> r)) 13 = some (([11] +> ([0101111] +> l)) {{0}}> r)
step_A_RW
    (d : ℕ) (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> (([0011111] ^ (d + 1)) +> r)) (13 * (d + 1)) = some (([11] +> (([0101111] ^ (d + 1)) +> l)) {{0}}> r)
step_A_R1_sweep
    (k : ℕ) (l r : tape) : multiStep tm323 (([11] +> l) {{0}}> (([11] ^ k) +> r)) (4 * k) = some (([11] +> (([01] ^ k) +> l)) {{0}}> r)
step_C_11
    (l r : tape) : multiStep tm323 (([11] +> l) <{{2}} r) 2 = some (l <{{2}} ([11] +> r))
step_C_L1_sweep
    (k : ℕ) (l r : tape) : multiStep tm323 ((([11] ^ k) +> l) <{{2}} r) (2 * k) = some (l <{{2}} (([11] ^ k) +> r))
step_C_10
    (l r : tape) : multiStep tm323 (([10] +> l) <{{2}} r) 3 = some (([11] +> l) {{0}}> r)
step_A_R0_R1_sweep
    (k : ℕ) (l r : tape) : multiStep tm323 (([11] +> (0 >> l)) {{0}}> (0 >> (([1] ^ k) +> r))) (11 * k) = some (([11] +> (0 >> (([1] ^ k) +> l))) {{0}}> (0 >> r))
step_C_010
    (l r : tape) : multiStep tm323 (([010] +> l) <{{2}} r) 3 = some (l <{{2}} ([001] +> r))
step_C_011
    (l r : tape) : multiStep tm323 (([011] +> l) <{{2}} r) 5 = some (([110] +> l) {{0}}> r)
step_C_001
    (l r : tape) : multiStep tm323 (([001] +> l) <{{2}} r) 5 = some (l <{{2}} ([110] +> r))
step_C_000
    (l r : tape) : multiStep tm323 (([000] +> l) <{{2}} r) 6 = some (([11] +> l) {{0}}> (0 >> r))
step_C_LV_one
    (l r : tape) : multiStep tm323 (([0101111] +> l) <{{2}} r) 7 = some (l <{{2}} ([1111001] +> r))
step_C_LV
    (d : ℕ) (l r : tape) : multiStep tm323 ((([0101111] ^ (d + 1)) +> l) <{{2}} r) (7 * (d + 1)) = some (l <{{2}} ([1111] +> (([0011111] ^ d) +> ([001] +> r))))
step_C_010101
    (l r : tape) : multiStep tm323 (([010101] +> l) <{{2}} r) 11 = some (([111111] +> l) {{0}}> r)
step_C_01_LV
    (l r : tape) : multiStep tm323 (([010101111] +> l) <{{2}} r) 6 = some (([111111] +> l) {{0}}> ([001] +> r))
step_C_010000
    (l r : tape) : multiStep tm323 (([010000] +> l) <{{2}} r) 9 = some (([11] +> l) {{0}}> ([0001] +> r))
step_C_0_LV
    (l r : tape) : multiStep tm323 (([00101111] +> l) <{{2}} r) 10 = some (([11011] +> l) {{0}}> ([110] +> r))
step_C_0_01010101
    (l r : tape) : multiStep tm323 (([001010101] +> l) <{{2}} r) 16 = some (([111111] +> l) {{0}}> ([110] +> r))
step_sound_mAR
    (L : List (TokR × ℕ)) (R : List (TokL × ℕ)) (s' : GLCState ListCounterMode TokR TokL) (hv : validState323 ⟨.mBL, L, R⟩ = true) (hstep : stepMacro323 ⟨.mBL, L, R⟩ = some s') : validState323 s' = true ∧ ∃ k_step, StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323 ⟨.mBL, L, R⟩ s' k_step ∧ multiStep tm323 (eval323 ⟨.mBL, L, R⟩) k_step = some (eval323 s')
step_sound_mCL
    (L : List (TokR × ℕ)) (R : List (TokL × ℕ)) (s' : GLCState ListCounterMode TokR TokL) (hv : validState323 ⟨.mAR, L, R⟩ = true) (hstep : stepMacro323 ⟨.mAR, L, R⟩ = some s') : validState323 s' = true ∧ ∃ k_step, StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323 ⟨.mAR, L, R⟩ s' k_step ∧ multiStep tm323 (eval323 ⟨.mAR, L, R⟩) k_step = some (eval323 s')
glc_step_sound_323
    (s s' : GLCState ListCounterMode TokR TokL) (hv : validState323 s = true) (hstep : stepMacro323 s = some s') : validState323 s' = true ∧ ∃ k_step, StrictCounterProgress tm323 specR specL eval323 modeIsRight323 modePfxL323 modePfxR323 s s' k_step ∧ multiStep tm323 (eval323 s) k_step = some (eval323 s')
glc_halt_sound_323
    (s : GLCState ListCounterMode TokR TokL) (hv : validState323 s = true) (hnone : stepMacro323 s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep tm323 (eval323 s) k_halt = some cfg_h ∧ (step tm323 cfg_h).isNone
ms_succ_target
    (cfg : Cfg (Fin 2) (Fin 6)) (n : ℕ) : multiStep target_tm cfg (n + 1) = (multiStep target_tm cfg n).bind (step target_tm)
mirror_multiStep
    ∀ (k : ℕ) (c c' : Cfg (Fin 2) (Fin 6)), multiStep tm323 c k = some c' → multiStep target_tm (mirrorCfg c) k = some (mirrorCfg c')
guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hstep : sys.stepMacro s = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hnone : sys.stepMacro s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
local_step_mBL_LW
    (d : ℕ) (L R : tape) : multiStep target_tm (([0011111] ^ (d + 1) +> L) <{{1}} ([11] +> R)) (13 * (d + 1)) = some (L <{{1}} ([11] +> ([0101111] ^ (d + 1) +> R)))
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 1 1` | 3 | 1 of 2 cells wrong, 29,958,935 times; always the cell 1 to the left | `step_A_10_halt`, `glc_halt_sound_323` and others |
| `0 1 1 B> 1 1` | 7 | 1 of 4 cells wrong, 29,466,321 times | `glc_halt_sound_323`, `guarded_list_counter_halt_sound` |
| `0 1 1 1 1 B> 1 1` | 11 | 1 of 6 cells wrong, 14,786,498 times | `guarded_list_counter_halt_sound` |
| `0 1 1 1 1 1 1 B> 1 1` | 15 | 1 of 8 cells wrong, 109,276 times | `glc_halt_sound_323`, `guarded_list_counter_halt_sound` |
| `0 1 1 1 1 1 1 1 1 1 1 B> 1 1` | 23 | 1 of 12 cells wrong, 191 times | `guarded_list_counter_halt_sound` |
| `0 1 1 1 1 0 0 0 0 0 1 1 0 1 B> 1 1` | 88 | 3 of 15 cells wrong, 97,996 times | `glc_halt_sound_323` |
| `011111111111111111111111111111111 B> 11` | 67 | 5 of 34 cells wrong, 3 times | `guarded_list_counter_halt_sound` |
| `0001111100111110011111001111100111110011111001 B> 111000000111110000` | 244 | 5 of 63 cells wrong, once | `glc_halt_sound_323` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 603,979,775 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^100.0 steps (native).
