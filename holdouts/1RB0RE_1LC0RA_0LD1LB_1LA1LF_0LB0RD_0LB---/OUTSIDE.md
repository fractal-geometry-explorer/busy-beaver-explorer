# What others know about 1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LBHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^33.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
finish_B1
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some ((1 >> l) <{{1}} r)) : multiStep target_tm c (kp + 1) = some ((0 >> l) {{0}}> r) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.right
finish_F0
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some ((0 >> l) <{{5}} r)) : multiStep target_tm c (kp + 1) = some (l <{{1}} (0 >> r)) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.left
finish_E0
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some (l {{4}}> (0 >> r))) : multiStep target_tm c (kp + 1) = some (l <{{1}} (0 >> r)) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.left
finish_C1
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some ((1 >> l) <{{2}} r)) : multiStep target_tm c (kp + 1) = some (l <{{1}} (1 >> r)) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.left
step_mAR_R01
    (d : ℕ) (l r : tape) : multiStep target_tm (l {{0}}> (([01] ^ (d + 1)) +> r)) (2 * (d + 1)) = some ((([01] ^ (d + 1)) +> l) {{0}}> r)
step_mBL_L01
    (d : ℕ) (l r : tape) : multiStep target_tm (((([01] ^ (d + 1)) +> l)) <{{1}} r) (2 * (d + 1)) = some (l <{{1}} ((([1] ^ (2 * d + 2)) +> r)))
step_mAR_nil
    (l : tape) : multiStep target_tm (l {{0}}> default) 3 = some (l <{{1}} (1 >> 1 >> default)) ∧ GLCFinalStepDir target_tm (l {{0}}> default) 3 Dir.left
step_mAR_1_0
    (l r : tape) (h0 : r.head = 0) : multiStep target_tm (l {{0}}> (1 >> r)) 2 = some ((0 >> l) <{{1}} r) ∧ GLCFinalStepDir target_tm (l {{0}}> (1 >> r)) 2 Dir.left
step_mAR_11_nil
    (l : tape) : multiStep target_tm (l {{0}}> (1 >> 1 >> default)) 5 = some ((0 >> 1 >> 0 >> l) {{0}}> default)
step_mAR_11_01
    (l r : tape) : multiStep target_tm (l {{0}}> (1 >> 1 >> 0 >> 1 >> r)) 5 = some ((0 >> 1 >> 0 >> l) {{0}}> (1 >> r))
step_mAR_11_0101
    (l r : tape) : multiStep target_tm (l {{0}}> (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> r)) 11 = some (l <{{1}} (0 >> 1 >> 0 >> 1 >> 0 >> 1 >> r)) ∧ GLCFinalStepDir target_tm (l {{0}}> (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> r)) 11 Dir.left
step_mAR_111
    (l r : tape) : multiStep target_tm (l {{0}}> (1 >> 1 >> 1 >> r)) 4 = some ((0 >> l) <{{1}} (0 >> 1 >> r)) ∧ GLCFinalStepDir target_tm (l {{0}}> (1 >> 1 >> 1 >> r)) 4 Dir.left
step_mAR_1pow7_nil
    (r : tape) : multiStep target_tm (blank {{0}}> (1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> r)) 17 = some ((0 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> default) <{{1}} (0 >> 1 >> 1 >> r)) ∧ GLCFinalStepDir target_tm (blank {{0}}> (1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> r)) 17 Dir.left
step_mBL_nil
    (r : tape) : multiStep target_tm (blank <{{1}} r) 5 = some ((0 >> 1 >> default) {{0}}> (0 >> 1 >> r)) ∧ GLCFinalStepDir target_tm (blank <{{1}} r) 5 Dir.right
step_mBL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{1}} r) 1 = some ((0 >> l) {{0}}> r) ∧ GLCFinalStepDir target_tm ((1 >> l) <{{1}} r) 1 Dir.right
step_mBL_0010
    (l r : tape) : multiStep target_tm ((0 >> 0 >> 1 >> 0 >> l) <{{1}} r) 4 = some (l <{{1}} (0 >> 1 >> 0 >> 1 >> r))
step_mBL_00101
    (l r : tape) : multiStep target_tm ((0 >> 0 >> 1 >> 0 >> 1 >> l) <{{1}} r) 5 = some ((0 >> l) {{0}}> (0 >> 1 >> 0 >> 1 >> r)) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> 1 >> 0 >> 1 >> l) <{{1}} r) 5 Dir.right
step_mBL_0011_halt
    (l r : tape) : ∃ cfg_h, multiStep target_tm ((0 >> 0 >> 1 >> 1 >> l) <{{1}} r) 3 = some cfg_h ∧ (step target_tm cfg_h).isNone
step_mBL_0001
    (l r : tape) : multiStep target_tm ((0 >> 0 >> 0 >> 1 >> l) <{{1}} r) 8 = some ((0 >> 1 >> 0 >> l) {{0}}> (1 >> r)) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> 0 >> 1 >> l) <{{1}} r) 8 Dir.right
step_mBL_0000
    (l r : tape) : multiStep target_tm ((0 >> 0 >> 0 >> 0 >> l) <{{1}} r) 5 = some ((0 >> 1 >> l) {{0}}> (0 >> 1 >> r)) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> 0 >> 0 >> l) <{{1}} r) 5 Dir.right
guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hh : sys.stepMacro s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
local_step_mAR_R01
    (d : ℕ) (l r : tape) : multiStep target_tm (l {{0}}> (([01] ^ (d + 1)) +> r)) (2 * (d + 1)) = some (((([01] ^ (d + 1)) +> l)) {{0}}> r)
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 0 B> 0` | 3 | 1 of 3 cells wrong, 23,673,164 times | `step_mBL_0011_halt` |
| `00000000000000000000000 B> 0110101011111000000000000000000` | 1305 | 4 of 53 cells wrong, once | `guarded_list_counter_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 7590](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7590): proved to halt together with `1LB1LF_1RC0RE_1LD0RB_0LA1LC_0LC0RA_0LC---`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/groups607](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/groups607)

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Newer tracker: An exact binary counter of drifting atoms on a period-8 background. Overflows rebuild the far end.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 486,539,263 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.3 steps (trusted).
- DeepMind states a deeper reach (10^33.3).
