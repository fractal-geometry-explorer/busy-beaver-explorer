# What others know about 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^93.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
step_mER_R001
    (d : ℕ) (l r : tape) : multiStep target_tm (l {{4}}> (([001] ^ (d + 1)) +> r)) (3 * (d + 1)) = some ((([001] ^ (d + 1)) +> l) {{4}}> r) ∧ GLCFinalStepDir target_tm (l {{4}}> (([001] ^ (d + 1)) +> r)) (3 * (d + 1)) Dir.right
step_mDL_L001
    (d : ℕ) (l r : tape) : multiStep target_tm (((([001] ^ (d + 1)) +> l) <{{3}} r)) (7 * (d + 1)) = some (l <{{3}} (([001] ^ (d + 1)) +> r)) ∧ GLCFinalStepDir target_tm (((([001] ^ (d + 1)) +> l) <{{3}} r)) (7 * (d + 1)) Dir.left
raw_mDL_01_halt
    (l r : tape) : ∃ cfg_h, multiStep target_tm ((0 >> 1 >> 0 >> l) <{{3}} r) 2 = some cfg_h ∧ (step target_tm cfg_h).isNone
step_mAR_sound
    {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : GLCState ListCounterMode TokL TokR} (hvL : validL L = true) (hvR : validR R = true) (hacc : dfaAccMode .mAR (rKeyR R) (dfaFoldL L) = true) (hstep : stepMacro ⟨.mAR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mAR, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mAR, L, R⟩) k_step = some (evalListCounterCfg s')
step_mBL_sound
    {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : GLCState ListCounterMode TokL TokR} (hvL : validL L = true) (hvR : validR R = true) (hacc : dfaAccMode .mBL (rKeyR R) (dfaFoldL L) = true) (hstep : stepMacro ⟨.mBL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mBL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mBL, L, R⟩) k_step = some (evalListCounterCfg s')
step_mDL_sound
    {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : GLCState ListCounterMode TokL TokR} (hvL : validL L = true) (hvR : validR R = true) (hacc : dfaAccMode .mDL (rKeyR R) (dfaFoldL L) = true) (hstep : stepMacro ⟨.mDL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mDL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mDL, L, R⟩) k_step = some (evalListCounterCfg s')
step_mER_sound
    {L : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : GLCState ListCounterMode TokL TokR} (hvL : validL L = true) (hvR : validR R = true) (hacc : dfaAccMode .mER (rKeyR R) (dfaFoldL L) = true) (hstep : stepMacro ⟨.mER, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mER, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mER, L, R⟩) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
local_step_mER_R001
    (d : ℕ) (L R : tape) : multiStep target_tm (L {{4}}> ([001] ^ (d + 1) +> R)) (3 * (d + 1)) = some (([001] ^ (d + 1) +> L) {{4}}> R)
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 D> 0` | 2 | 1 of 2 cells wrong, 70,901 times | `raw_mDL_01_halt`, `guarded_list_counter_halt_sound` |
| `0 1 1 1 A> 0 0 0 1` | 24 | 2 of 7 cells wrong, 600 times | `guarded_list_counter_halt_sound` |
| `0 1 1 1 A> 0 0 0 0 0` | 28 | 1 of 8 cells wrong, 174 times | `guarded_list_counter_halt_sound` |
| `00000100100100100100 E> 0000000001001001001000000` | 493 | 4 of 44 cells wrong, once | `guarded_list_counter_halt_sound` |
| `0000100 E> 11111001001001100100100100100100100100100110` | 977 | 13 of 50 cells wrong, 31 times | `guarded_list_counter_halt_sound` |
| `0000 D> 0001001110010010010011111111111111100100100100100100100000` | 1175 | 17 of 61 cells wrong, 241 times | `guarded_list_counter_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/FARv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/FARv1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: A doubling transfer in a list of 15 to 20 counters. Another start of this table is proved.
- Tracker: simulated to: 5.8e77 steps

## Used here

- DeepMind's map ran here for 738,197,503 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^611.4 steps (trusted).
