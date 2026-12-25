# What others know about 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^44.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> ### Dead State `4`, `dfaR ≠ 0` Anchoring, `mEL`/`mCL` Empty-Right Exclusion & `IsTrulyNowhereDenseFamily` (`GLC-3`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 3 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
accDir_multiStep_ex
    ∀ k (sd : Bool) (c c' : Cfg (Fin 2) (Fin 6)), accDir sd c = true → multiStep target_tm c k = some c' → ∃ sd', accDir sd' c' = true
sweep_F_O_ms
    (q : ℕ) (l r : tape) : multiStep target_tm (rep1 (2 * q) l <{{5}} r) (2 * q) = some (l <{{5}} rep01 q r)
guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
step_halt
    (s : GLCState ListCounterMode TokL TokR) (hv : validState s = true) (hnone : stepMacro s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
entry701
    multiStep target_tm (init []) 1 = some (evalListCounterCfg startCfg)
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (s_fam n) = true ∧ ∃ s' k_fam, sys.stepMacro (s_fam n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨ (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R))
local_step_mEL_W
    (d : ℕ) (L R : tape) : multiStep target_tm (([011] ^ (d + 1) +> L) <{{4}} R) (3 * (d + 1)) = some (L <{{4}} ([011] ^ (d + 1) +> R))
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `F> 0` | 0 | never in this state on this cell | `step_halt` |
| `0 1 1 1 F> 1` | 4 | 1 of 4 cells wrong, 17,997 times | `step_halt` |
| `0 1 1 1 1 1 1 1 F> 1` | 8 | 1 of 8 cells wrong, 5 times; always the cell 3 to the left | `step_halt` |
| `0 1 1 1 1 1 1 1 1 1 1 1 F> 1` | 12 | 2 of 12 cells wrong, once | `step_halt` |
| `010 B> 1111100001111111111000000000000` | 485 | 6 of 33 cells wrong, 13 times | `step_halt` |
| `0111111111000 B> 11111011011011011000000000000000000000000000` | 1309 | 6 of 56 cells wrong, 37 times | `step_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- Against our open condition "Base-5 wall counters: two mergers close together": end of a case we reduce to. Their shapes are the last sweep over a solid wall. No halts-iff onto the merger condition is proved here, and the shapes do not give one: they say nothing about how two mergers make such a wall.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 23400](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L23400): proved to halt together with `1RB1LD_1RC0LF_1LA0RA_0RC0LE_1LA0LC_---1LB`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 620,756,991 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^996.8 steps (trusted).
