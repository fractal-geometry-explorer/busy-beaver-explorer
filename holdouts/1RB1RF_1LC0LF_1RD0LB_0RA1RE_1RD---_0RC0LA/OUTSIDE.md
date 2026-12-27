# What others know about 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^38.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
finish_E1
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some (l {{2}}> (1 >> r))) : multiStep target_tm c (kp + 1) = some (l <{{1}} (0 >> r)) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.left
finish_F0
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some (l {{5}}> (0 >> r))) : multiStep target_tm c (kp + 1) = some ((0 >> l) {{2}}> r) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.right
finish_F0_left
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some ((0 >> l) <{{5}} r)) : multiStep target_tm c (kp + 1) = some ((0 >> l) {{2}}> r) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.right
finish_B1
    {c : Cfg (Fin 2) (Fin 6)} {l r : tape} {kp : ℕ} (hprev : multiStep target_tm c kp = some (l {{3}}> (1 >> r))) : multiStep target_tm c (kp + 1) = some ((1 >> l) {{4}}> r) ∧ GLCFinalStepDir target_tm c (kp + 1) Dir.right
step_mDL_L01
    (d : ℕ) (l r : tape) : multiStep target_tm (((([01] ^ (d + 1)) +> l)) <{{1}} r) (2 * (d + 1)) = some (l <{{1}} ((([01] ^ (d + 1)) +> r)))
step_mAR_R01
    (d : ℕ) (l r : tape) : multiStep target_tm (l {{4}}> (([01] ^ (d + 1)) +> r)) (2 * (d + 1)) = some (((([1] ^ (2 * d + 2)) +> l)) {{4}}> r)
step_mRight_R01
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (d : ℕ) (l r : tape) : multiStep target_tm (l {{q}}> (([01] ^ (d + 1)) +> r)) (2 * (d + 1)) = some (((([1] ^ (2 * d + 2)) +> l)) {{4}}> r)
step_mDL_nil
    (r : tape) : multiStep target_tm (blank <{{1}} r) 3 = some ((1 >> 1 >> default) {{4}}> r) ∧ GLCFinalStepDir target_tm (blank <{{1}} r) 3 Dir.right
step_mDL_1_0
    (l r : tape) (h0 : l.head = 0) : multiStep target_tm ((1 >> l) <{{1}} r) 2 = some (l {{2}}> (0 >> r)) ∧ GLCFinalStepDir target_tm ((1 >> l) <{{1}} r) 2 Dir.right
step_mDL_11_nil
    (r : tape) : multiStep target_tm ((1 >> 1 >> default) <{{1}} r) 5 = some (blank <{{1}} (0 >> 1 >> 0 >> r))
step_mDL_11_01
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> l) <{{1}} r) 5 = some ((1 >> l) <{{1}} (0 >> 1 >> 0 >> r))
step_mDL_11_0101
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> 0 >> 1 >> l) <{{1}} r) 11 = some ((0 >> 1 >> 0 >> 1 >> 0 >> 1 >> l) {{2}}> r) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 0 >> 1 >> 0 >> 1 >> l) <{{1}} r) 11 Dir.right
step_mDL_111
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> l) <{{1}} r) 4 = some ((0 >> 1 >> l) {{2}}> (0 >> r)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> l) <{{1}} r) 4 Dir.right
step_mDL_1pow7_nil
    (l : tape) : multiStep target_tm ((1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> l) <{{1}} default) 17 = some ((0 >> 1 >> 1 >> l) {{2}}> (0 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> default)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> l) <{{1}} default) 17 Dir.right
step_mRight_nil
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l : tape) : multiStep target_tm (l {{q}}> default) 5 = some ((0 >> 1 >> l) <{{1}} (0 >> 1 >> default)) ∧ GLCFinalStepDir target_tm (l {{q}}> default) 5 Dir.left
step_mER_1
    (l r : tape) : multiStep target_tm (l {{2}}> (1 >> r)) 1 = some (l <{{1}} (0 >> r)) ∧ GLCFinalStepDir target_tm (l {{2}}> (1 >> r)) 1 Dir.left
step_mRight_0010
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l r : tape) : multiStep target_tm (l {{q}}> (0 >> 0 >> 1 >> 0 >> r)) 4 = some ((0 >> 1 >> 0 >> 1 >> l) {{2}}> r)
step_mRight_0011
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l r : tape) : multiStep target_tm (l {{q}}> (0 >> 0 >> 1 >> 1 >> r)) 6 = some ((0 >> 1 >> 0 >> 1 >> l) {{2}}> r)
step_mRight_00111
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l r : tape) : multiStep target_tm (l {{q}}> (0 >> 0 >> 1 >> 1 >> 1 >> r)) 7 = some ((0 >> 1 >> 0 >> 1 >> l) <{{1}} (0 >> r)) ∧ GLCFinalStepDir target_tm (l {{q}}> (0 >> 0 >> 1 >> 1 >> 1 >> r)) 7 Dir.left
step_mRight_00101
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l r : tape) : multiStep target_tm (l {{q}}> (0 >> 0 >> 1 >> 0 >> 1 >> r)) 5 = some ((0 >> 1 >> 0 >> 1 >> l) <{{1}} (0 >> r)) ∧ GLCFinalStepDir target_tm (l {{q}}> (0 >> 0 >> 1 >> 0 >> 1 >> r)) 5 Dir.left
step_mRight_0001
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l r : tape) : multiStep target_tm (l {{q}}> (0 >> 0 >> 0 >> 1 >> r)) 8 = some ((1 >> l) <{{1}} (0 >> 1 >> 0 >> r)) ∧ GLCFinalStepDir target_tm (l {{q}}> (0 >> 0 >> 0 >> 1 >> r)) 8 Dir.left
step_mRight_0000
    (q : Fin 6) (hq : q = 4 ∨ q = 2) (l r : tape) : multiStep target_tm (l {{q}}> (0 >> 0 >> 0 >> 0 >> r)) 5 = some ((0 >> 1 >> l) <{{1}} (0 >> 1 >> r)) ∧ GLCFinalStepDir target_tm (l {{q}}> (0 >> 0 >> 0 >> 0 >> r)) 5 Dir.left
stepRight_sound
    (m : ListCounterMode) (isA : Bool) (q : Fin 6) (hm_info : modeIsRight m = true ∧ (q = 4 ∨ q = 2) ∧ (isA = false → q = 2) ∧ (∀ L R, evalListCounterCfg ⟨m, L, R⟩ = (encCounterHalf specL L) {{q}}> (encCounterHalf specR R))) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hvL : validL L = true) (hvR : validR R = true) (hs : stepRight isA L R = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨m, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨m, L, R⟩) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    (s s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hs : sys.stepMacro s = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    (s : GLCState ListCounterMode TokL TokR) (hv : sys.validState s = true) (hh : sys.stepMacro s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
local_step_mDL_L01
    (d : ℕ) (l r : tape) : multiStep target_tm (((([01] ^ (d + 1)) +> l)) <{{1}} r) (2 * (d + 1)) = some (l <{{1}} ((([01] ^ (d + 1)) +> r)))
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1` | 0 | never in this state on this cell | `guarded_list_counter_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- Against our open condition "Every overflow excursion returns to the between-overflow invariant": does not touch the missing piece. The shape is the halting transition itself.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 19920](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L19920): proved to halt together with `1LB0LF_1RC0LA_0RE1RD_1RC---_1RA1RF_0RB0LE`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/groups607](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/groups607)

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Newer tracker: An exact binary counter of drifting atoms on a period-8 background. Overflows rebuild the far end.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 704,643,071 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.3 steps (trusted).
- DeepMind states a deeper reach (10^38.5).
