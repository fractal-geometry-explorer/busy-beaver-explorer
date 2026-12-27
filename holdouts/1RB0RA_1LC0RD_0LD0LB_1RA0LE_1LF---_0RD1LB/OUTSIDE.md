# What others know about 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LFHHH_0RD1LB/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^11.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 3 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
raw_AR_0
    (l r : tape) : multiStep target_tm (l {{0}}> (0 >> r)) 1 = some ((1 >> l) {{1}}> r)
raw_AR_1
    (l r : tape) : multiStep target_tm (l {{0}}> (1 >> r)) 1 = some ((0 >> l) {{0}}> r)
raw_BR_0
    (l r : tape) : multiStep target_tm (l {{1}}> (0 >> r)) 1 = some (l <{{2}} (1 >> r))
raw_BR_1
    (l r : tape) : multiStep target_tm (l {{1}}> (1 >> r)) 1 = some ((0 >> l) {{3}}> r)
raw_DR_0
    (l r : tape) : multiStep target_tm (l {{3}}> (0 >> r)) 1 = some ((1 >> l) {{0}}> r)
raw_DR_1
    (l r : tape) : multiStep target_tm (l {{3}}> (1 >> r)) 1 = some (l <{{4}} (0 >> r))
raw_BL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{1}} r) 1 = some (l <{{2}} (1 >> r))
raw_BL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{1}} r) 1 = some ((0 >> l) {{3}}> r)
raw_CL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{2}} r) 1 = some (l <{{3}} (0 >> r))
raw_CL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{2}} r) 1 = some (l <{{1}} (0 >> r))
raw_DL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{3}} r) 1 = some ((1 >> l) {{0}}> r)
raw_DL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{3}} r) 1 = some (l <{{4}} (0 >> r))
raw_EL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{4}} r) 1 = some (l <{{5}} (1 >> r))
raw_FL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{5}} r) 1 = some ((0 >> l) {{3}}> r)
raw_FL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{5}} r) 1 = some (l <{{1}} (1 >> r))
sweep_mAR_1
    (n : ℕ) : ∀ (l r : tape), multiStep target_tm (l {{0}}> ([1] ^ n +> r)) n = some (([0] ^ n +> l) {{0}}> r)
raw_AR_01
    (l r : tape) : multiStep target_tm (l {{0}}> (0 >> (1 >> r))) 2 = some ((0 >> (1 >> l)) {{3}}> r)
raw_DR_01
    (l r : tape) : multiStep target_tm (l {{3}}> (0 >> (1 >> r))) 2 = some ((0 >> (1 >> l)) {{0}}> r)
sweep_mAR_01_even
    (q : ℕ) : ∀ (l r : tape), multiStep target_tm (l {{0}}> ([01] ^ (2 * q) +> r)) (4 * q) = some (([01] ^ (2 * q) +> l) {{0}}> r)
sweep_mAR_01_odd
    (q : ℕ) (l r : tape) : multiStep target_tm (l {{0}}> ([01] ^ (2 * q + 1) +> r)) (4 * q + 2) = some (([01] ^ (2 * q + 1) +> l) {{3}}> r)
sweep_mDR_01_even
    (q : ℕ) : ∀ (l r : tape), multiStep target_tm (l {{3}}> ([01] ^ (2 * q) +> r)) (4 * q) = some (([01] ^ (2 * q) +> l) {{3}}> r)
sweep_mDR_01_odd
    (q : ℕ) (l r : tape) : multiStep target_tm (l {{3}}> ([01] ^ (2 * q + 1) +> r)) (4 * q + 2) = some (([01] ^ (2 * q + 1) +> l) {{0}}> r)
sweep_mBL_01
    (n : ℕ) : ∀ (l r : tape), multiStep target_tm (([01] ^ n +> l) <{{1}} r) (2 * n) = some (l <{{1}} ([01] ^ n +> r))
step_sound_mAR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hL : validCanonL L = true) (hR : validCanonR R = true) (hacc : dfaIsAcc (dfaRunL (modeDfaInit .mAR (headBits2R R)) L) = true) (hs : stepMacro ⟨.mAR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k, multiStep target_tm (evalListCounterCfg ⟨.mAR, L, R⟩) k = some (evalListCounterCfg s') ∧ StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mAR, L, R⟩ s' k
step_sound_mDR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hL : validCanonL L = true) (hR : validCanonR R = true) (hacc : dfaIsAcc (dfaRunL (modeDfaInit .mDR (headBits2R R)) L) = true) (hs : stepMacro ⟨.mDR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k, multiStep target_tm (evalListCounterCfg ⟨.mDR, L, R⟩) k = some (evalListCounterCfg s') ∧ StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mDR, L, R⟩ s' k
step_sound_mBL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hL : validCanonL L = true) (hR : validCanonR R = true) (hacc : dfaIsAcc (dfaRunL (modeDfaInit .mBL (headBits2R R)) L) = true) (hs : stepMacro ⟨.mBL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k, multiStep target_tm (evalListCounterCfg ⟨.mBL, L, R⟩) k = some (evalListCounterCfg s') ∧ StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mBL, L, R⟩ s' k
step_sound_mCL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hL : validCanonL L = true) (hR : validCanonR R = true) (hacc : dfaIsAcc (dfaRunL (modeDfaInit .mCL (headBits2R R)) L) = true) (hs : stepMacro ⟨.mCL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k, multiStep target_tm (evalListCounterCfg ⟨.mCL, L, R⟩) k = some (evalListCounterCfg s') ∧ StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mCL, L, R⟩ s' k
step_sound_mEL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hL : validCanonL L = true) (hR : validCanonR R = true) (hacc : dfaIsAcc (dfaRunL (modeDfaInit .mEL (headBits2R R)) L) = true) (hs : stepMacro ⟨.mEL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k, multiStep target_tm (evalListCounterCfg ⟨.mEL, L, R⟩) k = some (evalListCounterCfg s') ∧ StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mEL, L, R⟩ s' k
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone = true
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (s_fam n) = true ∧ ∃ s' k_fam, sys.stepMacro (s_fam n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨ (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R))
local_step_mBL_L01
    (d : ℕ) (L R : tape) : multiStep target_tm (([01] ^ (d + 1) +> L) <{{1}} R) (2 * (d + 1)) = some (L <{{1}} ([01] ^ (d + 1) +> R))
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1` | 0 | never in this state on this cell | `guarded_list_counter_halt_sound` |
| `1 1 0 B> 0` | 3 | 1 of 3 cells wrong, 115,588 times | `guarded_list_counter_halt_sound` |
| `0 0 B> 0 0 0 0 0 0` | 20 | 1 of 7 cells wrong, 298 times | `guarded_list_counter_halt_sound` |
| `0 0 B> 0 0 0 0 0 1 1` | 22 | 2 of 8 cells wrong, 6,819 times | `guarded_list_counter_halt_sound` |
| `0 0 0 0 D> 0 0 0 0 0 1 0 1 0 0 0 0 0` | 67 | 3 of 16 cells wrong, once | `guarded_list_counter_halt_sound` |
| `11011111101010100010100 B> 01000000` | 193 | 5 of 30 cells wrong, once | `guarded_list_counter_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- Against our open condition "The head never meets the dangerous block in the bouncing phase": already in our reduction. The shape is the halting word our reduction already ends in. It gives no reason why the run avoids it.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8001](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8001): proved to halt together with `1LB0LA_1RC0LD_0RD0RB_1LA0RE_1RF---_1LF1RB`

## Wiki and community tracker

- Tracker class: Structural counter + chaotic edge.
- Newer tracker: A structural counter with a chaotic edge. The stream-language proof used on similar machines does not carry over.
- Tracker: simulated to: 1.6e16 steps

## Used here

- DeepMind's map ran here for 587,202,559 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^16.0 steps (trusted).
