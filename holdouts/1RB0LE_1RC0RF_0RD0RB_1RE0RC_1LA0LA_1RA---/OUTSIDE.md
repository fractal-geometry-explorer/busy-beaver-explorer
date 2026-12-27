# What others know about 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RAHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^632.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
multiStep_succ_decomp
    {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ} (h : multiStep target_tm c (k + 1) = some c') : ∃ cp, multiStep target_tm c k = some cp ∧ step target_tm cp = some c'
raw_mAL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{0}} r) 1 = some ((1 >> l) {{1}}> r)
raw_mAL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{0}} r) 1 = some (l <{{4}} (0 >> r))
raw_mEL_0
    (l r : tape) : multiStep target_tm ((0 >> l) <{{4}} r) 1 = some (l <{{0}} (1 >> r))
raw_mEL_1
    (l r : tape) : multiStep target_tm ((1 >> l) <{{4}} r) 1 = some (l <{{0}} (0 >> r))
raw_mBR_0
    (l r : tape) : multiStep target_tm (l {{1}}> (0 >> r)) 1 = some ((1 >> l) {{2}}> r)
raw_mBR_1
    (l r : tape) : multiStep target_tm (l {{1}}> (1 >> r)) 1 = some ((0 >> l) {{5}}> r)
raw_mCR_0
    (l r : tape) : multiStep target_tm (l {{2}}> (0 >> r)) 1 = some ((0 >> l) {{3}}> r)
raw_mCR_1
    (l r : tape) : multiStep target_tm (l {{2}}> (1 >> r)) 1 = some ((0 >> l) {{1}}> r)
raw_mDR_0
    (l r : tape) : multiStep target_tm (l {{3}}> (0 >> r)) 1 = some ((1 >> l) {{4}}> r)
raw_mDR_1
    (l r : tape) : multiStep target_tm (l {{3}}> (1 >> r)) 1 = some ((0 >> l) {{2}}> r)
raw_mER_0
    (l r : tape) : multiStep target_tm (l {{4}}> (0 >> r)) 1 = some (l <{{0}} (1 >> r))
raw_mER_1
    (l r : tape) : multiStep target_tm (l {{4}}> (1 >> r)) 1 = some (l <{{0}} (0 >> r))
raw_mFR_0
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> r)) 1 = some ((1 >> l) {{0}}> r)
raw_mAR_0
    (l r : tape) : multiStep target_tm (l {{0}}> (0 >> r)) 1 = some ((1 >> l) {{1}}> r)
raw_mAR_1
    (l r : tape) : multiStep target_tm (l {{0}}> (1 >> r)) 1 = some (l <{{4}} (0 >> r))
sweep_mEL_01
    (n : ℕ) : ∀ (l r : tape), multiStep target_tm (([01] ^ n +> l) <{{4}} r) (2 * n) = some (l <{{4}} ([01] ^ n +> r))
sweep_mBR_01
    (n : ℕ) : ∀ (l r : tape), multiStep target_tm (l {{1}}> ([01] ^ n +> r)) (2 * n) = some (([01] ^ n +> l) {{1}}> r)
sweep_mCR_01
    (n : ℕ) : ∀ (l r : tape), multiStep target_tm (l {{2}}> ([01] ^ n +> r)) (2 * n) = some (([0] ^ (2 * n) +> l) {{2}}> r)
sweep_mEL_ones_pair
    (q : ℕ) : ∀ (l r : tape), multiStep target_tm (([1] ^ (2 * q) +> l) <{{4}} r) (2 * q) = some (l <{{4}} ([0] ^ (2 * q) +> r))
sweep_mAL_ones_pair
    (q : ℕ) : ∀ (l r : tape), multiStep target_tm (([1] ^ (2 * q) +> l) <{{0}} r) (2 * q) = some (l <{{0}} ([0] ^ (2 * q) +> r))
sweep_mEL_ones_odd
    (q : ℕ) (l r : tape) : multiStep target_tm (([1] ^ (2 * q + 1) +> l) <{{4}} r) (2 * q + 1) = some (l <{{0}} ([0] ^ (2 * q + 1) +> r))
sweep_mAL_ones_odd
    (q : ℕ) (l r : tape) : multiStep target_tm (([1] ^ (2 * q + 1) +> l) <{{0}} r) (2 * q + 1) = some (l <{{4}} ([0] ^ (2 * q + 1) +> r))
raw_mFR_nil
    (l : tape) : multiStep target_tm (l {{5}}> blank) 2 = some ((1 >> (1 >> l)) {{1}}> default)
raw_mFR_01
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> (1 >> r))) 3 = some (l <{{0}} (0 >> (0 >> r)))
raw_mFR_00
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> (0 >> r))) 2 = some ((1 >> (1 >> l)) {{1}}> r)
raw_mFR_000
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> (0 >> (0 >> r)))) 3 = some ((1 >> (1 >> (1 >> l))) {{2}}> r)
raw_mFR_0000
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> (0 >> (0 >> (0 >> r))))) 4 = some ((0 >> (1 >> (1 >> (1 >> l)))) {{3}}> r)
raw_mFR_000001
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> (0 >> (0 >> (0 >> (0 >> (1 >> r))))))) 6 = some ((1 >> (0 >> (1 >> (1 >> (1 >> l))))) <{{0}} (0 >> r))
raw_mFR_000000
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> (0 >> (0 >> (0 >> (0 >> (0 >> r))))))) 6 = some ((1 >> (0 >> (1 >> (1 >> (1 >> l))))) <{{0}} (1 >> r))
mEL_step_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState ⟨.mEL, L, R⟩ = true) (hs : sys.stepMacro ⟨.mEL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mEL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mEL, L, R⟩) k_step = some (evalListCounterCfg s')
mAL_step_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState ⟨.mAL, L, R⟩ = true) (hs : sys.stepMacro ⟨.mAL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mAL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mAL, L, R⟩) k_step = some (evalListCounterCfg s')
mCR_step_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState ⟨.mCR, L, R⟩ = true) (hs : sys.stepMacro ⟨.mCR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mCR, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mCR, L, R⟩) k_step = some (evalListCounterCfg s')
mBR_step_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState ⟨.mBR, L, R⟩ = true) (hs : sys.stepMacro ⟨.mBR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mBR, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mBR, L, R⟩) k_step = some (evalListCounterCfg s')
mDR_step_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GLCState ListCounterMode TokL TokR) (hv : sys.validState ⟨.mDR, L, R⟩ = true) (hs : sys.stepMacro ⟨.mDR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mDR, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mDR, L, R⟩) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (s_fam n) = true ∧ ∃ s' k_fam, sys.stepMacro (s_fam n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨ (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R))
local_step_mBR_R01
    (d : ℕ) (L R : tape) : multiStep target_tm (L {{1}}> ([01] ^ (d + 1) +> R)) (2 * (d + 1)) = some (([01] ^ (d + 1) +> L) {{1}}> R)
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1` | 1 | 1 of 1 cells wrong, 22,558 times | `guarded_list_counter_halt_sound` |
| `C> 1 1 1` | 2 | 1 of 2 cells wrong, 74,895,557 times | `guarded_list_counter_halt_sound` |
| `D> 1 1 1 1` | 3 | 2 of 3 cells wrong, 24,703 times | `guarded_list_counter_halt_sound` |
| `0 0 0 C> 0 0 0 0 0 1 1` | 30 | 1 of 9 cells wrong, 8 times; always the cell 6 to the right | `guarded_list_counter_halt_sound` |
| `0 0 1 0 1 0 C> 0 0 0 0 1 1 1` | 44 | 4 of 12 cells wrong, 11,148 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 C> 0 0 0 1 0 1 0 1 0 1 1 1 1` | 50 | 3 of 17 cells wrong, 21 times | `guarded_list_counter_halt_sound` |
| `0001000011111111111 C> 00010111` | 169 | 8 of 26 cells wrong, 15 times | `guarded_list_counter_halt_sound` |
| `000000000000000010101000 B> 000000001111` | 233 | 6 of 35 cells wrong, 11 times | `guarded_list_counter_halt_sound` |

3 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m88](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m88) (5 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A Bell with several counters, growing by about 3/2 or by irregular doubling.
- Tracker: simulated to: 1.1e79 steps

## Used here

- DeepMind's map ran here for 771,751,935 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^75,000 steps (trusted).
