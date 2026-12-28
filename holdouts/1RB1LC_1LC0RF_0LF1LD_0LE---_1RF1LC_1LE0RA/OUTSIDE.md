# What others know about 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LC0RF_0LF1LD_0LEHHH_1RF1LC_1LE0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LC_1LC0RF_0LF1LD_0LEHHH_1RF1LC_1LE0RA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^29,793 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mBR [0] []
step_mBR_nil
    (L : List ℕ) : (evalSegCfg .mBR L []) [target_tm]⊢⁺ evalSegCfg .mCL L [0]
step_mBR_0
    (L R : List ℕ) : (evalSegCfg .mBR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mFR (0 :: L) (bumpR R)
step_mBR_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mBR L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mFR (push0L L) (m :: R)
step_mFR_nil
    (L : List ℕ) : (evalSegCfg .mFR L []) [target_tm]⊢⁺ evalSegCfg .mEL1 L [0]
step_mFR_0
    (L R : List ℕ) : (evalSegCfg .mFR L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: push0L L) R
step_mFR_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mFR L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (push0L L) (m :: R)
step_mBR_1
    (L R : List ℕ) : (evalSegCfg .mBR L (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: push0L (push0L L)) R
stepBR_sound
    (L R : List ℕ) : (evalSegCfg .mBR L R) [target_tm]⊢⁺ evalCfg (stepBR L R)
step_mCL_nil
    (R : List ℕ) : (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mEL1 [] (0 :: R)
step_mCL_0_nil
    (R : List ℕ) : (evalSegCfg .mCL [0] R) [target_tm]⊢⁺ evalSegCfg .mEL0 [] (bumpR R)
step_mCL_0_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL (0 :: (k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL0 (k :: L) (bumpR R)
step_mCL_1
    (L R : List ℕ) : (evalSegCfg .mCL (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (0 :: push0L L) R
step_mCL_succ2
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mCL ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL1 (k :: L) (0 :: R)
step_mEL0_nil
    (R : List ℕ) : (evalSegCfg .mEL0 [] R) [target_tm]⊢⁺ evalSegCfg .mEL1 [0] (bumpR R)
step_mEL0_0
    (L R : List ℕ) : (evalSegCfg .mEL0 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (0 :: R)
step_mEL0_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mEL0 ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mEL1 (0 :: k :: L) (bumpR R)
step_mEL1_nil
    (R : List ℕ) : (evalSegCfg .mEL1 [] R) [target_tm]⊢⁺ evalSegCfg .mFR [0] R
step_mEL1_0
    (L R : List ℕ) : (evalSegCfg .mEL1 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL L (bumpR R)
step_mEL1_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mEL1 ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mFR (0 :: k :: L) R
step_mCL_0_0_halts
    (L R : List ℕ) : ∃ cfg_h, ((evalSegCfg .mCL (0 :: 0 :: L) R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_step_sound
    (m : SegMode) (L R : List ℕ) (m' : SegMode) (L' R' : List ℕ) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 C> 1` | 1 | 1 of 1 cells wrong, 18,634 times | `step_mCL_0_0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_RegularPairs.v, line 192](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_RegularPairs.v#L192): `guarded:  c0 -[tm]->* (B,(l,0,r)) -> exists t,r=[0]*>t`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m39](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m39) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 3/2 Bell whose phases spawn nested counters.
- Tracker: simulated to: 1.3e79 steps

## Used here

- DeepMind's step map ran here for 4,547,477,504 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 62,914,559 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^100,000,000 steps (native).
