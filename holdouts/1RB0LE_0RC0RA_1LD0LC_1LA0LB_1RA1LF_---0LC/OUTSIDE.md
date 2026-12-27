# What others know about 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_HHH0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1,796,808 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mB [] 1 []
step_mAR0_nil
    (L : List ℕ) (b : ℕ) : (evalSegCfg .mAR0 L b []) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) b []
step_mAR0_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAR0 L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mB (push11L L b).1 (push11L L b).2 R
step_mAR0_succ
    (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAR0 L b ((k + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mB (0 :: L) b (k :: R)
step_mB_nil
    (L : List ℕ) (b : ℕ) : (evalSegCfg .mB L b []) [target_tm]⊢⁺ evalSegCfg .mAL L b [00]
step_mB_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mB L b (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR0 L b R
step_mB_1
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mB L b (1 :: R)) [target_tm]⊢⁺ evalSegCfg .mDL L b (0 :: push0R R)
step_mB_succ2
    (k : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mB L b ((k + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mAL L b (0 :: 0 :: k :: R)
step_mCL_nil_0
    (R : List ℕ) : (evalSegCfg .mCL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 (0 :: 0 :: R)
step_mCL_nil_step
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mCL [] b (push0R R)
step_mCL_nil_succ
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mCL [] (b + 1) R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 (0 :: 0 :: push0Iter (b + 1) R)
step_mCL_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mCL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mDL L b (0 :: push0R R)
step_mCL_succ
    (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mCL ((m + 1) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mCL (m :: L) b (push0R (push0R R))
step_mDL_nil_0
    (R : List ℕ) : (evalSegCfg .mDL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 (0 :: R)
step_mDL_nil_1
    (R : List ℕ) : (evalSegCfg .mDL [] 1 R) [target_tm]⊢⁺ evalSegCfg .mAL [] 0 (0 :: 0 :: R)
step_mDL_nil_succ2
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mDL [] (b + 2) R) [target_tm]⊢⁺ evalSegCfg .mAR0 [] b (push0R R)
step_mDL_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mDL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mAL L b (0 :: 0 :: R)
step_mDL_succ
    (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mDL ((m + 1) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mAR0 (m :: L) b (push0R R)
step_mAL_nil_0
    (R : List ℕ) : (evalSegCfg .mAL [] 0 R) [target_tm]⊢⁺ evalSegCfg .mB [] 1 R
step_mAL_nil_1
    (R : List ℕ) : (evalSegCfg .mAL [] 1 R) [target_tm]⊢⁺ evalSegCfg .mB [] 2 R
step_mAL_nil_2_halts
    (R : List ℕ) : ∃ cfg_h, ((evalSegCfg .mAL [] 2 R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mAL_nil_succ3
    (b : ℕ) (R : List ℕ) : (evalSegCfg .mAL [] (b + 3) R) [target_tm]⊢⁺ evalSegCfg .mCL [] b (1 :: push0R R)
step_mAL_0
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAL (0 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mB (push11L L b).1 (push11L L b).2 R
step_mAL_1
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAL (1 :: L) b R) [target_tm]⊢⁺ evalSegCfg .mDL L b (0 :: 1 :: push0R R)
step_mAL_succ2
    (m : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (evalSegCfg .mAL ((m + 2) :: L) b R) [target_tm]⊢⁺ evalSegCfg .mCL (m :: L) b (2 :: push0R R)
segmented_step_sound
    (m : SegMode) (L : List ℕ) (b : ℕ) (R : List ℕ) (m' : SegMode) (L' : List ℕ) (b' : ℕ) (R' : List ℕ) (h : stepMacro m L b R = some (m', L', b', R')) : (evalSegCfg m L b R) [target_tm]⊢⁺ evalSegCfg m' L' b' R'
stepOut_trans
    {cfg₁ cfg₂} (h12 : cfg₁ [target_tm]⊢⁺ cfg₂) (res : ∃ cfg', (cfg₂ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)) : ∃ cfg', (cfg₁ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mAR0_drain
    (L : List ℕ) (b : ℕ) (R : List ℕ) : ∃ cfg', ((evalSegCfg .mAR0 L b R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 A> 1` | 2 | 1 of 2 cells wrong, 18,741,396 times | `step_mAL_nil_2_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/NG_v1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/NG_v1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Tracker note: Possibly tetrational machine
- Newer tracker: A wide shift-overflow bouncer counter.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 150,994,943 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^17.4 steps (native).
- DeepMind states a deeper reach (10^1,796,808).
