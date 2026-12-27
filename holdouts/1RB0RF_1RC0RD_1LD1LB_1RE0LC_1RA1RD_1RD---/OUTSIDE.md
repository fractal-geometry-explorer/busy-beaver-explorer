# What others know about 1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RDHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mDL [1] [(0, 0)]
step_mCL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mDL [] (push1R R)
step_mCL_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (bumpL (bumpL L)) R
step_mCL_1
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mER (bumpL L) ((0, 0) :: R)
step_mCL_succ2
    (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (k :: L) ((0, 0) :: R)
step_mDL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mDL [] R) [target_tm]⊢⁺ evalSegCfg .mER [0] R
step_mDL_0_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mDL [0] R) [target_tm]⊢⁺ evalSegCfg .mCL [] (push0R R)
step_mDL_succ
    (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mDL ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (k :: L) (push0R R)
step_mDR_nil
    (L : List ℕ) : (evalSegCfg .mDR L []) [target_tm]⊢⁺ evalSegCfg .mER (bumpL L) []
step_mDR_0_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mDR L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL L (push0R (push0R R))
step_mDR_0_succ
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mDR L ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL L ((1, o) :: R)
step_mDR_succ
    (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mDR L ((z + 1, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mER (bumpL L) ((z, o) :: R)
step_mER_nil
    (L : List ℕ) : (evalSegCfg .mER L []) [target_tm]⊢⁺ evalSegCfg .mDL (bumpL (bumpL (bumpL L))) [(0, 0)]
step_mER_0_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mDR (bumpL L) (push0R R)
step_mER_0_succ
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDR (bumpL L) ((0, o) :: R)
step_mER_1_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((1, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mDR (0 :: bumpL L) R
step_mER_2_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((2, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mER (0 :: bumpL (bumpL L)) R
step_mER_2_1
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((2, 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: bumpL (bumpL L)) (push0R R)
step_mER_2_succ2
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((2, o + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: bumpL (bumpL L)) ((0, o) :: R)
step_mER_3_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((3, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (bumpL (bumpL (bumpL (bumpL L)))) (push0R R)
step_mER_3_succ
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((3, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL (bumpL (bumpL (bumpL (bumpL L)))) ((0, o) :: R)
step_mER_succ4
    (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mER L ((z + 4, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (bumpL (bumpL (bumpL L))) (push1R ((z, o) :: R))
step_mER_1_succ_halts
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : ∃ cfg_h, ((evalSegCfg .mER L ((1, o + 1) :: R)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
stepER_some_sound
    (L : List ℕ) (R : List (ℕ × ℕ)) (s' : SegState) (h : stepER L R = some s') : (evalSegCfg .mER L R) [target_tm]⊢⁺ evalCfg s'
stepER_none_halts
    (L : List ℕ) (R : List (ℕ × ℕ)) (h : stepER L R = none) : ∃ cfg_h, ((evalSegCfg .mER L R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_step_sound
    (m : SegMode) (L : List ℕ) (R : List (ℕ × ℕ)) (m' : SegMode) (L' : List ℕ) (R' : List (ℕ × ℕ)) (h : stepMacro m L R = some (m', L', R')) : (evalSegCfg m L R) [target_tm]⊢⁺ evalSegCfg m' L' R'
step_mDL_0_cons
    (k' : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mDL (0 :: k' :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (k' :: L) ((0, 0) :: R)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 1 1` | 2 | 1 of 2 cells wrong, 16,551,962 times | `step_mER_1_succ_halts`, `stepER_none_halts` |
| `E> 0 0 1 0 0 1 1` | 6 | 1 of 6 cells wrong, 483,250 times; always the cell 6 to the right | `stepER_none_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The game on two lists never stops": already in our reduction. Their two shapes are the last 2 and 6 steps before the halt, and our game already stops exactly on its bad patterns.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 19710](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L19710): proved to halt together with `1RB1RE_1RC0RF_1RD0RE_1LE1LC_1RA0LD_1RE---`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Exact law proved in Rocq. Parity alone does not exclude the dangerous state, though real runs stay far from it.
- Tracker: simulated to: 8.3e12 steps

## Used here

- DeepMind's step map ran here for 5,063,507,968 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 60,817,407 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.7 steps (trusted).
