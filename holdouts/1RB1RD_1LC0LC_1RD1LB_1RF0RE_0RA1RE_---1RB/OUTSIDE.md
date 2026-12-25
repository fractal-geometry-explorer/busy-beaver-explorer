# What others know about 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_HHH1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_HHH1RB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^17.0 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_AR_nil_none
    (evalCfg (.mAR, none, [])) [target_tm]⊢⁺ evalCfg (.mDR, (some ([], 0)), [01])
step_AR_nil_bot
    (b : ℕ) : (evalCfg (.mAR, some ([], b), [])) [target_tm]⊢⁺ evalCfg (.mDR, dropBot b, [00])
step_AB_0
    (O : OddBotStack) (R : List ℕ) : (evalCfg (.mAB, O, 0 :: R)) [target_tm]⊢⁺ evalCfg (.mAB, bump2OddBot O, R)
step_AB_succ
    (O : OddBotStack) (d : ℕ) (R : List ℕ) : (evalCfg (.mAB, O, (d + 1) :: R)) [target_tm]⊢⁺ evalCfg (.mBL, bump2OddBot O, d :: R)
step_AR_0_none
    (R : List ℕ) : (evalCfg (.mAR, none, 0 :: R)) [target_tm]⊢⁺ evalCfg (.mBL, none, R)
step_AR_0_bot0
    (R : List ℕ) : (evalCfg (.mAR, some ([], 0), 0 :: R)) [target_tm]⊢⁺ evalCfg (.mAB, none, bumpRun (bumpRun (bumpRun R)))
step_AR_0_bot_succ
    (b : ℕ) (R : List ℕ) : (evalCfg (.mAR, some ([], b + 1), 0 :: R)) [target_tm]⊢⁺ evalCfg (.mAR, dropBot b, bumpRun (bumpRun (bumpRun (bumpRun R))))
step_AR_1
    (O : OddBotStack) (R : List ℕ) : (evalCfg (.mAR, O, 1 :: R)) [target_tm]⊢⁺ evalCfg (.mAB, push0OddBot O, R)
step_AR_succ2
    (O : OddBotStack) (d : ℕ) (R : List ℕ) : (evalCfg (.mAR, O, (d + 2) :: R)) [target_tm]⊢⁺ evalCfg (.mBL, push0OddBot O, d :: R)
step_BL_none_halts
    (R : List ℕ) : ∃ cfg', ((evalCfg (.mBL, none, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_BL_some
    (p : List ℕ × ℕ) (R : List ℕ) : (evalCfg (.mBL, some p, R)) [target_tm]⊢⁺ evalCfg (.mAR, some p, R)
step_DL_none
    (R : List ℕ) : (evalCfg (.mDL, none, R)) [target_tm]⊢⁺ evalCfg (.mAB, none, (0 :: R))
step_DL_bot0
    (R : List ℕ) : (evalCfg (.mDL, some ([], 0), R)) [target_tm]⊢⁺ evalCfg (.mDB, none, bumpRun R)
step_DL_bot_succ
    (b : ℕ) (R : List ℕ) : (evalCfg (.mDL, some ([], b + 1), R)) [target_tm]⊢⁺ evalCfg (.mDR, dropBot b, bumpRun (bumpRun R))
step_DB_none
    (R : List ℕ) : (evalCfg (.mDB, none, R)) [target_tm]⊢⁺ evalCfg (.mAB, none, (0 :: R))
step_DB_bot0_halts
    (R : List ℕ) : ∃ cfg', ((evalCfg (.mDB, some ([], 0), R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_DB_bot1
    (R : List ℕ) : (evalCfg (.mDB, some ([], 1), R)) [target_tm]⊢⁺ evalCfg (.mDR, (some ([], 0)), 0 :: 1 :: R)
step_DB_bot_succ2
    (b : ℕ) (R : List ℕ) : (evalCfg (.mDB, some ([], b + 2), R)) [target_tm]⊢⁺ evalCfg (.mDR, dropBot b, 0 :: 0 :: R)
step_AB_sweep
    (R : List ℕ) (O : OddBotStack) : (evalCfg (.mAB, O, R)) [target_tm]⊢⁺ evalCfg (sweepAB R O)
segmented_step_sound
    (s s' : SegState) (h : stepMacro s = some s') : (evalCfg s) [target_tm]⊢⁺ evalCfg s'
step_AR_nil_cons0
    (as : List ℕ) (b : ℕ) : (evalCfg (.mAR, some (0 :: as, b), [])) [target_tm]⊢⁺ evalCfg (.mDB, some (as, b), [00])
step_AR_nil_cons_succ
    (a : ℕ) (as : List ℕ) (b : ℕ) : (evalCfg (.mAR, some ((a + 1) :: as, b), [])) [target_tm]⊢⁺ evalCfg (.mDR, some (a :: as, b), [10])
step_AR_0_cons0
    (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mAR, some (0 :: as, b), 0 :: R)) [target_tm]⊢⁺ evalCfg (.mAB, some (as, b), bumpRun (bumpRun (bumpRun R)))
step_AR_0_cons_succ
    (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mAR, some ((a + 1) :: as, b), 0 :: R)) [target_tm]⊢⁺ evalCfg (.mAR, some (a :: as, b), bumpRun (bumpRun (bumpRun (bumpRun R))))
step_DR_cons
    (O : OddBotStack) (d : ℕ) (R : List ℕ) : (evalCfg (.mDR, O, d :: R)) [target_tm]⊢⁺ evalCfg (.mDL, O, d :: R)
step_DL_cons0
    (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDL, some (0 :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mDB, some (as, b), bumpRun R)
step_DL_cons_succ
    (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDL, some ((a + 1) :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mDR, some (a :: as, b), bumpRun (bumpRun R))
step_DL_cons_sweep
    (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDL, some (a :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mDB, some (as, b), sweepOddDL a R)
step_DB_cons0_bot0
    (R : List ℕ) : (evalCfg (.mDB, some (0 :: [], 0), R)) [target_tm]⊢⁺ evalCfg (.mAB, none, 2 :: R)
step_DB_cons0_bot_succ
    (b : ℕ) (R : List ℕ) : (evalCfg (.mDB, some (0 :: [], b + 1), R)) [target_tm]⊢⁺ evalCfg (.mAR, dropBot b, 3 :: R)
step_DB_cons0_cons0
    (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDB, some (0 :: 0 :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mAB, some (as, b), 2 :: R)
step_DB_cons0_cons_succ
    (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDB, some (0 :: (a + 1) :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mAR, some (a :: as, b), 3 :: R)
step_DB_cons1
    (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDB, some (1 :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mDB, some (as, b), 0 :: 0 :: R)
step_DB_cons_succ2
    (a : ℕ) (as : List ℕ) (b : ℕ) (R : List ℕ) : (evalCfg (.mDB, some ((a + 2) :: as, b), R)) [target_tm]⊢⁺ evalCfg (.mDR, some (a :: as, b), 1 :: 0 :: R)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0 0` | 2 | 1 of 2 cells wrong, 5,608 times; always the cell 2 to the right | `step_BL_none_halts` |
| `E> 0 1 0 0` | 3 | 1 of 3 cells wrong, 17,313 times | `step_DB_bot0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A family of five-run tapes. The first level lasts about 2^2800 records.
- Tracker: simulated to: 1.6e17 steps

## Used here

- DeepMind's step map ran here for 4,642,373,632 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 77,594,623 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.9 steps (trusted).
- DeepMind states a deeper reach (10^17.0).
