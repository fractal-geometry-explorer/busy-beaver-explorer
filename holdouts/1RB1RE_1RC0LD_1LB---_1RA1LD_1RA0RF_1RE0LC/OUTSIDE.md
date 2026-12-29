# What others know about 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, by BGGBacioiuC, pull request 166, merged into its BB6 branch): nonhalting. File: `verify/SuffixReturn.v`. Not compiled here; our own Coq proof is in `coq/`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1RC0LD_1LBHHH_1RA1LD_1RA0RF_1RE0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg (.mBR, [], [0])
step_mAR_nil
    (R : List ℕ) : (evalSegCfg .mAR [] R) [target_tm]⊢⁺ evalSegCfg .mBR [] (bumpR R)
step_mAR_0
    (L R : List ℕ) : (evalSegCfg .mAR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mER L (bumpR R)
step_mAR_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mAR ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBR (k :: L) (bumpR R)
step_mBR_nil
    (R : List ℕ) : (evalSegCfg .mBR [] R) [target_tm]⊢⁺ evalSegCfg .mBL [0] (bumpR R)
step_mBR_0
    (L R : List ℕ) : (evalSegCfg .mBR (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mDL (push0L L) R
step_mBR_succ2
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mBR ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mBL (0 :: k :: L) (bumpR R)
step_mER_nil
    (R : List ℕ) : (evalSegCfg .mER [] R) [target_tm]⊢⁺ evalSegCfg .mAR [] (bumpR R)
step_mER_0
    (L R : List ℕ) : (evalSegCfg .mER (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mFR0 L R
step_mER_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mER ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mAR (k :: L) (bumpR R)
step_mFR0_nil
    (R : List ℕ) : (evalSegCfg .mFR0 [] R) [target_tm]⊢⁺ evalSegCfg .mER [] (0 :: R)
step_mFR0_0
    (L R : List ℕ) : (evalSegCfg .mFR0 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mBL (0 :: push0L L) R
step_mFR0_succ
    (k : ℕ) (L R : List ℕ) : (evalSegCfg .mFR0 ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mER (k :: L) (0 :: R)
step_mBL_nil_nil
    (evalSegCfg .mBL [] []) [target_tm]⊢⁺ evalSegCfg .mBL [0] [0]
step_mBL_succ_nil
    (k : ℕ) (L : List ℕ) : (evalSegCfg .mBL ((k + 1) :: L) []) [target_tm]⊢⁺ evalSegCfg .mBL (0 :: k :: L) [0]
step_mBL_0
    (L R : List ℕ) : (evalSegCfg .mBL L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (push0L L) (bumpR R)
step_mBL_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mBL L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (push0L L) (m :: R)
step_mDL_nil
    (L : List ℕ) : (evalSegCfg .mDL L []) [target_tm]⊢⁺ evalSegCfg .mAR L [0]
step_mDL_0
    (L R : List ℕ) : (evalSegCfg .mDL L (0 :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: L) (bumpR R)
step_mDL_succ
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mDL L ((m + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mDL (0 :: L) (m :: R)
step_mDL_run
    (m : ℕ) (L R : List ℕ) : (evalSegCfg .mDL L (m :: R)) [target_tm]⊢⁺ evalSegCfg .mAR (0 :: prependZeros m L) (bumpR R)
step_mBR_1_halts
    (L R : List ℕ) : ∃ cfg_h, ((evalSegCfg .mBR (1 :: L) R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_mBL_0_nil_halts
    (L : List ℕ) : ∃ cfg_h, ((evalSegCfg .mBL (0 :: L) []) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
step_sweepER
    (L : List TokL) (R : List ℕ) : (evalCfg (.mER, L, R)) [target_tm]⊢⁺ evalCfg (sweepER L R)
segmented_step_sound
    (s s' : SegState) (h : stepMacro s = some s') : (evalCfg s) [target_tm]⊢⁺ evalCfg s'
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1` | 1 | 1 of 1 cells wrong, 64,454 times | `step_mBR_1_halts`, `step_mBL_0_nil_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Two global events": does not touch the missing piece. The shape is the last step before the halt. The two missing facts are about growth over the whole run.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Tracker: simulated to: 1.0e16 steps

## Used here

- DeepMind's map ran here for 335,544,319 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^16.2 steps (trusted).
