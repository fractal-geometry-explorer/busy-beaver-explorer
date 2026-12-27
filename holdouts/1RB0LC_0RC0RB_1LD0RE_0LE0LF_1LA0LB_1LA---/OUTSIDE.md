# What others know about 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/TransducerReduction/M_1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LAHHH.lean) (main at `b4d84c3`): reduction to a finite transducer on two lists of tokens.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^100.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_transducer_system
    (init []) [target_tm]⊢⁺ evalTransducerCfg .mD [] []
step_mD_nil
    (R : List TokR) : (evalTransducerCfg .mD [] R) [target_tm]⊢⁺ evalTransducerCfg .mD1 [] R
step_mD_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.L2 :: R)
step_mD_Z1_nil
    (R : List TokR) : (evalTransducerCfg .mD [.Z1] R) [target_tm]⊢⁺ evalTransducerCfg .mD [.Z0, .Z2] R
step_mD_Z1_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z1 :: .Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD1 (.Z0 :: .Z0 :: L) R
step_mD_Z1_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z1 :: .Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L2 :: .L2 :: R)
step_mD_Z1_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z1 :: .Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD (.Z0 :: .Z2 :: .Z0 :: L) R
step_mD_Z1_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z1 :: .Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD (.Z0 :: .Z2 :: .Z1 :: L) R
step_mD_Z1_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z1 :: .Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD (.Z0 :: .Z2 :: .Z2 :: L) R
step_mD_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z0 :: L) R
step_mD_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z1 :: L) R
step_mD_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: L) R
step_mD1_nil
    (R : List TokR) : (evalTransducerCfg .mD1 [] R) [target_tm]⊢⁺ evalTransducerCfg .mAR [] R
step_mD1_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z0 :: L) R
step_mD1_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z1 :: L) R
step_mD1_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: L) R
step_mD1_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z3 :: L) R
step_mD1_Z0_singleton
    (R : List TokR) : (evalTransducerCfg .mD1 [.Z0] R) [target_tm]⊢⁺ evalTransducerCfg .mD [.Z0, .Z2] R
step_mD1_Z0_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z0 :: .Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L2 :: .L2 :: R)
step_mD1_Z0_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z0 :: .Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD (.Z0 :: .Z2 :: .Z0 :: L) R
step_mD1_Z0_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z0 :: .Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD (.Z0 :: .Z2 :: .Z1 :: L) R
step_mD1_Z0_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 (.Z0 :: .Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD (.Z0 :: .Z2 :: .Z2 :: L) R
step_mAR_nil
    (R : List TokR) : (evalTransducerCfg .mAR [] R) [target_tm]⊢⁺ evalTransducerCfg .mAL [.Z2] (.L2 :: R)
step_mAR_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mCR L R
step_mAR_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L2 :: .L2 :: R)
step_mAR_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z0 :: L) (.L2 :: R)
step_mAR_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z1 :: L) (.L2 :: R)
step_mAR_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z2 :: L) (.L2 :: R)
step_mCR_nil
    (R : List TokR) : (evalTransducerCfg .mCR [] R) [target_tm]⊢⁺ evalTransducerCfg .mAR [] (.L2 :: R)
step_mCR_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mBR L R
step_mCR_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z0 :: L) (.L2 :: R)
step_mCR_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z1 :: L) (.L2 :: R)
step_mCR_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: L) (.L2 :: R)
step_mCR_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z3 :: L) (.L2 :: R)
step_mBR_nil
    (R : List TokR) : (evalTransducerCfg .mBR [] R) [target_tm]⊢⁺ evalTransducerCfg .mAR [.Z2] R
step_mBR_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR (.Z0 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L5 :: R)
step_mBR_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR (.Z1 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z0 :: L) R
step_mBR_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR (.Z2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z1 :: L) R
step_mBR_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z2 :: L) R
step_mBR_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR (.Z4 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z2 :: .Z3 :: L) R
step_mAL_nil
    (L : List TokL) : (evalTransducerCfg .mAL L []) [target_tm]⊢⁺ evalTransducerCfg .mD L [.L2]
step_mAL_L2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL L (.L2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mCL L R
step_mAL_L5
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL L (.L5 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z4 :: L) R
step_mCL_nil
    (L : List TokL) : (evalTransducerCfg .mCL L []) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z2 :: .Z0 :: L) []
step_mCL_L2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCL L (.L2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z3 :: L) R
step_mCL_L5
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCL L (.L5 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.Z3 :: L) R
step_mD1_Z0_Z0_halts
    (L' : List TokL) (R : List TokR) : ∃ cfg_h, ((evalTransducerCfg .mD1 ((.Z0 :: [.Z0]) ++ L') R) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
transducer_step_sound
    (m : TransducerMode) (L : List TokL) (R : List TokR) (m' : TransducerMode) (L' : List TokL) (R' : List TokR) (h : stepMacro m L R = some (m', L', R')) : (evalTransducerCfg m L R) [target_tm]⊢⁺ evalTransducerCfg m' L' R'
step_mD_Z3_to_mD
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (.Z3 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (.L2 :: .L2 :: R)
step_mAL_L2_L2_to_mAL
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL L (.L2 :: .L2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.Z3 :: L) R
sweep_left_to_right
    (n : ℕ) (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD (List.replicate (1 * (n + 1)) .Z3 ++ L) R) [target_tm]⊢⁺ evalTransducerCfg .mD L (List.replicate (2 * (n + 1)) .L2 ++ R)
sweep_right_to_left
    (n : ℕ) (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL L (List.replicate (2 * (n + 1)) .L2 ++ R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (List.replicate (1 * (n + 1)) .Z3 ++ L) R
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 2 times | `step_mD1_Z0_Z0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "F05 twin windows: ten pairs": already in our reduction. Already used: `lean/Twin.lean` of each pair counts a 1 left of D as a halt of both machines. The board's condition was written more strictly than the proof needs: a 1 left of D does not have to be excluded. The board text is corrected.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 640](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L640): proved to halt together with `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RC---`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 2637](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L2637): proved to halt together with `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RD---`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Near copy of a proved machine or a Skelet #1 sibling: one table entry differs, and it stops firing after about 1e8 steps.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 88,080,383 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^200.3 steps (trusted).
