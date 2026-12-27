# What others know about 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/TransducerReduction/M_1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LDHHH.lean) (main at `b4d84c3`): reduction to a finite transducer on two lists of tokens.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^111.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_transducer_system
    (init []) [target_tm]⊢⁺ evalTransducerCfg .mAL [] [.Z2]
step_mD_nil
    (L : List TokL) : (evalTransducerCfg .mD L []) [target_tm]⊢⁺ evalTransducerCfg .mD1 L []
step_mD_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) R
step_mD_Z1_nil
    (L : List TokL) : (evalTransducerCfg .mD L [.Z1]) [target_tm]⊢⁺ evalTransducerCfg .mAL L [.Z2]
step_mD_Z1_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z1 :: .Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD1 L (.Z0 :: .Z0 :: R)
step_mD_Z1_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z1 :: .Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z1 :: R)
step_mD_Z1_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z1 :: .Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z2 :: R)
step_mD_Z1_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z1 :: .Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z3 :: R)
step_mD_Z1_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z1 :: .Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z4 :: R)
step_mD_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD1 L (.Z1 :: R)
step_mD_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z1 :: R)
step_mD_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: R)
step_mD1_nil
    (L : List TokL) : (evalTransducerCfg .mD1 L []) [target_tm]⊢⁺ evalTransducerCfg .mAR L []
step_mD1_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z0 :: R)
step_mD1_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z1 :: R)
step_mD1_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: R)
step_mD1_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z3 :: R)
step_mD1_Z0_singleton
    (L : List TokL) : (evalTransducerCfg .mD1 L [.Z0]) [target_tm]⊢⁺ evalTransducerCfg .mAL L [.Z2]
step_mD1_Z0_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z0 :: .Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z1 :: R)
step_mD1_Z0_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z0 :: .Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z2 :: R)
step_mD1_Z0_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z0 :: .Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z3 :: R)
step_mD1_Z0_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD1 L (.Z0 :: .Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z2 :: .Z4 :: R)
step_mAR_nil
    (L : List TokL) : (evalTransducerCfg .mAR L []) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) [.Z2]
step_mAR_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mCR L R
step_mAR_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L2 :: .L2 :: L) R
step_mAR_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) (.Z2 :: .Z0 :: R)
step_mAR_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) (.Z2 :: .Z1 :: R)
step_mAR_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAL (.L2 :: L) (.Z2 :: .Z2 :: R)
step_mCR_nil
    (L : List TokL) : (evalTransducerCfg .mCR L []) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) []
step_mCR_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mBR L R
step_mCR_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z0 :: R)
step_mCR_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z1 :: R)
step_mCR_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z2 :: R)
step_mCR_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR (.L2 :: L) (.Z3 :: R)
step_mBR_nil
    (L : List TokL) : (evalTransducerCfg .mBR L []) [target_tm]⊢⁺ evalTransducerCfg .mAR L [.Z2]
step_mBR_Z0
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR L (.Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L5 :: L) R
step_mBR_Z1
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR L (.Z1 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z0 :: R)
step_mBR_Z2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR L (.Z2 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z1 :: R)
step_mBR_Z3
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z2 :: R)
step_mBR_Z4
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mBR L (.Z4 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z2 :: .Z3 :: R)
step_mAL_nil
    (R : List TokR) : (evalTransducerCfg .mAL [] R) [target_tm]⊢⁺ evalTransducerCfg .mD [.L2] R
step_mAL_L2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL (.L2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mCL L R
step_mAL_L5
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL (.L5 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z4 :: R)
step_mCL_nil
    (R : List TokR) : (evalTransducerCfg .mCL [] R) [target_tm]⊢⁺ evalTransducerCfg .mAL [] (.Z2 :: .Z0 :: R)
step_mCL_L2
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCL (.L2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z3 :: R)
step_mCL_L5
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCL (.L5 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAR L (.Z3 :: R)
step_mD1_Z0_Z0_halts
    (L : List TokL) (R' : List TokR) : ∃ cfg_h, ((evalTransducerCfg .mD1 L ((.Z0 :: [.Z0]) ++ R')) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
transducer_step_sound
    (m : TransducerMode) (L : List TokL) (R : List TokR) (m' : TransducerMode) (L' : List TokL) (R' : List TokR) (h : stepMacro m L R = some (m', L', R')) : (evalTransducerCfg m L R) [target_tm]⊢⁺ evalTransducerCfg m' L' R'
step_mAL_L2_L2_to_mAL
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL (.L2 :: .L2 :: L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (.Z3 :: R)
step_mD_Z3_to_mD
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z3 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L2 :: .L2 :: L) R
sweep_left_to_right
    (n : ℕ) (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL (List.replicate (2 * (n + 1)) .L2 ++ L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (List.replicate (1 * (n + 1)) .Z3 ++ R)
sweep_right_to_left
    (n : ℕ) (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (List.replicate (1 * (n + 1)) .Z3 ++ R)) [target_tm]⊢⁺ evalTransducerCfg .mD (List.replicate (2 * (n + 1)) .L2 ++ L) R
sweep_mAL_L5
    (n : ℕ) (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAL (List.replicate (n + 1) .L5 ++ L) R) [target_tm]⊢⁺ evalTransducerCfg .mAL L (List.replicate (n + 1) .Z4 ++ R)
step_mCR_Z0_Z0_to_mD
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mCR L (.Z0 :: .Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L5 :: L) R
step_mAR_Z0_Z0_Z0_to_mD
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mAR L (.Z0 :: .Z0 :: .Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L5 :: L) R
step_mD_Z2_Z0_Z0_to_mD
    (L : List TokL) (R : List TokR) : (evalTransducerCfg .mD L (.Z2 :: .Z0 :: .Z0 :: R)) [target_tm]⊢⁺ evalTransducerCfg .mD (.L5 :: L) R
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1` | 1 | 1 of 1 cells wrong, 5 times | `step_mD1_Z0_Z0_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "RoundGood: six start-twin pairs": already in our reduction. The shape is where the machine started in A halts. Our pair theorem already treats it as the halting case; RoundGood is about earlier moments, where the two runs differ.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m186](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m186) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Near copy of a proved machine or a Skelet #1 sibling: one table entry differs, and it stops firing after about 1e8 steps.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 88,080,383 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^200.0 steps (trusted).
