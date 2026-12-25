# What others know about 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0RF_1LD0LB_1RE0RB_HHH1RA_0LA1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RD_1LC0RF_1LD0LB_1RE0RB_HHH1RA_0LA1RC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^853.8 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_FPUMP_zero
    (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (Rt : List ℕ) : (fpumpCfg zf0 a_u Ls_u (0 :: Rt)) [target_tm]⊢⁺ fpumpCfg (zf0 + 2) a_u Ls_u Rt
step_FPUMP_nil
    (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) : (fpumpCfg zf0 a_u Ls_u []) [target_tm]⊢⁺ evalCfg (.mCL, 1, (zf0, a_u) :: Ls_u, [0])
step_FPUMP_pos
    (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (d : ℕ) (Rt : List ℕ) : (fpumpCfg zf0 a_u Ls_u ((d + 1) :: Rt)) [target_tm]⊢⁺ evalCfg (.mCL, 1, (zf0 + 1, a_u) :: Ls_u, d :: Rt)
step_FPUMP_sweep
    (zs : List ℕ) (zf0 a_u : ℕ) (Ls_u : List (ℕ × ℕ)) (rem : List ℕ) (hzs : ∀ x ∈ zs, x = 0) (hrem : rem = [] ∨ ∃ d Rt, rem = (d + 1) :: Rt) : (fpumpCfg zf0 a_u Ls_u (zs ++ rem)) [target_tm]⊢⁺ evalCfg (.mCL, 1, ((fpumpOut zf0 zs.length rem).1, a_u) :: Ls_u, (fpumpOut zf0 zs.length rem).2)
step_AR_001_enter
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (Rt : List ℕ) : (evalCfg (.mAR, l1, Ls, 0 :: 0 :: 1 :: Rt)) [target_tm]⊢⁺ fpumpCfg 1 (l1 + 3) Ls Rt
step_AR_sound
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (s' : SegState) (hv : ValidSeg (.mAR, l1, Ls, R)) (h : stepAR l1 Ls R = some s') : ValidSeg s' ∧ ((evalCfg (.mAR, l1, Ls, R)) [target_tm]⊢⁺ evalCfg s')
step_AR_halts
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (_ : ValidSeg (.mAR, l1, Ls, R)) (h : stepAR l1 Ls R = none) : ∃ cfg', ((evalCfg (.mAR, l1, Ls, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_DR_2_enter
    (l6 : ℕ) (Ls : List (ℕ × ℕ)) (Rt : List ℕ) : (evalCfg (.mDR, l6 + 6, Ls, 2 :: Rt)) [target_tm]⊢⁺ fpumpCfg 0 (l6 + 5) Ls (0 :: Rt)
step_DR_sound
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (s' : SegState) (hv : ValidSeg (.mDR, l1, Ls, R)) (h : stepDR l1 Ls R = some s') : ValidSeg s' ∧ ((evalCfg (.mDR, l1, Ls, R)) [target_tm]⊢⁺ evalCfg s')
step_DR_halts
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (hv : ValidSeg (.mDR, l1, Ls, R)) (h : stepDR l1 Ls R = none) : ∃ cfg', ((evalCfg (.mDR, l1, Ls, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_CL_z1_enter
    (a_u : ℕ) (Ls2 : List (ℕ × ℕ)) (R : List ℕ) : (evalCfg (.mCL, 1, (1, a_u + 1) :: Ls2, R)) [target_tm]⊢⁺ fpumpCfg 0 a_u Ls2 (0 :: R)
step_CL_z_ge3
    (z a1 : ℕ) (Ls2 : List (ℕ × ℕ)) (R : List ℕ) : (evalCfg (.mCL, 1, (z + 3, a1) :: Ls2, R)) [target_tm]⊢⁺ evalCfg (.mAR, 2, (z, a1) :: Ls2, 0 :: R)
step_CL_sound
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (s' : SegState) (hv : ValidSeg (.mCL, l1, Ls, R)) (h : stepCL l1 Ls R = some s') : ValidSeg s' ∧ ((evalCfg (.mCL, l1, Ls, R)) [target_tm]⊢⁺ evalCfg s')
step_CL_halts
    (l1 : ℕ) (Ls : List (ℕ × ℕ)) (R : List ℕ) (hv : ValidSeg (.mCL, l1, Ls, R)) (h : stepCL l1 Ls R = none) : ∃ cfg', ((evalCfg (.mCL, l1, Ls, R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 0` | 1 | 1 of 1 cells wrong, 12,496,074 times | `step_DR_halts` |
| `A> 1 0 0` | 2 | 1 of 2 cells wrong, 6,251,625 times | `step_AR_halts` |
| `0 C> 0 1 0 0` | 5 | 1 of 4 cells wrong, 6,251,009 times | `step_CL_halts` |
| `0 0 0 C> 1 0` | 7 | 1 of 4 cells wrong, 6,264,838 times | `step_CL_halts` |
| `0 D> 1 0 0 0` | 7 | 1 of 4 cells wrong, 6,023 times | `step_DR_halts` |
| `0 C> 0 1 0 1 1 0 0` | 8 | 1 of 7 cells wrong, 9,620 times | `step_CL_halts` |
| `0 0 0 1 1 0 C> 1 0` | 17 | 2 of 7 cells wrong, 13,844 times | `step_CL_halts` |
| `0 0 0 1 1 C> 1 0 0` | 20 | 1 of 7 cells wrong, once; always the cell 2 to the left | `step_CL_halts` |

50 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: One table: the second is the mirror from another start. Law proved in Rocq for all stacks. The bottom of the tape closes if a thick block survives, and nothing yet proves that it does.
- Tracker: simulated to: 2.8e79 steps

## Used here

- DeepMind's step map ran here for 4,891,344,896 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 62,914,559 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.7 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^5353 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
