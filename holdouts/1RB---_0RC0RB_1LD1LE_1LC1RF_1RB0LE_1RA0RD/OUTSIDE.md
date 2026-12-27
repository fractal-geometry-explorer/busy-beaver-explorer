# What others know about 1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^50,922 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedSegmentedSystem` and `HasSegmentedReduction` proofs for
> `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` (`target`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSegCfg .mB0 [0] []
step_mAL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mAL [] R) [target_tm]⊢⁺ evalSegCfg .mB0 [0] R
step_mAL_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L (push0R R)
step_mAL_succ
    (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mAL ((k + 1) :: L) R) [target_tm]⊢⁺ evalSegCfg .mB0 (0 :: k :: L) R
step_mB0_nil
    (L : List ℕ) : (evalSegCfg .mB0 L []) [target_tm]⊢⁺ evalSegCfg .mCL L []
step_mB0_0_base
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mB0 L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mB0 (push0L (push0L L)) R
step_mB0_0_step
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mB0 L ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mB0 (push0L L) ((0, o) :: R)
step_mB0_0_sweep
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mB0 L ((0, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mB0 (push0IterL (o + 2) L) R
step_mB0_1
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mB0 L ((1, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mB0 (0 :: L) ((0, o) :: R)
step_mB0_succ2
    (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mB0 L ((z + 2, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL L ((z, o) :: R)
step_mCL_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mCL [] R) [target_tm]⊢⁺ evalSegCfg .mCL [] ((0, 0) :: R)
step_mCL_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L ((0, 1) :: R)
step_mCL_1
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD0 L ((0, 0) :: R)
step_mCL_succ2
    (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL (k :: L) ((0, 0) :: R)
step_mCL1_nil
    (R : List (ℕ × ℕ)) : (evalSegCfg .mCL1 [] R) [target_tm]⊢⁺ evalSegCfg .mCL1 [] ((0, 0) :: R)
step_mCL1_0
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL1 (0 :: L) R) [target_tm]⊢⁺ evalSegCfg .mAL L ((0, 0) :: R)
step_mCL1_1
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL1 (1 :: L) R) [target_tm]⊢⁺ evalSegCfg .mD1 L R
step_mCL1_succ2
    (k : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mCL1 ((k + 2) :: L) R) [target_tm]⊢⁺ evalSegCfg .mCL1 (k :: L) ((0, 0) :: R)
step_mD0_nil
    (L : List ℕ) : (evalSegCfg .mD0 L []) [target_tm]⊢⁺ evalSegCfg .mCL1 (1 :: L) []
step_mD0_00
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD0 L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mD0 (1 :: L) R
step_mD0_01
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD0 L ((0, 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mD1 (1 :: L) R
step_mD0_0_succ2
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD0 L ((0, o + 2) :: R)) [target_tm]⊢⁺ evalSegCfg .mD0 (1 :: L) ((0, o) :: R)
step_mD0_succ
    (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD0 L ((z + 1, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mCL1 (1 :: L) ((z, o) :: R)
step_mD1_nil
    (L : List ℕ) : (evalSegCfg .mD1 L []) [target_tm]⊢⁺ evalSegCfg .mB0 (0 :: 0 :: 0 :: 1 :: L) []
step_mD1_00
    (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD1 L ((0, 0) :: R)) [target_tm]⊢⁺ evalSegCfg .mD1 (1 :: L) R
step_mD1_0_succ
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD1 L ((0, o + 1) :: R)) [target_tm]⊢⁺ evalSegCfg .mD0 (1 :: L) ((0, o) :: R)
step_mD1_1_to_halt
    (o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD1 L ((1, o) :: R)) [target_tm]⊢⁺ cfgHalt (1 :: L) o R
step_mD1_succ2
    (z o : ℕ) (L : List ℕ) (R : List (ℕ × ℕ)) : (evalSegCfg .mD1 L ((z + 2, o) :: R)) [target_tm]⊢⁺ evalSegCfg .mB0 (0 :: 0 :: 0 :: 1 :: L) ((z, o) :: R)
segmented_step_sound
    (m : SegMode) (L : List ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((evalSegCfg m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10950](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10950): proved to halt together with `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1RB---`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: README.md](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/README.md)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: orbits/O4](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/orbits/O4)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: src/compare.py](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/src/compare.py)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Others have worked on it or discussed it. Member of the vampire family. A rough estimate gives a tiny chance of halting per Bell.
- Tracker: simulated to: 1.1e79 steps

## Used here

- DeepMind's map ran here for 56,623,103 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^210,185 steps (trusted).
