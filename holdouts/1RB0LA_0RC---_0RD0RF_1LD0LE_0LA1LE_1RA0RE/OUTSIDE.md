# What others know about 1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_1RA0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0RCHHH_0RD0RF_1LD0LE_0LA1LE_1RA0RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^10.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_B_some
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (h : stepB l1 Ls Rs = some s') : ((prependOnes l1 (encLs Ls)) {{1}}> encRs Rs) [target_tm]⊢⁺ evalCfg s'
tr_AL_z2_pump
    (l r : zB) : ((1 >> 0 >> 0 >> 1 >> l) <{{0}} (0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ ((1 >> l) <{{0}} (0 >> 1 >> 0 >> 1 >> 1 >> 1 >> r))
step_AL1_sweep
    (Ls : List LBlock) (o : ℕ) (Rs' : List RBlock) (hrt : ValidRTail (.mk 0 o :: Rs')) : ValidSeg (stepAL1Sweep Ls o Rs') ∧ ((evalCfg (.mAL, 1, Ls, .mk 1 0 :: .mk 0 o :: Rs')) [target_tm]⊢⁺ evalCfg (stepAL1Sweep Ls o Rs'))
tr_AL_1
    (l : zB) (Rs : List RBlock) : ((1 >> l) <{{0}} encRs Rs) [target_tm]⊢⁺ (l <{{0}} encRs (push0R Rs))
evalAL_drain_reach
    (k : ℕ) (Ls : List LBlock) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : (evalCfg (.mAL, 0, Ls, push0RN k Rs)) [target_tm]⊢⁺ cfg') : (evalCfg (.mAL, k, Ls, Rs)) [target_tm]⊢⁺ cfg'
step_AL_after_drain_sound
    (Ls : List LBlock) (R1 : List RBlock) (s' : SegState) (hbin : ValidStepBIn R1) (h : stepALAfterDrain Ls R1 = some s') : ValidSeg s' ∧ ((evalCfg (.mAL, 0, Ls, R1)) [target_tm]⊢⁺ evalCfg s')
step_AL_after_drain_halts
    (Ls : List LBlock) (R1 : List RBlock) (h : stepALAfterDrain Ls R1 = none) : ∃ cfg', ((evalCfg (.mAL, 0, Ls, R1)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_AL_sound
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (hv : ValidSeg (.mAL, l1, Ls, Rs)) (h : stepAL l1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mAL, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_AL_halts
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (.mAL, l1, Ls, Rs)) (h : stepAL l1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mAL, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
tr_EL_1
    (l : zB) (Rs : List RBlock) : ((1 >> l) <{{4}} encRs Rs) [target_tm]⊢⁺ (l <{{4}} encRs (push1R Rs))
evalEL_drain_reach
    (k : ℕ) (Ls : List LBlock) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : (evalCfg (.mEL, 0, Ls, push1RN k Rs)) [target_tm]⊢⁺ cfg') : (evalCfg (.mEL, k, Ls, Rs)) [target_tm]⊢⁺ cfg'
step_EL_sound
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (hv : ValidSeg (.mEL, l1, Ls, Rs)) (h : stepEL l1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mEL, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_EL_halts
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (.mEL, l1, Ls, Rs)) (h : stepEL l1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mEL, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_DL_sound
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (hv : ValidSeg (.mDL, l1, Ls, Rs)) (h : stepDL l1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mDL, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_DL_halts
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (.mDL, l1, Ls, Rs)) (h : stepDL l1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mDL, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_DR00_sound
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (hv : ValidSeg (.mDR00, l1, Ls, Rs)) (h : stepDR00 l1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mDR00, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_DR00_halts
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (_ : ValidSeg (.mDR00, l1, Ls, Rs)) (h : stepDR00 l1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mDR00, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_ER000_sound
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (hv : ValidSeg (.mER000, l1, Ls, Rs)) (h : stepER000 l1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mER000, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_ER000_halts
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (.mER000, l1, Ls, Rs)) (h : stepER000 l1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mER000, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_FR00_sound
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (s' : SegState) (hv : ValidSeg (.mFR00, l1, Ls, Rs)) (h : stepFR00 l1 Ls Rs = some s') : ValidSeg s' ∧ ((evalCfg (.mFR00, l1, Ls, Rs)) [target_tm]⊢⁺ evalCfg s')
step_FR00_halts
    (l1 : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (.mFR00, l1, Ls, Rs)) (h : stepFR00 l1 Ls Rs = none) : ∃ cfg', ((evalCfg (.mFR00, l1, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1` | 1 | 1 of 1 cells wrong, 49,920,949 times | `step_AL_after_drain_halts`, `step_AL_halts` |
| `F> 0 0 1` | 2 | 1 of 2 cells wrong, 676 times | `step_FR00_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `step_EL_halts`, `step_DL_halts`, `step_DR00_halts`, `step_ER000_halts`. Read them in their file.
- Against our open condition "Hole-wandering blocks: the arithmetic machine stays in its domain": end of a case we reduce to. The shapes are the last two steps before the halt. Our proof needs three events in a row much earlier; no shape reaches back that far.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 7050](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7050): proved to halt together with `1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 6.4e20 steps

## Used here

- DeepMind's step map ran here for 11,863,588,864 macro steps (900 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 60,817,407 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^21.5 steps (trusted).
