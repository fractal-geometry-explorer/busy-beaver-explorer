# What others know about 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC0LA_HHH0LD_1LE1RB_0RA0LB_1RE0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC0LA_HHH0LD_1LE1RB_0RA0LB_1RE0RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^973.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mR5_1
    (Lt : List ZTok) : ((evalCfg (.mR5, Lt, [])) [target_tm]⊢⁺ evalCfg (.mL1, Lt, [.z1, .z1]))
step_mR5_2
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, .z0 :: Lt, .z0 :: .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z1 :: Lt, .z2 :: Rt))
step_mR5_3
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, .z0 :: Lt, .z0 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z2 :: Lt, Rt))
step_mR5_4
    (Lt : List ZTok) : ((evalCfg (.mR5, Lt, [.z1])) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, []))
step_mR5_5
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z1 :: .z0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, .z1 :: Rt))
step_mR5_6
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z1 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, .z2 :: Rt))
step_mR5_7
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z1 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, .z0 :: Lt, .z3 :: Rt))
step_mR5_8
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, Rt))
step_mR5_9
    (Lt : List ZTok) : ((evalCfg (.mR5, Lt, [.z3])) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, []))
step_mR5_10
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z3 :: .z0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, .z1 :: Rt))
step_mR5_11
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z3 :: .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, .z2 :: Rt))
step_mR5_12
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z3 :: .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, .z0 :: .z1 :: Lt, .z3 :: Rt))
step_mR5_13
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mR5, Lt, .z4 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: Rt))
step_mL0_37
    (Rt : List ZTok) : ((evalCfg (.mL0, [], .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, [.z0], .z1 :: .z1 :: Rt))
step_mL0_38
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL0, .z0 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: Lt, Rt))
step_mL0_39
    (Rt : List ZTok) : ((evalCfg (.mL0, [.z1, .z0], .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, [.z0], .z1 :: .z0 :: .z0 :: .z1 :: Rt))
step_mL0_40
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL0, .z1 :: .z0 :: .z1 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: .z0 :: .z1 :: Rt))
step_mL0_41
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL0, .z1 :: .z0 :: .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: .z0 :: .z0 :: .z1 :: Rt))
step_mL0_42
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL0, .z1 :: .z1 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: .z1 :: Rt))
step_mL0_43
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL0, .z1 :: .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: .z0 :: .z1 :: Rt))
step_mL0_44
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL0, .z2 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z1 :: Rt))
step_mL1_68
    (Lt : List ZTok) : ((evalCfg (.mL1, .z0 :: Lt, [])) [target_tm]⊢⁺ evalCfg (.mL0, Lt, []))
step_mL1_69
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z0 :: Lt, .z1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, Lt, .z2 :: Rt))
step_mL1_70
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z0 :: Lt, .z2 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, Lt, .z3 :: Rt))
step_mL1_71
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z0 :: Lt, .z3 :: Rt)) [target_tm]⊢⁺ evalCfg (.mL0, Lt, .z4 :: Rt))
step_mL1_72
    (Rt : List ZTok) : ((evalCfg (.mL1, [.z1, .z0], Rt)) [target_tm]⊢⁺ evalCfg (.mR5, [.z0], .z1 :: .z0 :: Rt))
step_mL1_73
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z1 :: .z0 :: .z1 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: .z0 :: Rt))
step_mL1_74
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z1 :: .z0 :: .z2 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: .z0 :: Rt))
step_mL1_75
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z1 :: .z1 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mL1, Lt, .z1 :: .z1 :: Rt))
step_mL1_76
    (Lt : List ZTok) (Rt : List ZTok) : ((evalCfg (.mL1, .z1 :: .z2 :: Lt, Rt)) [target_tm]⊢⁺ evalCfg (.mR5, .z0 :: .z1 :: Lt, .z1 :: Rt))
halt_mL1_77
    (Lt : List ZTok) (Rt : List ZTok) : ∃ cfg', ((evalCfg (.mL1, .z2 :: Lt, Rt)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
sweep_mR5
    (R L : List ZTok) (hv : ValidSeg (.mR5, L, R)) : ∃ cfg', ((evalCfg (.mR5, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mode_mL0
    (L R : List ZTok) (hv : ValidSeg (.mL0, L, R)) : ∃ cfg', ((evalCfg (.mL0, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_mode_mL1
    (L R : List ZTok) (hv : ValidSeg (.mL1, L, R)) : ∃ cfg', ((evalCfg (.mL1, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L R : List ZTok) (hv : ValidSeg (m, L, R)) : ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 0` | 1 | 1 of 1 cells wrong, 32,154,050 times | `halt_mL1_77` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 380](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L380): proved to halt together with `1LB1RE_0RC0LE_1RE1RD_1RB0RB_1LF0LC_---0LA`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Short lists of counters, with the main rules known. Slightly changed tapes do halt, so a proof has to use what the real run keeps.
- Tracker: simulated to: 1.5e79 steps

## Used here

- DeepMind's map ran here for 28,311,551 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^1,047 steps (trusted).
