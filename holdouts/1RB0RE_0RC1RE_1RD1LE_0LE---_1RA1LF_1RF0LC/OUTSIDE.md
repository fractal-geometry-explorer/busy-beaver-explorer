# What others know about 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_0RC1RE_1RD1LE_0LEHHH_1RA1LF_1RF0LC.lean) (pull request 108, open at `5eb4b21`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^397.1 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg (.ER, [(1, 1), (0, 0), (0, 0)], [(0, 0)])
raw_base_five_zeros
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 0 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_base_0_1
    (W Z : tape) : (W {{E}}> (0 >> 1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_base_1_1
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_base_2_1
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_halt_3
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 0 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> 0 >> 1 >> 1 >> W) {{D}}> (1 >> Z))
raw_step_0_0
    (W Z : tape) : (W {{E}}> (0 >> 1 >> Z)) [target_tm]⊢⁺ ((0 >> 1 >> W) {{E}}> Z)
raw_step_1_0
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> 1 >> W) {{E}}> Z)
raw_step_2_0
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 1 >> Z)) [target_tm]⊢⁺ ((0 >> 1 >> 1 >> 1 >> W) {{E}}> Z)
raw_u01_Ret0_1
    (W Z : tape) : ((0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_u01_Ret1_0
    (W Z : tape) : ((1 >> 0 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 0 >> 1 >> 0 >> Z))
raw_u01_Ret1_1
    (W Z : tape) : ((1 >> 0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u01_Ret2_1
    (W Z : tape) : ((1 >> 1 >> 0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> 0 >> Z))
raw_u111_Ret0_1
    (W Z : tape) : ((1 >> 1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u111_Ret1_0
    (W Z : tape) : ((1 >> 1 >> 1 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_u111_Ret1_1
    (W Z : tape) : ((1 >> 1 >> 1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u111_Ret2_1
    (W Z : tape) : ((1 >> 1 >> 1 >> 1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u11_Ret1_0
    (W Z : tape) : ((1 >> 1 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
bounce_R
    (R : List (ℕ × ℕ)) (W : tape) : ∃ cfg', ((W {{E}}> encRight R) [target_tm]⊢⁺ cfg') ∧ ((step target_tm cfg').isNone ∨ (∃ R', cfg' = Ret0_1 W R' ∨ cfg' = Ret1_0 W R' ∨ cfg' = Ret1_1 W R' ∨ cfg' = Ret2_1 W R'))
reachesRet_closes_ER
    (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (h : ReachesRet (encLeft L).tail cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
raw_d0_L00
    (W Z : tape) : ((0 >> 0 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 0 >> Z))
raw_d0_b1_L00
    (W Z : tape) : ((0 >> 0 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_d0_L01
    (W Z : tape) : ((0 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_d0_b1_L01
    (W Z : tape) : ((0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_d0_L10
    (W Z : tape) : ((1 >> 0 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 0 >> 1 >> 0 >> Z))
raw_d0_b1_L10
    (W Z : tape) : ((1 >> 0 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_d0_L110
    (W Z : tape) : ((1 >> 1 >> 0 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_d0_b1_L110
    (W Z : tape) : ((1 >> 1 >> 0 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
close_d0
    (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L ((0, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/groups607](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/groups607)

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^128.8 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^1199 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
