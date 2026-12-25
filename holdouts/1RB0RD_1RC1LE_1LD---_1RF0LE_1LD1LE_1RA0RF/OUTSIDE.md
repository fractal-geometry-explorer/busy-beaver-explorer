# What others know about 1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_1RC1LE_1LDHHH_1RF0LE_1LD1LE_1RA0RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RD_1RC1LE_1LDHHH_1RF0LE_1LD1LE_1RA0RF.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2.6 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> ### 1-Step Universal Era-Termination Measure `(mainVal, subNat)`

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_sD_one
    (tND accBA : zB) : (cfgAtND 5 (1 >> tND) accBA) [target_tm]⊢⁺ cfgAtND 5 tND (0 >> accBA)
sweep_sD
    (d b : ℕ) (tND accBA : zB) : (cfgAtND 5 (ndWord (d, b) +> tND) accBA) [target_tm]⊢⁺ cfgAtND 5 (zSep b +> tND) (zerosCons (d + 1) accBA)
sweep_sD_to_sE
    (d : ℕ) (uND : zB) (ba : List BATok) (hEq : zerosCons d (encBA ba) = encBA (shiftZ d ba)) : (cfgAtND 5 (ndWord (d, 0) +> uND) (encBA ba)) [target_tm]⊢⁺ cfgAtND 0 uND (encBA (.o0 0 :: shiftZ d ba))
sweep_sD_succ_to_sE
    (d k : ℕ) (tND : zB) (ba : List BATok) (hEq : zerosCons d (encBA ba) = encBA (shiftZ d ba)) : (cfgAtND 5 (ndWord (d, k + 1) +> tND) (encBA ba)) [target_tm]⊢⁺ cfgAtND 0 (zSep k +> tND) (encBA (.o0 0 :: shiftZ d ba))
step_fromSE0_sound
    (k d2 b2 : ℕ) (Nt2 : List (ℕ × ℕ)) (ba1 : List BATok) (hN : NormND ((d2, b2) :: Nt2)) (hba1 : ValidSEBA ba1) (st' : IntState) (h : stepFromSE0 d2 b2 Nt2 ba1 k = some st') : ((cfgAtND 0 (zSep k +> encND ((d2, b2) :: Nt2)) (encBA ba1)) [target_tm]⊢⁺ evalIntCfg st'.1 st'.2.1 st'.2.2) ∧ IntValid st'
step_mEL0_sound
    (ba : List BATok) (hel : ValidELBA true ba) : ∃ (R' : List RTok4) (ba' : List BATok), ((evalCfg (.mEL0, [], ba)) [target_tm]⊢⁺ evalCfg (.mCR, R', ba')) ∧ ValidSeg (.mCR, R', ba')
step_mCR_drain
    (t : RTok4) (Rt : List RTok4) (ba : List BATok) (hcr : ValidCRBA (r4ToD t) 0 (!Rt.isEmpty) ba) : ∃ (R' : List RTok4) (ba' : List BATok), ((evalCfg (.mCR, t :: Rt, ba)) [target_tm]⊢⁺ evalCfg (.mDL, R', ba')) ∧ ValidSeg (.mDL, R', ba')
step_sE_zSep1_halts
    (d2 b2 : ℕ) (Nt2 : List (ℕ × ℕ)) (ba1 : List BATok) : ∃ cfg', ((cfgAtND 0 (zSep 1 +> encND ((d2, b2) :: Nt2)) (encBA ba1)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
int_step_sound
    (m : IntMode) (nd : List (ℕ × ℕ)) (ba : List BATok) (hv : IntValid (m, nd, ba)) (st' : IntState) (h : stepInt m nd ba = some st') : ((evalIntCfg m nd ba) [target_tm]⊢⁺ evalIntCfg st'.1 st'.2.1 st'.2.2) ∧ IntValid st'
segmented_step_sound
    (m : SegMode) (R : List RTok4) (ba : List BATok) (hv : ValidSeg (m, R, ba)) : ∃ cfg', ((evalCfg (m, R, ba)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
era_return_aux
    ∀ (M : ℕ), ∀ (S : ℕ) (m : IntMode) (nd : List (ℕ × ℕ)) (ba : List BATok), mainVal (m, nd, ba) = M → subNat (m, nd, ba) = S → IntValid (m, nd, ba) → ¬ (m = .iEL ∧ nd = []) → ∃ cfg', ((evalIntCfg m nd ba) [target_tm]⊢⁺ cfg') ∧ ((∃ ba', ValidELBA true ba' ∧ cfg' = evalIntCfg .iEL [] ba') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 6779](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L6779): proved to halt together with `1RB0RA_1RC0RE_1RD1LF_1LE---_1RA0LF_1LE1LF`

## Wiki and community tracker

- Tracker class: Structural counter + chaotic edge.
- Newer tracker: Exact column model with about 200 rule lemmas proved in Rocq. The invariant looks like it needs hundreds to thousands of cases.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^15.0 steps (trusted).
