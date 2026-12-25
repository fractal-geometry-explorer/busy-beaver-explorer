# What others know about 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^66.6 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_phB_nil
    (W : zB) : (phCfg .phB [] W) [anchor_tm]⊢⁺ RetCfg W (.d2 [.r1])
step_phB_0_0
    (Rtt : List RTok) (W : zB) : (phCfg .phB (.r0 :: .r0 :: Rtt) W) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r1 :: Rtt))
step_phB_0_1
    (Rtt : List RTok) (W : zB) : (phCfg .phB (.r0 :: .r1 :: Rtt) W) [anchor_tm]⊢⁺ RetCfg W (.d2_hi Rtt)
step_phB_1
    (Rt : List RTok) (W : zB) : (phCfg .phB (.r1 :: Rt) W) [anchor_tm]⊢⁺ phCfg .ph10 Rt W
step_phB_2
    (Rt : List RTok) (W : zB) : (phCfg .phB (.r2 :: Rt) W) [anchor_tm]⊢⁺ phCfg .ph10 Rt (0 >> W)
step_pop0_d0_10
    (W : zB) (rt : List RTok) (hn2 : HeadNot2 rt) : (RetCfg (0 >> W) (.d0_10 rt)) [anchor_tm]⊢⁺ RetCfg W (.d1 (.r1 :: push1R rt))
step_pop0_d0_hi
    (W : zB) (u : List RTok) : (RetCfg (0 >> W) (.d0_hi u)) [anchor_tm]⊢⁺ phCfg .ph1 (.r1 :: u) W
step_pop0_d1
    (W : zB) (rt : List RTok) : (RetCfg (0 >> W) (.d1 rt)) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r1 :: rt))
step_pop0_d2
    (W : zB) (rt : List RTok) : (RetCfg (0 >> W) (.d2 rt)) [anchor_tm]⊢⁺ RetCfg W (.d5 rt)
step_pop0_d3
    (W : zB) (rt : List RTok) : (RetCfg (0 >> W) (.d3 rt)) [anchor_tm]⊢⁺ RetCfg W (.d4 rt)
step_pop0_d4
    (W : zB) (rt : List RTok) : (RetCfg (0 >> W) (.d4 rt)) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r0 :: .r1 :: rt))
step_pop0_d5_nil
    (W : zB) : (RetCfg (0 >> W) (.d5 [])) [anchor_tm]⊢⁺ RetCfg W (.d0_10 [])
step_pop0_d5_0
    (W : zB) (rtt : List RTok) : (RetCfg (0 >> W) (.d5 (.r0 :: rtt))) [anchor_tm]⊢⁺ RetCfg W (.d0_10 rtt)
step_pop0_d5_1
    (W : zB) (rtt : List RTok) : (RetCfg (0 >> W) (.d5 (.r1 :: rtt))) [anchor_tm]⊢⁺ RetCfg W (.d0_hi rtt)
step_pop1_d0_10
    (W : zB) (rt : List RTok) (hn2 : HeadNot2 rt) : (RetCfg (1 >> W) (.d0_10 rt)) [anchor_tm]⊢⁺ RetCfg W (.d2 (.r0 :: .r1 :: push1R rt))
step_pop1_d0_hi
    (W : zB) (u : List RTok) : (RetCfg (1 >> W) (.d0_hi u)) [anchor_tm]⊢⁺ phCfg .ph10 (.r1 :: u) (0 >> W)
step_pop1_d1
    (W : zB) (rt : List RTok) : (RetCfg (1 >> W) (.d1 rt)) [anchor_tm]⊢⁺ phCfg .ph10 rt W
step_pop1_d2
    (W : zB) (rt : List RTok) : (RetCfg (1 >> W) (.d2 rt)) [anchor_tm]⊢⁺ RetCfg W (.d3 rt)
step_pop1_d2_hi
    (W : zB) (rtt : List RTok) : (RetCfg (1 >> W) (.d2_hi rtt)) [anchor_tm]⊢⁺ RetCfg W (.d3 (.r2 :: rtt))
step_pop1_d4
    (W : zB) (rt : List RTok) : (RetCfg (1 >> W) (.d4 rt)) [anchor_tm]⊢⁺ RetCfg W (.d1 (.r1 :: rt))
step_pop1_d5
    (W : zB) (rt : List RTok) : (RetCfg (1 >> W) (.d5 rt)) [anchor_tm]⊢⁺ RetCfg W (.d5 (push0R rt))
step_pop00_d0_hi
    (W : zB) (u : List RTok) : (RetCfg (0 >> 0 >> W) (.d0_hi u)) [anchor_tm]⊢⁺ phCfg .ph10 (.r1 :: .r1 :: u) W
pop0_valid
    (W : zB) (d : RetOut) (hv : RetValid false d) : ∃ cfg', ((RetCfg (0 >> W) d) [anchor_tm]⊢⁺ cfg') ∧ ((∃ d', RetValid false d' ∧ cfg' = RetCfg W d') ∨ (step anchor_tm cfg').isNone)
pop1_valid
    (W : zB) (d : RetOut) (hv : RetValid false d) : ∃ cfg', ((RetCfg (1 >> W) d) [anchor_tm]⊢* cfg') ∧ ((∃ d', RetValid false d' ∧ cfg' = RetCfg W d') ∨ (step anchor_tm cfg').isNone)
drain_tok_valid
    (tok : LBodyTok) (W : zB) (d : RetOut) (hv : RetValid false d) : ∃ cfg', ((RetCfg (lbWord tok +> W) d) [anchor_tm]⊢* cfg') ∧ ((∃ d', RetValid false d' ∧ cfg' = RetCfg W d') ∨ (step anchor_tm cfg').isNone)
drain_L_star
    ∀ (L : List LBodyTok) (d : RetOut), RetValid false d → ∃ cfg', ((RetCfg (encLB L) d) [anchor_tm]⊢* cfg') ∧ ((∃ d', RetValid false d' ∧ cfg' = RetCfg default d') ∨ (step anchor_tm cfg').isNone)
finish_drain_nil
    (d : RetOut) (hv : RetValid false d) : ∃ s', ValidSeg s' ∧ ((RetCfg default d) [anchor_tm]⊢* anchor_evalCfg s')
step_sweepB_nil
    (t : LBodyTok) (Lt : List LBodyTok) : ((encLB (t :: Lt)) {{1}}> encR []) [anchor_tm]⊢⁺ ((encLB (t :: Lt)) <{{2}} encR [.r1])
step_sweepB_r0
    (t : LBodyTok) (Lt : List LBodyTok) (Rt : List RTok) (hn2 : HeadNot2 Rt) : ((encLB (t :: Lt)) {{1}}> encR (.r0 :: Rt)) [anchor_tm]⊢⁺ ((encLB (t :: Lt)) <{{2}} encR (push1R Rt))
step_sweepB_r1
    (t : LBodyTok) (Lt : List LBodyTok) (Rt : List RTok) : ((encLB (t :: Lt)) {{1}}> encR (.r1 :: Rt)) [anchor_tm]⊢⁺ ((encLB (.u10 :: t :: Lt)) {{1}}> encR Rt)
step_sweepB_r2
    (t : LBodyTok) (Lt : List LBodyTok) (Rt : List RTok) : ((encLB (t :: Lt)) {{1}}> encR (.r2 :: Rt)) [anchor_tm]⊢⁺ ((encLB (.u100 :: t :: Lt)) {{1}}> encR Rt)
step_mSweepB_drain
    ∀ (R : List RTok) (t : LBodyTok) (Lt : List LBodyTok), ValidR R → ∃ (t' : LBodyTok) (Lt' : List LBodyTok) (Rb : List RTok), ValidR Rb ∧ (((encLB (t :: Lt)) {{1}}> encR R) [anchor_tm]⊢⁺ ((encLB (t' :: Lt')) <{{2}} encR Rb))
step_bounce_first
    (t' : LBodyTok) (Lt' : List LBodyTok) (Rb : List RTok) (hvRb : ValidR Rb) : ∃ d0, RetValid false d0 ∧ (((encLB (t' :: Lt')) <{{2}} encR Rb) [anchor_tm]⊢⁺ RetCfg (encLB Lt') d0)
step_mEmptyE_sound
    (R : List RTok) (hv : ValidR R) (hn2 : HeadNot2 R) : ((anchor_evalCfg (.mEmptyE, [], R)) [anchor_tm]⊢⁺ anchor_evalCfg (.mEmptyC, [], push0R R)) ∧ ValidSeg (.mEmptyC, [], push0R R)
step_mEmptyC_sound
    (R : List RTok) (hv : ValidR R) : ((anchor_evalCfg (.mEmptyC, [], R)) [anchor_tm]⊢⁺ anchor_evalCfg (.mSweepB, [.u10], .r1 :: R)) ∧ ValidSeg (.mSweepB, [.u10], .r1 :: R)
anchor_segmented_step_sound
    (m : SegMode) (L : List LBodyTok) (R : List RTok) (hv : ValidSeg (m, L, R)) : ∃ cfg', ((anchor_evalCfg (m, L, R)) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
enc_multiStep_conj_eq
    {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool} (h : TableIso M' M σ f) (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) : multiStep M' (conjCfg σ f c) n = (multiStep M c n).map (conjCfg σ f)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
anchor_segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((anchor_evalCfg s) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_F11ShieldShort.v, line 7](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_F11ShieldShort.v#L7): `partner_perm:  Perm (flip tm) tm' ren`
- [verify/Eqv_v3.v, line 603](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L603): proved to halt together with `1RB---_0RC0RF_0RD0RA_1RE0RD_1LF0LE_1RC0LE`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Looks like a structured block or counter machine. Not decoded.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.7 steps (trusted).
- DeepMind states a deeper reach (10^66.6).
