# What others know about 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_1RC0RF_0RD1LE_0LEHHH_1LF1LE_1RA0LC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
eval_base_not_headPos
    (c : LTok5) (Ct : List LTok5) (W : zB) (hc : HeadPos (c :: Ct)) (hvc : ValidC false true (c :: Ct)) (hnh : ¬ HeadPos Ct) : ∃ M', ValidAny8 5 M' ∧ wtE 5 M' ≤ rk (c :: Ct) ∧ (((0 >> encL (c :: Ct)) <{{4}} W) [target_tm]⊢⁺ ((encL M') {{5}}> W))
peel2_base_not_headPos
    (Mt : List LTok5) (W : zB) (hno : Not02 Mt) (hvc : ValidC false false Mt) (hnh : ¬ HeadPos Mt) : ∃ M', ValidAny8 0 M' ∧ wtA1 0 M' ≤ rk (.l2 :: Mt) ∧ ((((encL (.l2 :: Mt)) {{2}}> (1 >> W))) [target_tm]⊢⁺ ((encL M') {{0}}> W))
bounce_default
    (q : Fin 6) (C : List LTok5) (hv : ValidAny8 q C) : ∃ C_next, HeadPos C_next ∧ ValidC false true C_next ∧ ((((encL C) {{q}}> blank)) [target_tm]⊢⁺ evalCfg (.mE0, C_next, []))
peel_rtoks_bounce
    (R : List RTok2) (q : Fin 6) (C : List LTok5) (hv : ValidAny8 q C) : (step target_tm ((encL C) {{q}}> (encR R))).isNone ∨ ∃ cfg', ((((encL C) {{q}}> (encR R))) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (C : List LTok5) (R : List RTok2) (hv : ValidSeg (m, C, R)) : ∃ cfg', ((evalCfg (m, C, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 963](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L963): proved to halt together with `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LE`

## Wiki and community tracker

- Tracker class: Structural counter + chaotic edge.
- Newer tracker: A structural counter with a chaotic edge. The stream-language proof used on similar machines does not carry over.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.7 steps (trusted).
