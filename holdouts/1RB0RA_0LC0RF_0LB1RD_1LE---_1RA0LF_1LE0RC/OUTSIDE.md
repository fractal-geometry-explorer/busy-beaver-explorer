# What others know about 1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RA_0LC0RF_0LB1RD_1LEHHH_1RA0LF_1LE0RC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^28.6 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `IsClosedSegmentedSystem` and `HasSegmentedReduction` proofs for the 6-state, 2-symbol
> Busy Beaver holdout `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
win_step
    {n : ℕ} {q : Fin 6} {ls rs : List (Fin 2)} {q' : Fin 6} {ls' rs' : List (Fin 2)} (l r : tape) (h : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : ((ls +> l) {{q}}> (rs +> r)) [target_tm]⊢^{n} ((ls' +> l) {{q'}}> (rs' +> r))
sweep_fwd_z10_pairs
    ∀ (R : List RFrame536) (L : List LFrame536), (evalCfg (.Fwd, L, R)) [target_tm]⊢^{6 * (peelZ10Pairs L R).1} (evalCfg (.Fwd, (peelZ10Pairs L R).2.1, (peelZ10Pairs L R).2.2)) | .z1 0 :: .z1 0 :: rt, L => by have hstep : (evalCfg (.Fwd, L, .z1 0 :: .z1 0 :: rt)) [target_tm]⊢^{6} (evalCfg (.Fwd, .f2 1 :: L, rt))
sweep_retF_f01
    (lt : List LFrame536) (R : List RFrame536) : (evalCfg (.RetF, .f01 :: lt, R)) [target_tm]⊢⁺ (evalCfg (.RetF, (peelF01 lt (.z1 0 :: R)).1, (peelF01 lt (.z1 0 :: R)).2))
sweep_retB_f21
    (lt : List LFrame536) (R : List RFrame536) : (evalCfg (.RetB, .f2 1 :: lt, R)) [target_tm]⊢⁺ (evalCfg (.RetB, (peelF21 lt (.z3 0 :: R)).1, (peelF21 lt (.z3 0 :: R)).2))
drain_fwd_z10_z1
    (L : List LFrame536) (o2 : ℕ) (rt : List RFrame536) : (evalCfg (.Fwd, L, .z1 0 :: .z1 o2 :: rt)) [target_tm]⊢^{6 + o2} (evalCfg (.Fwd, .f2 (o2 + 1) :: L, rt))
step_retB_to_fwd
    (L : List LFrame536) (R : List RFrame536) (l_tail : tape) (hL : encL L = [01] +> l_tail) : (evalCfg (.RetB, L, R)) [target_tm]⊢^{6} (evalCfg (.Fwd, L, .z2 0 :: R))
drain_retB_f2_even
    (m : ℕ) (lt : List LFrame536) (R : List RFrame536) : (evalCfg (.RetB, .f2 (2 * m + 2) :: lt, R)) [target_tm]⊢^{2 * (m + 1) + 6} (evalCfg (.Fwd, .f2 0 :: lt, .z3 (2 * m + 1) :: R))
drain_retB_f2_odd
    (m : ℕ) (lt : List LFrame536) (R : List RFrame536) : (evalCfg (.RetB, .f2 (2 * m + 3) :: lt, R)) [target_tm]⊢^{2 * (m + 1) + 8} (evalCfg (.RetB, lt, .z3 (2 * m + 2) :: R))
step_fwd_to_retF_00
    (L : List LFrame536) (R R' : List RFrame536) (r_tail : tape) (hR : encR R = [00] +> r_tail) (hR' : encR R' = [01] +> r_tail) : (evalCfg (.Fwd, L, R)) [target_tm]⊢^{5} (evalCfg (.RetF, L, R'))
step_fwd_z10_nonZ1
    (L : List LFrame536) (rt : List RFrame536) (h : ∀ o rt2, rt ≠ .z1 o :: rt2) : (evalCfg (.Fwd, L, .z1 0 :: rt)) [target_tm]⊢^{5} (evalCfg (.Fwd, .f2 0 :: L, peel0NonZ1 rt))
step_fwd_z11_to_fwd
    (L : List LFrame536) (rt R' : List RFrame536) (r_tail : tape) (hrt : encR rt = [0] +> r_tail) (hR' : encR R' = [00] +> r_tail) : (evalCfg (.Fwd, L, .z1 1 :: rt)) [target_tm]⊢^{10} (evalCfg (.Fwd, .f01 :: L, R'))
step_fwd_z11_z2
    (L : List LFrame536) (o2 : ℕ) (rt2 : List RFrame536) : (evalCfg (.Fwd, L, .z1 1 :: .z2 o2 :: rt2)) [target_tm]⊢^{15} (evalCfg (.RetF, .f01 :: L, .z1 0 :: .z1 o2 :: rt2))
step_fwd_z12
    (L : List LFrame536) (rt : List RFrame536) : (evalCfg (.Fwd, L, .z1 2 :: rt)) [target_tm]⊢^{9} (evalCfg (.Fwd, .f2 0 :: L, peel0Push01 rt))
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_TailWord.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_TailWord.v#L9): `tm'_none:  tm (q, a) = None -> tm' (g q, a) = None`
- [verify/Eqv_TailWord.v, line 37](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_TailWord.v#L37): `tm'_none:  tm (q, a) = None -> tm' (g q, a) = None`
- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 3.35e20 steps.
- Newer tracker: Looks like a structured block or counter machine. Not decoded.
- Tracker: simulated to: 2.5e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^40.8 steps (trusted).
