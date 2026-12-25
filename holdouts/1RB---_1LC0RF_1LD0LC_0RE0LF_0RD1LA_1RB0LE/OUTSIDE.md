# What others know about 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^22.0 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `IsClosedSegmentedSystem` and `HasSegmentedReduction` proofs for the 6-state, 2-symbol
> Busy Beaver holdout `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
win_step
    {n : ℕ} {q : Fin 6} {ls rs : List (Fin 2)} {q' : Fin 6} {ls' rs' : List (Fin 2)} (l r : tape) (h : checkHeadLeft target_tm n q ls rs q' ls' rs' = true) : ((rs +> r) <{{q}} (ls +> l)) [target_tm]⊢^{n} ((rs' +> r) <{{q'}} (ls' +> l))
walkWordRightMir
    (s : ℕ) (q : Fin 6) (pL u pR v : List (Fin 2)) (hbody : checkHeadLeft target_tm s q pL (pR ++ v) q (pL ++ u) pR = true) : ∀ (k : ℕ) (l r : tape), ((pR +> ((v ^ k) +> r)) <{{q}} (pL +> l)) [target_tm]⊢^{s * k} ((pR +> r) <{{q}} (pL +> ((u ^ k) +> l)))
walkWordLeftMir
    (s : ℕ) (q : Fin 6) (pL u pR v : List (Fin 2)) (hbody : checkHeadLeft target_tm s q (pL ++ u) pR q pL (pR ++ v) = true) : ∀ (k : ℕ) (l r : tape), ((pR +> r) <{{q}} (pL +> ((u ^ k) +> l))) [target_tm]⊢^{s * k} ((pR +> ((v ^ k) +> r)) <{{q}} (pL +> l))
sweep_fwd_z10_pairs
    ∀ (R : List RFrame160) (L : List LFrame160), (evalCfg (.Fwd, L, R)) [target_tm]⊢^{6 * (peelZ10Pairs L R).1} (evalCfg (.Fwd, (peelZ10Pairs L R).2.1, (peelZ10Pairs L R).2.2)) | .z1 0 :: .z1 0 :: rt, L => by have hstep : (evalCfg (.Fwd, L, .z1 0 :: .z1 0 :: rt)) [target_tm]⊢^{6} (evalCfg (.Fwd, .f2 1 :: L, rt))
sweep_retF_f01
    (lt : List LFrame160) (R : List RFrame160) : (evalCfg (.RetF, .f01 :: lt, R)) [target_tm]⊢⁺ (evalCfg (.RetF, (peelF01 lt (.z1 0 :: R)).1, (peelF01 lt (.z1 0 :: R)).2))
sweep_retB_f21
    (lt : List LFrame160) (R : List RFrame160) : (evalCfg (.RetB, .f2 1 :: lt, R)) [target_tm]⊢⁺ (evalCfg (.RetB, (peelF21 lt (.z3 0 :: R)).1, (peelF21 lt (.z3 0 :: R)).2))
drain_fwd_z10_z1
    (L : List LFrame160) (o2 : ℕ) (rt : List RFrame160) : (evalCfg (.Fwd, L, .z1 0 :: .z1 o2 :: rt)) [target_tm]⊢^{6 + o2} (evalCfg (.Fwd, .f2 (o2 + 1) :: L, rt))
step_retB_to_fwd
    (L : List LFrame160) (R : List RFrame160) (l_tail : tape) (hL : encL L = [01] +> l_tail) : (evalCfg (.RetB, L, R)) [target_tm]⊢^{6} (evalCfg (.Fwd, L, .z2 0 :: R))
drain_retB_f2_even
    (m : ℕ) (lt : List LFrame160) (R : List RFrame160) : (evalCfg (.RetB, .f2 (2 * m + 2) :: lt, R)) [target_tm]⊢^{2 * (m + 1) + 6} (evalCfg (.Fwd, .f2 0 :: lt, .z3 (2 * m + 1) :: R))
drain_retB_f2_odd
    (m : ℕ) (lt : List LFrame160) (R : List RFrame160) : (evalCfg (.RetB, .f2 (2 * m + 3) :: lt, R)) [target_tm]⊢^{2 * (m + 1) + 8} (evalCfg (.RetB, lt, .z3 (2 * m + 2) :: R))
step_fwd_to_retF_00
    (L : List LFrame160) (R R' : List RFrame160) (r_tail : tape) (hR : encR R = [00] +> r_tail) (hR' : encR R' = [01] +> r_tail) : (evalCfg (.Fwd, L, R)) [target_tm]⊢^{5} (evalCfg (.RetF, L, R'))
step_fwd_z10_nonZ1
    (L : List LFrame160) (rt : List RFrame160) (h : ∀ o rt2, rt ≠ .z1 o :: rt2) : (evalCfg (.Fwd, L, .z1 0 :: rt)) [target_tm]⊢^{5} (evalCfg (.Fwd, .f2 0 :: L, peel0NonZ1 rt))
step_fwd_z11_to_fwd
    (L : List LFrame160) (rt R' : List RFrame160) (r_tail : tape) (hrt : encR rt = [0] +> r_tail) (hR' : encR R' = [00] +> r_tail) : (evalCfg (.Fwd, L, .z1 1 :: rt)) [target_tm]⊢^{10} (evalCfg (.Fwd, .f01 :: L, R'))
step_fwd_z11_z2
    (L : List LFrame160) (o2 : ℕ) (rt2 : List RFrame160) : (evalCfg (.Fwd, L, .z1 1 :: .z2 o2 :: rt2)) [target_tm]⊢^{15} (evalCfg (.RetF, .f01 :: L, .z1 0 :: .z1 o2 :: rt2))
step_fwd_z12
    (L : List LFrame160) (rt : List RFrame160) : (evalCfg (.Fwd, L, .z1 2 :: rt)) [target_tm]⊢^{9} (evalCfg (.Fwd, .f2 0 :: L, peel0Push01 rt))
segmented_system_closed
    (s : SegState) (_ : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_TailWord.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_TailWord.v#L8): `tm'_none:  tm (q, a) = None -> tm' (g q, a) = None`
- [verify/Eqv_TailWord.v, line 36](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_TailWord.v#L36): `tm'_none:  tm (q, a) = None -> tm' (g q, a) = None`
- [verify/Eqv_v2.v, line 4310](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L4310): proved to halt together with `1RB0LE_1LC0RA_1LD0LC_0RE0LA_0RD1LF_1RB---`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A periodic background with defects.
- Tracker: simulated to: 4.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^14.0 steps (trusted).
- DeepMind states a deeper reach (10^22.0).
