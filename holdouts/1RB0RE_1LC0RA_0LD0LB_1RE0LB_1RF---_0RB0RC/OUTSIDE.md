# What others know about 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RFHHH_0RB0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RFHHH_0RB0RC.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^16,421 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
reach_C0_10_one
    (l r : List (Fin 2)) : ReachesIn anchor_tm 2 (mkCfg stC 0 (1 :: 0 :: l) r) (mkCfg stC 0 l (0 :: 1 :: r))
reach_C0_010_one
    (l r : List (Fin 2)) : ReachesIn anchor_tm 3 (mkCfg stC 0 (0 :: 1 :: 0 :: l) r) (mkCfg stC 0 l (0 :: 0 :: 1 :: r))
reach_C1_01_one
    (l r : List (Fin 2)) : ReachesIn anchor_tm 2 (mkCfg stC 1 l (0 :: 1 :: r)) (mkCfg stC 1 (1 :: 0 :: l) r)
reach_A0_10_one
    (l r : List (Fin 2)) : ReachesIn anchor_tm 4 (mkCfg stA 0 l (1 :: 0 :: r)) (mkCfg stA 0 (1 :: 1 :: l) r)
reach_C0_10_rep
    ∀ (n : ℕ) (l r : List (Fin 2)), ReachesIn anchor_tm (2 * n) (mkCfg stC 0 (repWord [10] n l) r) (mkCfg stC 0 l (repWord [01] n r))
reach_C0_010_rep
    ∀ (n : ℕ) (l r : List (Fin 2)), ReachesIn anchor_tm (3 * n) (mkCfg stC 0 (repWord [010] n l) r) (mkCfg stC 0 l (repWord [001] n r))
reach_sweepLGo
    ∀ (L : List Tok) (st : Fin 4) (acc : ℕ) (R : List Tok) (c0 : Cfg (Fin 2) (Fin 6)), ReachesIn anchor_tm acc c0 (mkCfg stC 0 (bufLBits st ++ expand L) (expand R)) → acc ≤ (sweepLGo st acc L R).1 ∧ ReachesIn anchor_tm (sweepLGo st acc L R).1 c0 (mkCfg stC 0 (expand (sweepLGo st acc L R).2.1) (expand (sweepLGo st acc L R).2.2))
split01RZ_spec
    ∀ (l : List (Fin 2)) (zs : List ℕ), (∃ qL, runDFA stepL l = some qL ∧ isHubL qL = true) → ((mkCfg stC 1 l (encZ zs)) [anchor_tm]⊢* mkCfg stC 1 (split01RZ l zs).1 (encZ (split01RZ l zs).2)) ∧ (∃ qL', runDFA stepL (split01RZ l zs).1 = some qL' ∧ isHubL qL' = true) ∧ (∀ zt, (split01RZ l zs).2 ≠ 1 :: zt)
enc_multiStep_conj_eq
    {M' M : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} (h : TableIso M' M σ) (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) : multiStep M' (conjCfg σ c) n = (multiStep M c n).map (conjCfg σ)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
anchor_segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((anchor_evalCfg s) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m38](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m38) (8 files name this machine)

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 2.
- Newer tracker: Someone reported a proof. We have not verified it.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^50,000,000 steps (native).
