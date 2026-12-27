# What others know about 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_HHH0LD/SolutionPart3.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^5,411 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Target machine (`tm324`): `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`.
> Bisimilar anchor (`tm`): `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` (`1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`).
> Exports:
> - `tm`: anchor transition table (`1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`),
> - `tm324`: target transition table (`1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`, bridged to `target_tm` in `has_segmented_reduction.lean`),
> - `SegMode = {.even, .odd}` (2 strictly nullary constructors), `SegState = SegMode × ℕ × List (Fin 2)`,
> - `ValidSeg`: `10 * tail.length + 400 ≤ wallLen s`,
> - `segsL _ := []`, `segsR`: 2/3-region dominant-wall `[1, 1]^k` (+ `[1]` gadget for `.odd`) + `.wordRun`,
> - Constructive bilateral `segsL_nowhere_dense` and `segsR_nowhere_dense` (zero `Classical.em`),
> - `cfgHub0`, `evalCfg`, `evalCfg200`, `evalCfg200_eq_cfgHub0`, `evalCfg_eq_hub0_324`, `mkSegState`, `wallLen_mkSegState`, `segs_len_le_three`, `valid_seg_modes`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reach_B1_pairs
    ∀ (q : ℕ) (L R : tape), (mkInitCfg 2 1 L (append (List.replicate (2 * q) 1) R)) [tm324]⊢* (mkInitCfg 2 1 (append (List.replicate (2 * q) 1) L) R)
init_reach_split11
    (l r : InitRList) : (mkInitCfg 2 1 (encInitRuns l) (encInitRuns r)) [tm324]⊢* (mkInitCfg 2 1 (encInitRuns (initSplit11 l r).1) (encInitRuns (initSplit11 l r).2))
init_reach_C1_ones
    ∀ (n : ℕ) (L R : tape), (mkInitCfg 3 1 (append (List.replicate n 1) L) R) [tm324]⊢* (mkInitCfg 3 1 L (append (List.replicate n 1) R))
init_reach_split1L
    ∀ (l r : InitRList), (mkInitCfg 3 1 (encInitRuns l) (encInitRuns r)) [tm324]⊢* (mkInitCfg 3 1 (encInitRuns (initSplit1L l r).1) (encInitRuns (initSplit1L l r).2))
init_reach_Hub1_ones
    ∀ (n : ℕ) (L R : tape), (mkInitCfg 1 1 (append (List.replicate n 1) L) (ListBlank.cons 1 R)) [tm324]⊢* (mkInitCfg 1 1 L (ListBlank.cons 1 (append (List.replicate n 0) R)))
init_reach_split1To0L
    ∀ (l r : InitRList), (mkInitCfg 1 1 (encInitRuns l) (ListBlank.cons 1 (encInitRuns r))) [tm324]⊢* (mkInitCfg 1 1 (encInitRuns (initSplit1To0L l r).1) (ListBlank.cons 1 (encInitRuns (initSplit1To0L l r).2)))
init_reach_finishAt0
    (l r : InitRList) : (encInitCfg (.hub0, l, r)) [tm324]⊢* (encInitCfg (initFinishAt0 l r))
initStepD1_sound
    (ld rd : InitRList) : (encInitCfg (.modeD1, ld, rd)) [tm324]⊢⁺ (encInitCfg (initStepD1 ld rd))
init_reach_pump_one
    (q m : ℕ) (rest : InitRList) : (encInitCfg (.hub0, [], (true, 2 * q + 1) :: (false, 2) :: (true, 3) :: (false, m + 4) :: rest)) [tm324]⊢⁺ (encInitCfg (.hub0, [], (true, 2 * (q + 3) + 1) :: (false, 2) :: (true, 3) :: (false, m) :: rest))
init_reach_pump_iter
    ∀ (K q rem : ℕ) (rest : InitRList), (encInitCfg (.hub0, [], (true, 2 * q + 1) :: (false, 2) :: (true, 3) :: (false, rem + 4 * K) :: rest)) [tm324]⊢* (encInitCfg (.hub0, [], (true, 2 * (q + 3 * K) + 1) :: (false, 2) :: (true, 3) :: (false, rem) :: rest))
initTryPump_sound
    {l r : InitRList} {s' : InitState} (h : initTryPump l r = some s') : (encInitCfg (.hub0, l, r)) [tm324]⊢⁺ (encInitCfg s')
init_reaches_stepInitN
    (n : ℕ) (s' : InitState) (h : stepInitN n initStart = some s') : (init []) [tm324]⊢⁺ (encInitCfg s')
init_reaches_segmented_system_tm324
    (init []) [tm324]⊢⁺ evalCfg s₀
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
stepInitBase_sound
    {s s' : InitState} (h : stepInitBase s = some s') : (encInitCfg s) [tm324]⊢⁺ (encInitCfg s')
stepInit_sound
    {s s' : InitState} (h : stepInit s = some s') : (encInitCfg s) [tm324]⊢⁺ (encInitCfg s')
stepInitN_sound
    ∀ (n : ℕ) (s s' : InitState), stepInitN n s = some s' → (encInitCfg s) [tm324]⊢* (encInitCfg s')
wb_sweep_B1_pairs
    ∀ (q : ℕ) (L R : zB), (mkCfgB 1 1 L (([1] ^ (2 * q)) +> R)) [tm]⊢* mkCfgB 1 1 (([1] ^ (2 * q)) +> L) R
wb_sweep_C1_ones
    ∀ (n : ℕ) (L R : zB), (mkCfgB 2 1 (([1] ^ n) +> L) R) [tm]⊢* mkCfgB 2 1 L (([1] ^ n) +> R)
wb_sweep_Hub1_ones
    ∀ (n : ℕ) (L R : zB), (mkCfgB 0 1 (([1] ^ n) +> L) (1 >> R)) [tm]⊢* mkCfgB 0 1 L (1 >> (([0] ^ n) +> R))
wb_wall_C1_exit
    (a : ℕ) (R : zB) : (mkCfgB 2 1 (([1] ^ a) +> default) R) [tm]⊢⁺ mkCfgB 0 0 default (([1] ^ (a + 2)) +> R)
wb_hub1_zero_step
    (L R : zB) : (mkCfgB 0 1 (0 >> L) (1 >> 0 >> 0 >> R)) [tm]⊢⁺ mkCfgB 2 1 (([1] ^ 3) +> L) (1 >> R)
wb_wall_hub1_1_exit
    (a : ℕ) (R : zB) : (mkCfgB 0 1 (([1] ^ (a + 2)) +> default) (1 >> R)) [tm]⊢⁺ mkCfgB 0 0 default (([1] ^ 6) +> (([0] ^ a) +> R))
wb_pumpL0_step
    (q : ℕ) (R : zB) : (mkCfgB 0 0 default (([1] ^ (2 * q + 2)) +> (([0] ^ 3) +> (([1] ^ 4) +> (([0] ^ 4) +> R))))) [tm]⊢⁺ mkCfgB 0 0 default (([1] ^ (2 * (q + 3) + 2)) +> (([0] ^ 3) +> (([1] ^ 4) +> R)))
wb_pumpL0_iter
    ∀ (K q : ℕ) (R : zB), (mkCfgB 0 0 default (([1] ^ (2 * q + 2)) +> (([0] ^ 3) +> (([1] ^ 4) +> (([0] ^ (4 * K)) +> R))))) [tm]⊢* mkCfgB 0 0 default (([1] ^ (2 * (q + 3 * K) + 2)) +> (([0] ^ 3) +> (([1] ^ 4) +> R)))
wb_hub0_1_6_zeros_pump
    (K rem : ℕ) (R : zB) : (mkCfgB 0 0 default (([1] ^ 6) +> (([0] ^ (4 * K + rem + 4)) +> R))) [tm]⊢⁺ mkCfgB 0 0 default (([1] ^ (6 * K + 6)) +> (([0] ^ 3) +> (([1] ^ 4) +> (([0] ^ rem) +> R))))
phase2_left_unwind_nil
    (a S : ℕ) (ha : 10 ≤ a) (A : ℕ) (R : List (Fin 2)) (hspan : spanBuf [] A + R.length ≤ a + S + 4) (hA : a - 1 ≤ A) : ∃ cfg', ((mkCfgB 0 1 (encBuf [] A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
phase2_left_unwind
    (a S : ℕ) (ha : 10 ≤ a) (buf : List ℕ) (A : ℕ) (R : List (Fin 2)) (hspan : spanBuf buf A + R.length ≤ a + S + 4) (hinv : (buf = [] ∧ a - 1 ≤ A) ∨ (∃ k bs, buf = k :: bs ∧ a ≤ A ∧ GoodBuf bs ∧ (2 ≤ k ∨ (k = 0 ∧ ∃ r', R = 1 :: 1 :: 1 :: r')))) : ∃ cfg', ((mkCfgB 0 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
wb_finishAt0_from_buf
    (a S : ℕ) (ha : 10 ≤ a) (buf : List ℕ) (A : ℕ) (r' : List (Fin 2)) (hA : a ≤ A) (hbuf : buf = [] ∨ (∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs)) (hspan_direct : buf = [] → r'.length ≤ S) (hspan_p2 : buf ≠ [] → spanBuf buf A + r'.length + 1 ≤ a + S + 4) : ∃ cfg', ((mkCfgB 0 0 (encBuf buf A) (0 >> (r' +> default))) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
phase1_right_walk
    (a S : ℕ) (ha : 10 ≤ a) (bound : List (Fin 2)) : (∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)), R.length ≤ bound.length → a ≤ A → spanBuf buf A + R.length ≤ a + S → (buf = [] ∨ ∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs) → ∃ cfg', ((mkCfgB 0 0 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg') ∧ (∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)), R.length ≤ bound.length → a ≤ A → spanBuf buf A + R.length ≤ a + S → GoodBuf buf → ∃ cfg', ((mkCfgB 3 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg')
wall_bounce_sound
    (a : ℕ) (tail : List (Fin 2)) (ha : 10 ≤ a) : ∃ cfg', ((cfgHub0 default (([1] ^ a) +> (tail +> default))) [tm]⊢⁺ cfg') ∧ ((∃ a' tail', ((a + 3 ≤ a' ∧ tail'.length ≤ tail.length) ∨ (3 * a ≤ 2 * a' + 18 ∧ tail'.length ≤ tail.length + 14)) ∧ cfg' = cfgHub0 default (([1] ^ a') +> (tail' +> default))) ∨ (step tm cfg').isNone)
multiStep_succ_eq
    (M : Machine (Fin 2) (Fin 6)) (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) : multiStep M c (n + 1) = (step M c).bind (fun c' => multiStep M c' n)
multiStep_add_eq
    (M : Machine (Fin 2) (Fin 6)) (c c1 c2 : Cfg (Fin 2) (Fin 6)) (m n : ℕ) (h1 : multiStep M c m = some c1) (h2 : multiStep M c1 n = some c2) : multiStep M c (m + n) = some c2
multiStep_split3
    (M : Machine (Fin 2) (Fin 6)) (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) : multiStep M c (k + 3) = (multiStep M c 3).bind (fun c3 => multiStep M c3 k)
tm_multiStep_to_tm324
    ∀ n c₁ c₂, c₁.q ≠ some 5 → c₂.q ≠ some 4 → c₂.q ≠ some 5 → multiStep tm c₁ n = some c₂ → multiStep tm324 (mapCfg200To324 c₁) n = some (mapCfg200To324 c₂)
tm_halt_to_tm324
    ∀ n c₁ ch, 0 < n → c₁.q ≠ some 5 → multiStep tm c₁ n = some ch → (step tm ch).isNone → ∃ ch', ((mapCfg200To324 c₁) [tm324]⊢⁺ ch') ∧ (step tm324 ch').isNone
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
phase2_left_unwind_aux
    (a S : ℕ) (ha : 10 ≤ a) (bound : List ℕ) : ∀ (buf : List ℕ) (A : ℕ) (R : List (Fin 2)), buf.length ≤ bound.length → spanBuf buf A + R.length ≤ a + S + 4 → ((buf = [] ∧ a - 1 ≤ A) ∨ (∃ k bs, buf = k :: bs ∧ a ≤ A ∧ GoodBuf bs ∧ (2 ≤ k ∨ (k = 0 ∧ ∃ r', R = 1 :: 1 :: 1 :: r')))) → ∃ cfg', ((mkCfgB 0 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
segmented_system_closed
    ∀ s, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

- No tape obtained from: `tm_halt_to_tm324`, `tm_halt_to_target`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10280](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10280): proved to halt together with `1LB1RD_1LC1LB_1RA0RF_1RC0RE_1RD1LC_---0LB`
- [verify/Eqv_v3.v, line 11997](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L11997): proved to halt together with `1LB0LE_1LC1LF_1RD1LA_1RB1RD_1LA1RB_---0RE`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m70](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m70)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m86](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m86) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 1.2e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^11,817,000 steps (native).
