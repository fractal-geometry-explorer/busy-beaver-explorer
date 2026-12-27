# What others know about 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_HHH0LE/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^5,480 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Machine: `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` (`m_1rb1rf_1lc1rd_1la1lc_1ra0re_1rd1la_hhh0le`).
> Exports:
> - `tm`: transition table (bridged to `target_tm` in `has_segmented_reduction.lean`),
> - `SegMode = {.even, .odd}` (2 strictly nullary constructors), `SegState = SegMode × ℕ × List (Fin 2)`,
> - `ValidSeg`: `10 * tail.length + 400 ≤ wallLen s`,
> - `segsL _ := []`, `segsR`: 2/3-region dominant-wall `[1, 1]^k` (+ `[1]` gadget for `.odd`) + `.wordRun`,
> - Constructive bilateral `segsL_nowhere_dense` and `segsR_nowhere_dense` (zero `Classical.em`),
> - `cfgHub0`, `evalCfg`, `evalCfg_eq_cfgHub0`, `mkSegState`, `wallLen_mkSegState`, `segs_len_le_three`, `valid_seg_modes`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reach_B1_pairs
    ∀ (q : ℕ) (L R : tape), (mkInitCfg 1 1 L (append (List.replicate (2 * q) 1) R)) [tm]⊢* (mkInitCfg 1 1 (append (List.replicate (2 * q) 1) L) R)
init_reach_split11
    (l r : InitRList) : (mkInitCfg 1 1 (encInitRuns l) (encInitRuns r)) [tm]⊢* (mkInitCfg 1 1 (encInitRuns (initSplit11 l r).1) (encInitRuns (initSplit11 l r).2))
init_reach_C1_ones
    ∀ (n : ℕ) (L R : tape), (mkInitCfg 2 1 (append (List.replicate n 1) L) R) [tm]⊢* (mkInitCfg 2 1 L (append (List.replicate n 1) R))
init_reach_split1L
    ∀ (l r : InitRList), (mkInitCfg 2 1 (encInitRuns l) (encInitRuns r)) [tm]⊢* (mkInitCfg 2 1 (encInitRuns (initSplit1L l r).1) (encInitRuns (initSplit1L l r).2))
init_reach_Hub1_ones
    ∀ (n : ℕ) (L R : tape), (mkInitCfg 0 1 (append (List.replicate n 1) L) (ListBlank.cons 1 R)) [tm]⊢* (mkInitCfg 0 1 L (ListBlank.cons 1 (append (List.replicate n 0) R)))
init_reach_split1To0L
    ∀ (l r : InitRList), (mkInitCfg 0 1 (encInitRuns l) (ListBlank.cons 1 (encInitRuns r))) [tm]⊢* (mkInitCfg 0 1 (encInitRuns (initSplit1To0L l r).1) (ListBlank.cons 1 (encInitRuns (initSplit1To0L l r).2)))
init_reach_finishAt0
    (l r : InitRList) : (encInitCfg (.hub0, l, r)) [tm]⊢* (encInitCfg (initFinishAt0 l r))
initStepD1_sound
    (ld rd : InitRList) : (encInitCfg (.modeD1, ld, rd)) [tm]⊢⁺ (encInitCfg (initStepD1 ld rd))
init_reach_pump_one
    (q m : ℕ) (rest : InitRList) : (encInitCfg (.hub0, [], (true, 2 * q + 1) :: (false, 2) :: (true, 3) :: (false, m + 4) :: rest)) [tm]⊢⁺ (encInitCfg (.hub0, [], (true, 2 * (q + 3) + 1) :: (false, 2) :: (true, 3) :: (false, m) :: rest))
init_reach_pump_iter
    ∀ (K q rem : ℕ) (rest : InitRList), (encInitCfg (.hub0, [], (true, 2 * q + 1) :: (false, 2) :: (true, 3) :: (false, rem + 4 * K) :: rest)) [tm]⊢* (encInitCfg (.hub0, [], (true, 2 * (q + 3 * K) + 1) :: (false, 2) :: (true, 3) :: (false, rem) :: rest))
initTryPump_sound
    {l r : InitRList} {s' : InitState} (h : initTryPump l r = some s') : (encInitCfg (.hub0, l, r)) [tm]⊢⁺ (encInitCfg s')
init_reaches_stepInitN
    (n : ℕ) (s' : InitState) (h : stepInitN (n + 1) initStart = some s') : (init []) [tm]⊢⁺ (encInitCfg s')
init_reaches_segmented_system_tm
    (init []) [tm]⊢⁺ evalCfg s₀
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
stepInitBase_sound
    {s s' : InitState} (h : stepInitBase s = some s') : (encInitCfg s) [tm]⊢⁺ (encInitCfg s')
stepInit_sound
    {s s' : InitState} (h : stepInit s = some s') : (encInitCfg s) [tm]⊢⁺ (encInitCfg s')
stepInitN_sound
    ∀ (n : ℕ) (s s' : InitState), stepInitN n s = some s' → (encInitCfg s) [tm]⊢* (encInitCfg s')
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
phase2_base
    (a S : ℕ) (ha : 10 ≤ a) (A : ℕ) (R : List (Fin 2)) (hspan : spanBuf [] A + R.length ≤ a + S + 4) (hA : a - 1 ≤ A) : ∃ cfg', ((mkCfgB 0 1 (encBuf [] A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
phase2_left_unwind
    (a S : ℕ) (ha : 10 ≤ a) (buf : List ℕ) (A : ℕ) (R : List (Fin 2)) (hspan : spanBuf buf A + R.length ≤ a + S + 4) (hinv : (buf = [] ∧ a - 1 ≤ A) ∨ (∃ k bs, buf = k :: bs ∧ a ≤ A ∧ GoodBuf bs ∧ (2 ≤ k ∨ (k = 0 ∧ ∃ r', R = 1 :: 1 :: 1 :: r')))) : ∃ cfg', ((mkCfgB 0 1 (encBuf buf A) (R +> default)) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
wb_finishAt0_from_buf
    (a S : ℕ) (ha : 10 ≤ a) (buf : List ℕ) (A : ℕ) (r' : List (Fin 2)) (hA : a ≤ A) (hbuf : buf = [] ∨ (∃ k bs, buf = k :: bs ∧ 1 ≤ k ∧ GoodBuf bs)) (hspan_direct : buf = [] → r'.length ≤ S) (hspan_p2 : buf ≠ [] → spanBuf buf A + r'.length + 1 ≤ a + S + 4) : ∃ cfg', ((mkCfgB 0 0 (encBuf buf A) (0 >> (r' +> default))) [tm]⊢⁺ cfg') ∧ WallTarget a S cfg'
wall_bounce_sound
    (a : ℕ) (tail : List (Fin 2)) (ha : 10 ≤ a) : ∃ cfg', ((cfgHub0 default (([1] ^ a) +> (tail +> default))) [tm]⊢⁺ cfg') ∧ ((∃ a' tail', ((a + 3 ≤ a' ∧ tail'.length ≤ tail.length) ∨ (3 * a ≤ 2 * a' + 18 ∧ tail'.length ≤ tail.length + 14)) ∧ cfg' = cfgHub0 default (([1] ^ a') +> (tail' +> default))) ∨ (step tm cfg').isNone)
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    ∀ s, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 12015](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L12015): proved to halt together with `1LB0LF_1RC1LD_1RA1RC_1LA0LE_1LD1RA_---0RC`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m70](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m70) (11 files name this machine)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m86](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m86) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Tracker note: Simulated to 10^4600 steps, code with log reduction
- Newer tracker: Others have worked on it or discussed it.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^11,817,000 steps (native).
