# What others know about 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof:** halts, by Alex Gu (Coq): https://github.com/ccz181078/busycoq/pull/172 (open). Compiled here on 29 December 2026. The machine was already decided here; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH/Part2.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH/Part1.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part3.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH/Part3.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH/Part0.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part4.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RDHHH/Part4.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^61.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 28 longer or further statements are only in the file.

```text
init_reaches_word_system
    ((init []) [target_tm]⊢⁺ evalCfg s0)
init_reaches_s0_tm
    ((init []) [tm]⊢^{84} evalCfg s0)
word_run_step_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
tryHubEra_spec
    (L : List LTok) (R : List RTok) {s' : State} {c : ℕ} (h : tryHubEra L R = some (s', c)) : 0 < c ∧ ReachesIn tm c (encode (.sEL1, L, R)) (encode s')
trySubhubEra_spec
    (L : List LTok) (R : List RTok) {s' : State} {c : ℕ} (h : trySubhubEra L R = some (s', c)) : 0 < c ∧ ReachesIn tm c (encode (.sARB, L, R)) (encode s')
sweepARBGo_spec
    ∀ (R : List RTok) (acc : ℕ) (L : List LTok), ∃ d : ℕ, (sweepARBGo acc L R).1 = acc + d ∧ ReachesIn tm d (encode (.sARB, L, R)) (encode (.sARB, (sweepARBGo acc L R).2.1, (sweepARBGo acc L R).2.2))
sweepEL1R14Go_spec
    ∀ (L : List LTok) (acc : ℕ) (R : List RTok), ∃ d : ℕ, (sweepEL1R14Go acc L R).1 = acc + d ∧ ReachesIn tm d (baseEncode (.sEL1, toBaseL L, .r1 4 :: toBaseR R)) (baseEncode (.sEL1, toBaseL (sweepEL1R14Go acc L R).2.1, .r1 4 :: toBaseR (sweepEL1R14Go acc L R).2.2))
sweepEL1Top10Go_spec
    ∀ (L : List LTok) (acc : ℕ) (R : List RTok), ∃ d : ℕ, (sweepEL1Top10Go acc L R).1 = acc + d ∧ ReachesIn tm d (baseEncode (.sEL1, (1, 0) :: toBaseL L, toBaseR R)) (baseEncode (.sEL1, (1, 0) :: toBaseL (sweepEL1Top10Go acc L R).2.1, toBaseR (sweepEL1Top10Go acc L R).2.2))
tryEL1R14Sweep_spec
    (L : List LTok) (R : List RTok) {s' : State} {c : ℕ} (h : tryEL1R14Sweep L R = some (s', c)) : 0 < c ∧ ReachesIn tm c (encode (.sEL1, L, R)) (encode s')
tryEL1Sweeps_spec
    (L : List LTok) (R : List RTok) {s' : State} {c : ℕ} (h : tryEL1Sweeps L R = some (s', c)) : 0 < c ∧ ReachesIn tm c (encode (.sEL1, L, R)) (encode s')
stepFast_spec
    (s : State) : match stepFast s with | some (s', c) => 0 < c ∧ ReachesIn tm c (encode s) (encode s') | none => ∃ cfg', ReachesStar tm (encode s) cfg' ∧ (step tm cfg').isNone
runBatchAux_spec
    ∀ (k : ℕ) (s : State) (acc : ℕ), ∃ d : ℕ, (runBatchAux k s acc).2 = acc + d ∧ ReachesIn tm d (encode s) (encode (runBatchAux k s acc).1)
base_sEL1_nil
    (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sEL1, [], bR)) (baseEncode (.sARA, [], bR))
base_sEL1_0_0
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 3 (baseEncode (.sEL1, (0, 0) :: bL, bR)) (baseEncode (.sARB, push0L bL, bR))
base_sEL1_0_succ
    (o : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 3 (baseEncode (.sEL1, (0, o + 1) :: bL, bR)) (baseEncode (.sARB, (0, o) :: bL, bR))
base_sEL1_succ
    (z o : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sEL1, (z + 1, o) :: bL, bR)) (baseEncode (.sARA, (z, o) :: bL, bR))
base_sARA_nil
    (bR : BaseR) : ReachesIn tm 6 (baseEncode (.sARA, [], bR)) (baseEncode (.sARB, [(0, 0)], bR))
base_sARA_0_0
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 4 (baseEncode (.sARA, (0, 0) :: bL, bR)) (baseEncode (.sDL 2, bL, bR))
base_sARA_0_1
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sARA, (0, 1) :: bL, bR)) (baseEncode (.sHalt, push0L bL, bR))
base_sARA_0_succ2
    (o : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sARA, (0, o + 2) :: bL, bR)) (baseEncode (.sHalt, (0, o) :: bL, bR))
base_sARA_succ
    (z o : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 6 (baseEncode (.sARA, (z + 1, o) :: bL, bR)) (baseEncode (.sARB, push1L ((z, o) :: bL), bR))
base_sARB_nil
    (bL : BaseL) : ReachesIn tm 6 (baseEncode (.sARB, bL, [])) (baseEncode (.sEL1, bL, [.r2]))
base_sARB_r2_clean
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 7 (baseEncode (.sARB, bL, .r2 :: bR)) (baseEncode (.sARB, (1, 0) :: bL, bR))
base_sARB_r3_clean
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 8 (baseEncode (.sARB, bL, .r3 :: bR)) (baseEncode (.sARB, (2, 0) :: bL, bR))
base_sARB_r1_0
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 6 (baseEncode (.sARB, bL, .r1 0 :: bR)) (baseEncode (.sARB, push1L (push0L bL), bR))
base_sARB_r1_1
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 6 (baseEncode (.sARB, bL, .r1 1 :: bR)) (baseEncode (.sEL1, bL, .r3 :: bR))
base_sARB_r1_s2
    (z : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 6 (baseEncode (.sARB, bL, .r1 (z + 2) :: bR)) (baseEncode (.sEL1, bL, .r2 :: .r1 z :: bR))
base_sDL_nil
    (k : ℕ) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sDL k, [], bR)) (baseEncode (.sEL1, [], .r1 k :: bR))
base_sDL_0_0
    (k : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sDL k, (0, 0) :: bL, bR)) (baseEncode (.sDL (k + 1), push0L bL, bR))
base_sDL_0_succ
    (k o : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sDL k, (0, o + 1) :: bL, bR)) (baseEncode (.sDL (k + 1), (0, o) :: bL, bR))
base_sDL_succ
    (k z o : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sDL k, (z + 1, o) :: bL, bR)) (baseEncode (.sEL1, (z, o) :: bL, .r1 k :: bR))
sDL_push0L_step
    (k : ℕ) (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sDL k, push0L bL, bR)) (baseEncode (.sEL1, bL, .r1 k :: bR))
sDL_sweep_0_o
    ∀ (o k : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (o + 1) (baseEncode (.sDL k, (0, o) :: bL, bR)) (baseEncode (.sDL (k + o + 1), push0L bL, bR))
sARB_one_P
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 13 (baseEncode (.sARB, bL, .r2 :: .r1 0 :: bR)) (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, bR))
sARB_sweep_P
    ∀ (n : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (13 * n) (baseEncode (.sARB, bL, repP n bR)) (baseEncode (.sARB, repQ n bL, bR))
sARB_sweep_r3
    ∀ (n : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (8 * n) (baseEncode (.sARB, bL, repCons .r3 n bR)) (baseEncode (.sARB, repCons (2, 0) n bL, bR))
sEL1_r1_4_one_Q
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 37 (baseEncode (.sEL1, (0, 0) :: (1, 0) :: bL, .r1 4 :: bR)) (baseEncode (.sEL1, bL, .r1 4 :: .r2 :: .r1 0 :: bR))
sEL1_r1_4_sweep_Q
    ∀ (n : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (37 * n) (baseEncode (.sEL1, repQ n bL, .r1 4 :: bR)) (baseEncode (.sEL1, bL, .r1 4 :: repP n bR))
era_top_turn_34
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 34 (baseEncode (.sARB, (2, 0) :: bL, .r1 3 :: bR)) (baseEncode (.sEL1, bL, .r1 4 :: .r3 :: bR))
sEL1_r1_4_20_Q_prefix39
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 39 (baseEncode (.sEL1, (2, 0) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR)) (baseEncode (.sARB, (2, 0) :: bL, .r1 3 :: .r2 :: .r1 0 :: bR))
sEL1_r1_4_20_Q
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 73 (baseEncode (.sEL1, (2, 0) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR)) (baseEncode (.sEL1, bL, .r1 4 :: .r3 :: .r2 :: .r1 0 :: bR))
sEL1_10_one_Q
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 7 (baseEncode (.sEL1, (1, 0) :: (0, 0) :: (1, 0) :: bL, bR)) (baseEncode (.sEL1, (1, 0) :: bL, .r1 3 :: bR))
sEL1_10_sweep_Q
    ∀ (n : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (7 * n) (baseEncode (.sEL1, (1, 0) :: repQ n bL, bR)) (baseEncode (.sEL1, (1, 0) :: bL, repCons (.r1 3) n bR))
sEL1_10_one_20
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 6 (baseEncode (.sEL1, (1, 0) :: (2, 0) :: bL, bR)) (baseEncode (.sEL1, (1, 0) :: bL, .r1 2 :: bR))
sEL1_10_sweep_20
    ∀ (n : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (6 * n) (baseEncode (.sEL1, (1, 0) :: repCons (2, 0) n bL, bR)) (baseEncode (.sEL1, (1, 0) :: bL, repCons (.r1 2) n bR))
sEL1_10_10_one_Q
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 15 (baseEncode (.sEL1, (1, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: bL, bR)) (baseEncode (.sEL1, (1, 0) :: (1, 0) :: bL, .r2 :: .r1 0 :: bR))
sEL1_10_10_sweep_Q
    ∀ (n : ℕ) (bL : BaseL) (bR : BaseR), ReachesIn tm (15 * n) (baseEncode (.sEL1, (1, 0) :: (1, 0) :: repQ n bL, bR)) (baseEncode (.sEL1, (1, 0) :: (1, 0) :: bL, repP n bR))
universal_bounce_core
    ∀ (ms : List ℕ), ValidMids ms → ∀ (A : ℕ), 1 ≤ A → ∀ (L : BaseL) (tailR : BaseR), ReachesIn tm (50 * (A + ms.sum) + 44 * ms.length + 42) (baseEncode (.sARB, L, repP A (.r3 :: encBlocks ms (.r1 3 :: tailR)))) (baseEncode (.sEL1, L, .r1 4 :: repP (coreOut A ms).1 (.r3 :: encBlocks (coreOut A ms).2 tailR)))
era_hub_entry_16
    (bR : BaseR) : ReachesIn tm 16 (baseEncode (.sEL1, [], .r1 2 :: bR)) (baseEncode (.sARB, [], .r2 :: .r1 0 :: bR))
era_hub_exit_35
    (bR : BaseR) : ReachesIn tm 35 (baseEncode (.sEL1, [], .r1 4 :: bR)) (baseEncode (.sEL1, [], .r1 2 :: .r2 :: .r1 0 :: bR))
era_subhub_reflect_47
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 47 (baseEncode (.sEL1, (0, 1) :: (0, 0) :: (1, 0) :: bL, .r1 4 :: bR)) (baseEncode (.sARB, (0, 1) :: bL, .r2 :: .r1 0 :: .r2 :: .r1 0 :: bR))
hub_one_bounce
    (a : ℕ) (ms : List ℕ) (hValid : ValidMids ms) (tailR : BaseR) : ReachesIn tm (50 * (a + ms.sum) + 44 * ms.length + 143) (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (.r1 3 :: tailR)))) (baseEncode (.sEL1, [], .r1 2 :: repP (bounceOut 1 a ms).1 (.r3 :: encBlocks (bounceOut 1 a ms).2 tailR)))
hub_multi_bounce
    ∀ (c : ℕ) (a : ℕ) (ms : List ℕ), ValidMids ms → ∀ (tailR : BaseR), ReachesIn tm (c * (50 * (a + ms.sum) + 44 * ms.length + 93) + 50 * c * c) (baseEncode (.sEL1, [], .r1 2 :: repP a (.r3 :: encBlocks ms (repCons (.r1 3) c tailR)))) (baseEncode (.sEL1, [], .r1 2 :: repP (bounceOut c a ms).1 (.r3 :: encBlocks (bounceOut c a ms).2 tailR)))
subhub_one_bounce
    (a : ℕ) (ha : 1 ≤ a) (ms : List ℕ) (hValid : ValidMids ms) (tailL : BaseL) (tailR : BaseR) : ReachesIn tm (50 * (a + ms.sum) + 44 * ms.length + 89) (baseEncode (.sARB, (0, 1) :: (0, 0) :: (1, 0) :: tailL, repP a (.r3 :: encBlocks ms (.r1 3 :: tailR)))) (baseEncode (.sARB, (0, 1) :: tailL, repP (bounceOut 1 a ms).1 (.r3 :: encBlocks (bounceOut 1 a ms).2 tailR)))
subhub_multi_bounce
    ∀ (k : ℕ) (a : ℕ), 1 ≤ a → ∀ (ms : List ℕ), ValidMids ms → ∀ (uRem cRem : ℕ) (tailL : BaseL) (tailR : BaseR), ReachesIn tm (k * (50 * (a + ms.sum) + 44 * ms.length + 39) + 50 * k * k) (baseEncode (.sARB, (0, 1) :: repQ (k + uRem) tailL, repP a (.r3 :: encBlocks ms (repCons (.r1 3) (k + cRem) tailR)))) (baseEncode (.sARB, (0, 1) :: repQ uRem tailL, repP (bounceOut k a ms).1 (.r3 :: encBlocks (bounceOut k a ms).2 (repCons (.r1 3) cRem tailR))))
sEL1_push0L_step
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 1 (baseEncode (.sEL1, push0L bL, bR)) (baseEncode (.sARA, bL, bR))
sARB_01_r13_entry
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 28 (baseEncode (.sARB, (0, 0) :: (1, 0) :: bL, (.r1 3) :: bR)) (baseEncode (.sEL1, (1, 0) :: bL, (.r1 2) :: .r3 :: bR))
sARB_01_r13_exit
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 8 (baseEncode (.sEL1, (1, 0) :: (0, 1) :: bL, bR)) (baseEncode (.sEL1, bL, (.r1 4) :: bR))
sEL1_01_20_r1_4
    (bL : BaseL) (bR : BaseR) : ReachesIn tm 47 (baseEncode (.sEL1, (0, 1) :: (2, 0) :: bL, (.r1 4) :: bR)) (baseEncode (.sARB, (0, 0) :: bL, .r2 :: (.r1 0) :: .r2 :: (.r1 0) :: bR))
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 6330](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L6330): proved to halt together with `1RB---_1LC0LB_0LD0RC_1RE1LA_1RF1LB_1LE1LC`
- [verify/Eqv_v2.v, line 15510](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L15510): proved to halt together with `1LB1LC_1RA1LE_0LD0RC_1RB1LF_1LC0LE_1RE---`
- [verify/Eqv_v3.v, line 3519](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L3519): proved to halt together with `1LB0RF_1LC1RD_1RB1RE_1RE0RD_0RA0LE_0RD---`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m78](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m78) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 2.8e78 steps

## Used here

- DeepMind's word-run map ran here for 2,700,000 macro steps (5 December), no halt.
- Deepest run in our ledger: 10^86.0 steps (native).
