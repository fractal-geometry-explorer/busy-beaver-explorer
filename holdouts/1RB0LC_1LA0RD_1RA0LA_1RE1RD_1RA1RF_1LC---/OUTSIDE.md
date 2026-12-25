# What others know about 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LCHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^282.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_s0
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀)
zMz
    (config : Cfg (Fin 2) (Fin 6)) : multiStep target_tm config 0 = some config
zMs
    (config : Cfg (Fin 2) (Fin 6)) (n : ℕ) : multiStep target_tm config (n + 1) = Option.bind (multiStep target_tm config n) (step target_tm)
zRp_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_mA00
    (r : tape) : (blank <{{0}} ([00] +> r)) [target_tm]⊢^{3} (blank <{{2}} ([010] +> r))
step_mC00
    (r : tape) : (blank <{{2}} ([00] +> r)) [target_tm]⊢^{5} (blank <{{0}} ([001] +> r))
step_mC10_enter
    (r : tape) : (blank <{{2}} ([01] +> r)) [target_tm]⊢^{3} (([011] +> blank) {{3}}> r)
step_D_1
    (l r : tape) : (l {{3}}> (1 >> r)) [target_tm]⊢^{1} ((1 >> l) {{3}}> r)
step_D_0001
    (l r : tape) : (l {{3}}> ([0001] +> r)) [target_tm]⊢^{4} (([0111] +> l) {{3}}> r)
step_D_010
    (l r : tape) : (l {{3}}> ([010] +> r)) [target_tm]⊢^{5} (l <{{2}} ([001] +> r))
step_D_001
    (l r : tape) : (l {{3}}> ([001] +> r)) [target_tm]⊢^{5} (l <{{2}} ([000] +> r))
step_D_0000
    (l r : tape) : (l {{3}}> ([0000] +> r)) [target_tm]⊢^{7} (l <{{2}} ([0001] +> r))
step_D_halt011
    (l r : tape) : ∃ cfg', ((l {{3}}> ([011] +> r)) [target_tm]⊢^{2} cfg') ∧ (step target_tm cfg').isNone
step_D_end1
    (l : tape) : (l {{3}}> ([1] +> blank)) [target_tm]⊢^{9} (l <{{0}} ([00001] +> blank))
step_D_end01
    (l : tape) : (l {{3}}> ([01] +> blank)) [target_tm]⊢^{5} (l <{{2}} ([001] +> blank))
step_D_end001
    (l : tape) : (l {{3}}> ([001] +> blank)) [target_tm]⊢^{5} (l <{{2}} blank)
step_D_end0001
    (l : tape) : (l {{3}}> ([0001] +> blank)) [target_tm]⊢^{11} (([0111] +> l) <{{2}} ([0001] +> blank))
step_AL_r1
    (l r : tape) : ((1 >> l) <{{0}} r) [target_tm]⊢^{1} (l <{{2}} (0 >> r))
step_CL_r1
    (l r : tape) : ((1 >> l) <{{2}} r) [target_tm]⊢^{1} (l <{{0}} (0 >> r))
step_AL_r0111
    (l r : tape) : (([0111] +> l) <{{0}} ([00] +> r)) [target_tm]⊢^{6} (l <{{0}} ([000010] +> r))
step_CL_r0111
    (l r : tape) : (([0111] +> l) <{{2}} ([00] +> r)) [target_tm]⊢^{8} (l <{{2}} ([000001] +> r))
step_AL_base
    (r : tape) : (([011] +> blank) <{{0}} ([00] +> r)) [target_tm]⊢^{5} (blank <{{2}} ([00010] +> r))
step_CL_base
    (r : tape) : (([011] +> blank) <{{2}} ([00] +> r)) [target_tm]⊢^{7} (blank <{{0}} ([00001] +> r))
step_AL_r0111_empty
    (l : tape) : (([0111] +> l) <{{0}} blank) [target_tm]⊢^{6} (l <{{0}} ([00001] +> blank))
step_CL_r0111_empty
    (l : tape) : (([0111] +> l) <{{2}} blank) [target_tm]⊢^{8} (l <{{2}} ([000001] +> blank))
step_AL_base_empty
    (([011] +> blank) <{{0}} blank) [target_tm]⊢^{5} (blank <{{2}} ([0001] +> blank))
step_CL_base_empty
    (([011] +> blank) <{{2}} blank) [target_tm]⊢^{7} (blank <{{0}} ([00001] +> blank))
sweepLeft_sound
    (L : List LTok) : ∀ (isC : Bool) (body : List (Fin 2)), countOnes (([00] ++ body) ++ [1]) + 2 * pairs00 (([00] ++ body) ++ [1]) + leadBonus body ≤ 5 * countZeros (([00] ++ body) ++ [1]) + potL L + 7 + sweepBonus isC → ∃ (m' : SegMode) (body' : List (Fin 2)) (n : ℕ), ValidSeg (m', body') ∧ (if isC then (encL L <{{2}} ((([00] ++ body) ++ [1]) +> blank)) else (encL L <{{0}} ((([00] ++ body) ++ [1]) +> blank))) [target_tm]⊢^{n} evalCfg (m', body')
sweepLeft_empty_sound
    (L : List LTok) : ∀ (isC : Bool), ∃ (m' : SegMode) (body' : List (Fin 2)) (n : ℕ), ValidSeg (m', body') ∧ (if isC then (encL L <{{2}} blank) else (encL L <{{0}} blank)) [target_tm]⊢^{n} evalCfg (m', body')
bounce_to_sweep
    {c₀ : Cfg (Fin 2) (Fin 6)} {k : ℕ} (hk : 1 ≤ k) {isC : Bool} {body : List (Fin 2)} {L : List LTok} (h1 : c₀ [target_tm]⊢^{k} (if isC then (encL L <{{2}} ((([00] ++ body) ++ [1]) +> blank)) else (encL L <{{0}} ((([00] ++ body) ++ [1]) +> blank)))) (hphi : countOnes (([00] ++ body) ++ [1]) + 2 * pairs00 (([00] ++ body) ++ [1]) + leadBonus body ≤ 5 * countZeros (([00] ++ body) ++ [1]) + potL L + 7 + sweepBonus isC) : ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
scanRight_sound
    (bound : List (Fin 2)) : ∀ (body : List (Fin 2)) (L : List LTok), body.length ≤ bound.length → countOnes (body ++ [1]) + 2 * pairs00 (body ++ [1]) ≤ 5 * countZeros (body ++ [1]) + potL L + 4 → ∃ cfg', ((encL L {{3}}> ((body ++ [1]) +> blank)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 1 1` | 2 | 1 of 2 cells wrong, 45,561 times | `step_D_halt011` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 20500](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L20500): proved to halt together with `1LB---_1RC0LC_1RD0LB_1LC0RE_1RF1RE_1RC1RA`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker note: Strange ternary counter
- Newer tracker: Others have worked on it or discussed it.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^137.7 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^259 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- DeepMind states a deeper reach (10^282.8).
