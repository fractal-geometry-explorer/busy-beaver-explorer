# What others know about 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC0RC_0RA0LD_0LEHHH_0LF1LD_1LC1LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RC_1LC0RC_0RA0LD_0LEHHH_0LF1LD_1LC1LE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^12.9 steps (7 December snapshot, method not stated).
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
step_mDL_l01
    (l r : tape) : (([01] +> l) <{{3}} r) [target_tm]⊢^{2} (l <{{3}} ([10] +> r))
step_mEL_l01
    (l r : tape) : (([01] +> l) <{{4}} r) [target_tm]⊢^{2} (l <{{4}} ([10] +> r))
step_mDL_l001
    (l r : tape) : (([001] +> l) <{{3}} r) [target_tm]⊢^{3} (l <{{4}} ([100] +> r))
step_mEL_l001
    (l r : tape) : (([001] +> l) <{{4}} r) [target_tm]⊢^{3} (l <{{3}} ([010] +> r))
step_mDL_nil
    (r : tape) : (blank <{{3}} r) [target_tm]⊢^{1} (blank <{{4}} (0 >> r))
step_mEL_nil
    (r : tape) : (blank <{{4}} r) [target_tm]⊢^{3} (blank {{0}}> ([10] +> r))
step_mAR_10
    (l r : tape) : (l {{0}}> ([10] +> r)) [target_tm]⊢^{2} (([01] +> l) {{0}}> r)
step_mAR_010
    (l r : tape) : (l {{0}}> ([010] +> r)) [target_tm]⊢^{3} (([001] +> l) {{0}}> r)
step_mAR_00
    (l r : tape) : (l {{0}}> ([00] +> r)) [target_tm]⊢^{3} (l <{{3}} ([01] +> r))
step_mAR_011
    (l r : tape) : (l {{0}}> ([011] +> r)) [target_tm]⊢^{3} (([01] +> l) <{{3}} (0 >> r))
step_mAR_end1
    (l : tape) : (l {{0}}> ([1] +> blank)) [target_tm]⊢^{5} (([01] +> l) <{{3}} ([01] +> blank))
step_mAR_end01
    (l : tape) : (l {{0}}> ([01] +> blank)) [target_tm]⊢^{6} (([001] +> l) <{{3}} ([01] +> blank))
step_mAR_end011
    (l : tape) : (l {{0}}> ([011] +> blank)) [target_tm]⊢^{5} (l <{{3}} ([1] +> blank))
step_mAR_halt11
    (l r : tape) : ∃ cfg', ((l {{0}}> ([11] +> r)) [target_tm]⊢^{2} cfg') ∧ (step target_tm cfg').isNone
sweepLeft_sound
    (L : List LTok) : ∀ (isEL : Bool) (body : List (Fin 2)), StackOk L → PrefixOk (countL01 L) false (body ++ [1]) → ∃ (m' : SegMode) (body' : List (Fin 2)) (n : ℕ), ValidSeg (m', body') ∧ (if isEL then (encL L <{{4}} ((body ++ [1]) +> blank)) else (encL L <{{3}} ((body ++ [1]) +> blank))) [target_tm]⊢^{n} evalCfg (m', body')
bounce_to_mDL
    {c₀ : Cfg (Fin 2) (Fin 6)} {k : ℕ} (hk : 1 ≤ k) {body : List (Fin 2)} {L : List LTok} (h1 : c₀ [target_tm]⊢^{k} (encL L <{{3}} ((body ++ [1]) +> blank))) (hS : StackOk L) (hphi : PrefixOk (countL01 L) false (body ++ [1])) : ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
scanRight_sound
    (body : List (Fin 2)) : ∀ (p : ScanCarry) (L : List LTok), StackOk L → PrefixOk (countL01 L) false ((carryBits p ++ body) ++ [1]) → ∃ cfg', ((encL L {{0}}> (((carryBits p ++ body) ++ [1]) +> blank)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 1` | 2 | 1 of 1 cells wrong, 74,891,554 times | `step_mAR_halt11` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "No wall runs into a frozen 01 wall": does not touch the missing piece. The shape, A> 1 1, is one step before the halt, and other ways to halt exist beside it. That a halt needs a frozen 01 wall still rests on simulation.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Chaotic Ack-like Bell.
- Tracker: simulated to: 1.4e40 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^41.0 steps (trusted).
