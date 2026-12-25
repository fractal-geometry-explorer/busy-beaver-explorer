# What others know about 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LC_1LA1RE_0RD0LA_HHH1LB_1LD0RF_0RE1RB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^425.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
tr_B_111
    (l r : zB) : ((1 >> l) {{1}}> (1 >> 1 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 0 >> 1 >> 1 >> l) {{1}}> r)
tr_B_0
    (l r : zB) : ((1 >> l) {{1}}> (0 >> r)) [target_tm]⊢⁺ (l <{{2}} (1 >> 1 >> r))
tr_B_0default
    (l : zB) : ((1 >> l) {{1}}> blank) [target_tm]⊢⁺ (l <{{2}} (1 >> 1 >> blank))
tr_B_10
    (l r : zB) : ((1 >> l) {{1}}> (1 >> 0 >> r)) [target_tm]⊢⁺ ((1 >> 0 >> 1 >> l) {{1}}> r)
tr_B_10default
    (l : zB) : ((1 >> l) {{1}}> (1 >> blank)) [target_tm]⊢⁺ ((0 >> 1 >> l) <{{2}} (1 >> 1 >> blank))
tr_B_110_halts
    (l : zB) : ∃ cfg', (((1 >> l) {{1}}> (1 >> 1 >> blank)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
tr_B_1101
    (l r : zB) : ((1 >> l) {{1}}> (1 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢⁺ ((0 >> 0 >> 1 >> 1 >> l) {{4}}> (1 >> r))
tr_EF_10_halts
    (l : zB) : ∃ cfg', ((((0 >> l) {{4}}> (1 >> blank)) [target_tm]⊢⁺ cfg')) ∧ (step target_tm cfg').isNone
tr_EF_11
    (l r : zB) : (l {{4}}> (1 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 0 >> l) {{1}}> r)
tr_EF_101
    (l r : zB) : (l {{4}}> (1 >> 0 >> 1 >> r)) [target_tm]⊢⁺ ((0 >> 0 >> l) {{4}}> (1 >> r))
tr_C_11
    (l r : zB) : ((1 >> 1 >> l) <{{2}} (1 >> r)) [target_tm]⊢⁺ (l <{{2}} (1 >> 0 >> 1 >> r))
tr_C_10
    (l r : zB) : ((1 >> 0 >> l) <{{2}} (1 >> r)) [target_tm]⊢⁺ ((1 >> l) {{1}}> (0 >> 1 >> r))
tr_C_01
    (l r : zB) : ((0 >> 1 >> l) <{{2}} (1 >> r)) [target_tm]⊢⁺ (l <{{2}} (1 >> 1 >> 1 >> r))
tr_C_00
    (l r : zB) : ((0 >> 0 >> l) <{{2}} (1 >> r)) [target_tm]⊢⁺ ((1 >> l) {{1}}> (1 >> 1 >> r))
step_EF_sweep
    (Rs : List RBlock) (z o : ℕ) (Ls : List LBlock) (c : ℕ) (s' : SegState) (h : stepEF Rs z o Ls c = some s') : (evalEF z o Ls c Rs) [target_tm]⊢⁺ evalCfg s'
step_EF_halts
    (Rs : List RBlock) (z o : ℕ) (Ls : List LBlock) (c : ℕ) (h : stepEF Rs z o Ls c = none) : ∃ cfg', ((evalEF z o Ls c Rs) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_B_111_step
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : (evalCfg (.mB, d, Ls, r1 + 3, Rs)) [target_tm]⊢⁺ evalCfg (.mB, 0, .mk 0 d :: Ls, r1, Rs)
evalB_drainB_reach
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : let q := drainB d Ls r1 (evalCfg (.mB, q.1, q.2.1, q.2.2.val, Rs)) [target_tm]⊢⁺ cfg') : (evalCfg (.mB, d, Ls, r1, Rs)) [target_tm]⊢⁺ cfg'
step_B_sweep
    (Rs : List RBlock) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (s' : SegState) (h : stepBSweep Rs d Ls r1 = some s') : ValidSeg s' ∧ ((evalCfg (.mB, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg s')
step_B_halts
    (Rs : List RBlock) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (h : stepBSweep Rs d Ls r1 = none) : ∃ cfg', ((evalCfg (.mB, d, Ls, r1, Rs)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_C_11_step
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : (evalCfg (.mC, d + 2, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (.mC, d, Ls, 0, .mk r1 :: Rs)
evalC_drainC_reach
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : let q := drainC d r1 Rs (evalCfg (.mC, q.1.val, Ls, q.2.1, q.2.2)) [target_tm]⊢⁺ cfg') : (evalCfg (.mC, d, Ls, r1, Rs)) [target_tm]⊢⁺ cfg'
step_C_sound
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : ValidSeg (stepC d Ls r1 Rs) ∧ ((evalCfg (.mC, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepC d Ls r1 Rs))
segmented_step_sound
    (s s' : SegState) (_ : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1 0 0` | 3 | 1 of 2 cells wrong, 14,999,860 times | `tr_EF_10_halts`, `step_EF_halts` |
| `B> 1 1 0 0` | 4 | 1 of 3 cells wrong, 11,485,657 times | `tr_B_110_halts`, `step_B_halts` |
| `E> 1 0 1 0 0` | 5 | 1 of 4 cells wrong, 3,514,229 times | `step_EF_halts` |
| `B> 1 1 0 1 0 0` | 6 | 1 of 5 cells wrong, 1,781,808 times | `step_B_halts` |
| `B> 1 1 1 1 1 0 0` | 7 | 1 of 6 cells wrong, 7,309,103 times | `step_B_halts` |
| `1 B> 1 0 1 1 0 0` | 10 | 1 of 6 cells wrong, 50 times | `step_B_halts` |
| `E> 1 0 1 0 1 0 0` | 7 | 1 of 6 cells wrong, 1,732,421 times; always the cell 6 to the right | `step_EF_halts` |
| `B> 1 1 1 1 0 1 1 0 0` | 13 | 1 of 8 cells wrong, 28 times | `step_B_halts` |

34 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1450](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1450): proved to halt together with `1LB1RC_1RA1LD_1RA0RA_1RF0LE_0LD1LB_---0LE`
- [verify/Eqv_v3.v, line 4851](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L4851): proved to halt together with `1RB1LC_1LA1RD_1LA0LA_1LF0RE_0RD1RB_---1LB`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Neighbour of a family proved to halt.
- Tracker: simulated to: 1e183 steps

## Used here

- DeepMind's step map ran here for 3,752,919,040 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 56,623,103 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^70.1 steps (native).
- Our own model ran deeper, a run that the ledger does not count: 10^347 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- DeepMind states a deeper reach (10^425.3).
