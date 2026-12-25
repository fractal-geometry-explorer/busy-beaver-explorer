# What others know about 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_1RCHHH_0LD1RD_0RA0RE_0RF1RC_1LF0LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^86.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
tr_C_00
    (l r : zB) : ((1 >> l) {{2}}> (0 >> 0 >> r)) [target_tm]⊢⁺ (l <{{5}} (1 >> 1 >> 1 >> r))
tr_C_01
    (l r : zB) : ((1 >> l) {{2}}> (0 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> l) {{2}}> r)
tr_C_0default
    (l : zB) : ((1 >> l) {{2}}> blank) [target_tm]⊢⁺ (l <{{5}} (1 >> 1 >> 1 >> blank))
tr_C_111
    (l r : zB) : ((1 >> l) {{2}}> (1 >> 1 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 0 >> 1 >> 1 >> l) {{2}}> r)
tr_C_1100
    (l r : zB) : ((1 >> l) {{2}}> (1 >> 1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> l) <{{5}} (1 >> 1 >> 1 >> r))
tr_C_1101
    (l r : zB) : ((1 >> l) {{2}}> (1 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> 1 >> l) {{2}}> r)
tr_C_110default
    (l : zB) : ((1 >> l) {{2}}> (1 >> 1 >> blank)) [target_tm]⊢⁺ ((1 >> 1 >> l) <{{5}} (1 >> 1 >> 1 >> blank))
tr_C_101
    (l r : zB) : ((1 >> l) {{2}}> (1 >> 0 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> 1 >> 1 >> l) {{2}}> r)
tr_C_1default
    (l : zB) : ((1 >> l) {{2}}> (1 >> blank)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> 1 >> l) {{2}}> blank)
tr_C_1000
    (l r : zB) : ((1 >> l) {{2}}> (1 >> 0 >> 0 >> 0 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> 1 >> l) {{2}}> r)
tr_C_1001_halts
    (l r : zB) : ∃ cfg', (((1 >> l) {{2}}> (1 >> 0 >> 0 >> 1 >> r)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
tr_F_0
    (l r : zB) : ((0 >> l) <{{5}} r) [target_tm]⊢⁺ (l <{{5}} (1 >> r))
tr_F_1
    (l r : zB) : ((1 >> l) <{{5}} r) [target_tm]⊢⁺ (l <{{0}} (0 >> r))
tr_F_01
    (l r : zB) : ((0 >> 1 >> l) <{{5}} r) [target_tm]⊢⁺ (l <{{0}} (0 >> 1 >> r))
tr_F_001
    (l r : zB) : ((0 >> 0 >> 1 >> l) <{{5}} r) [target_tm]⊢⁺ (l <{{0}} (0 >> 1 >> 1 >> r))
tr_A_1
    (l r : zB) : ((1 >> l) <{{0}} (0 >> r)) [target_tm]⊢⁺ (l <{{0}} (0 >> 0 >> r))
tr_A_to_C
    (l r : zB) : ((0 >> l) <{{0}} (0 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> l) {{2}}> r)
tr_A_to_C_00
    (l r : zB) : ((0 >> l) <{{0}} (0 >> 0 >> 1 >> r)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> l) {{2}}> r)
tr_A_000
    (l r : zB) : ((0 >> l) <{{0}} (0 >> 0 >> 0 >> r)) [target_tm]⊢⁺ (l <{{0}} (0 >> 1 >> 1 >> 1 >> r))
step_C_111_step
    (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : (evalC is10 d Ls (r1 + 3) Rs) [target_tm]⊢⁺ evalC true (cToLBase is10 d Ls).1 (cToLBase is10 d Ls).2 r1 Rs
evalC_drainMod3_reach
    (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : let q := drainMod3 is10 d Ls r1 (evalC q.1 q.2.1 q.2.2.1 q.2.2.2.val Rs) [target_tm]⊢⁺ cfg') : (evalC is10 d Ls r1 Rs) [target_tm]⊢⁺ cfg'
step_C_sweep
    (Rs : List RBlock) (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (s' : SegState) (h : stepCSweep Rs is10 d Ls r1 = some s') : ValidSeg s' ∧ ((evalC is10 d Ls r1 Rs) [target_tm]⊢⁺ evalCfg s')
step_C_halts
    (Rs : List RBlock) (is10 : Bool) (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (h : stepCSweep Rs is10 d Ls r1 = none) : ∃ cfg', ((evalC is10 d Ls r1 Rs) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_F_sound
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) : ValidSeg (stepF d Ls r1 Rs) ∧ ((evalCfg (.mF, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepF d Ls r1 Rs))
step_A_sound
    (d : ℕ) (Ls : List LBlock) (r1 : ℕ) (Rs : List RBlock) (hr1 : r1 ≠ 1) : ValidSeg (stepA d Ls r1 Rs) ∧ ((evalCfg (.mA, d, Ls, r1, Rs)) [target_tm]⊢⁺ evalCfg (stepA d Ls r1 Rs))
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Translated Counter.
- Tracker note: Has to halt in the counting phase. Machine with the least common transitions.
- Newer tracker: A translated counter in base 4, with lazy carries.
- Tracker: simulated to: 4.4e12 steps

## Used here

- DeepMind's step map ran here for 10,400,759,808 macro steps (900 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- Deepest run in our ledger: 10^10.0 steps (trusted).
- DeepMind states a deeper reach (10^86.2).
