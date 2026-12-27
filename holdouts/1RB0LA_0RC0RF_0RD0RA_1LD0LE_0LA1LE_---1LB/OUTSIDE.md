# What others know about 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_HHH1LB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^9.2 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_mB_halt
    (a : ℕ) (Ls : List LBlock) (rest : List RBlock) : (evalCfg (.mB, a, Ls, .mk 0 0 :: rest)) [target_tm]⊢⁺ cfgHalt (prependOnes a (encLs Ls)) (encRs rest)
tr_mB_z0_o1
    (a : ℕ) (Ls : List LBlock) (rest : List RBlock) : (evalCfg (.mB, a, Ls, .mk 0 1 :: rest)) [target_tm]⊢⁺ evalCfg (.mB, 0, .z2 a :: Ls, rest)
sweep_mB_z0_o1
    (rest : List RBlock) (a : ℕ) (Ls : List LBlock) : (evalCfg (.mB, a, Ls, .mk 0 1 :: rest)) [target_tm]⊢⁺ evalCfg (nextSweep2 rest a Ls)
sweep0Pos_reach
    ∀ (o a : ℕ) (Ls : List LBlock) (rest : List RBlock), (((1 >> prependOnes a (encLs Ls)) {{1}}> (0 >> 1 >> prependOnes o (0 >> encRs rest))) [target_tm]⊢⁺ evalCfg (sweep0Pos o a Ls rest))
step_mB_z0_o2
    (a : ℕ) (Ls : List LBlock) (rest : List RBlock) : (evalCfg (.mB, a, Ls, .mk 0 2 :: rest)) [target_tm]⊢⁺ evalCfg (.mB, 0, .z1 a :: Ls, push0R (push0R rest))
step_mB_z0_osucc3
    (o a : ℕ) (Ls : List LBlock) (rest : List RBlock) : (evalCfg (.mB, a, Ls, .mk 0 (o + 3) :: rest)) [target_tm]⊢⁺ evalCfg (sweep0Pos o 0 (.z1 a :: Ls) rest)
tr_turnaround_entry
    (a : ℕ) (Ls : List LBlock) (rest : List RBlock) : (((1 >> prependOnes a (encLs Ls)) {{1}}> (0 >> 0 >> 0 >> encRs rest)) [target_tm]⊢⁺ evalCfg (.mE, a, Ls, addTop3R rest))
step_mB_nil
    (a : ℕ) (Ls : List LBlock) : (evalCfg (.mB, a, Ls, [])) [target_tm]⊢⁺ evalCfg (.mE, a, Ls, addTop3R [])
drain00_reach
    (d a : ℕ) (l r : zB) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : ((1 >> prependOnes (a + d) l) {{1}}> (0 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg') : ((1 >> prependOnes a l) {{1}}> (0 >> 0 >> prependOnes d (0 >> r))) [target_tm]⊢⁺ cfg'
step_mB_z2
    (a o : ℕ) (Ls : List LBlock) (rest : List RBlock) : (evalCfg (.mB, a, Ls, .mk 2 o :: rest)) [target_tm]⊢⁺ evalCfg (.mE, a + (o + 1), Ls, addTop3R rest)
step_mB_zsucc3
    (a z o : ℕ) (Ls : List LBlock) (rest : List RBlock) : (evalCfg (.mB, a, Ls, .mk (z + 3) o :: rest)) [target_tm]⊢⁺ evalCfg (.mE, a, Ls, addTop3R (.mk z o :: rest))
sweepE_reach
    (a : ℕ) (l r : zB) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : (l <{{4}} prependOnes a r) [target_tm]⊢⁺ cfg') : (prependOnes a l <{{4}} r) [target_tm]⊢⁺ cfg'
sweepA_reach
    (k : ℕ) (l : zB) (Rs : List RBlock) {cfg' : Cfg (Fin 2) (Fin 6)} (h_end : (l <{{0}} encRs (push0RN k Rs)) [target_tm]⊢⁺ cfg') : (prependOnes k l <{{0}} encRs Rs) [target_tm]⊢⁺ cfg'
step_mE_sound
    (a : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (.mE, a, Ls, Rs)) : ValidSeg (stepEOut a Ls Rs) ∧ ((evalCfg (.mE, a, Ls, Rs)) [target_tm]⊢⁺ evalCfg (stepEOut a Ls Rs))
segmented_step_sound
    (m : SegMode) (a : ℕ) (Ls : List LBlock) (Rs : List RBlock) (hv : ValidSeg (m, a, Ls, Rs)) : ∃ cfg', ((evalCfg (m, a, Ls, Rs)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9045](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9045): proved to halt together with `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---0RA`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.1e21 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^21.7 steps (trusted).
