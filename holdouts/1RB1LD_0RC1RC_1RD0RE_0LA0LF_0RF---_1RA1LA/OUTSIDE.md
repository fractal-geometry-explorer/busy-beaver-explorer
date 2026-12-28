# What others know about 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RFHHH_1RA1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RFHHH_1RA1LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2,321 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_A0_L
    (l r : tape) : multiStep target_tm ((0 >> l) <{{0}} r) 1 = some ((1 >> l) {{1}}> r)
step_A0_L_default
    (r : tape) : multiStep target_tm (blank <{{0}} r) 1 = some ((1 >> blank) {{1}}> r)
step_A0_R
    (l r : tape) : multiStep target_tm (l {{0}}> (0 >> r)) 1 = some ((1 >> l) {{1}}> r)
step_A0_R_default
    (l : tape) : multiStep target_tm (l {{0}}> blank) 1 = some ((1 >> l) {{1}}> blank)
step_A1_L
    (l r : tape) : multiStep target_tm ((1 >> l) <{{0}} r) 1 = some (l <{{3}} (1 >> r))
step_A1_R
    (l r : tape) : multiStep target_tm (l {{0}}> (1 >> r)) 1 = some (l <{{3}} (1 >> r))
step_B0_R
    (l r : tape) : multiStep target_tm (l {{1}}> (0 >> r)) 1 = some ((0 >> l) {{2}}> r)
step_B0_R_default
    (l : tape) : multiStep target_tm (l {{1}}> blank) 1 = some ((0 >> l) {{2}}> blank)
step_B1_R
    (l r : tape) : multiStep target_tm (l {{1}}> (1 >> r)) 1 = some ((1 >> l) {{2}}> r)
step_C0_R
    (l r : tape) : multiStep target_tm (l {{2}}> (0 >> r)) 1 = some ((1 >> l) {{3}}> r)
step_C0_R_default
    (l : tape) : multiStep target_tm (l {{2}}> blank) 1 = some ((1 >> l) {{3}}> blank)
step_C1_R
    (l r : tape) : multiStep target_tm (l {{2}}> (1 >> r)) 1 = some ((0 >> l) {{4}}> r)
step_D0_L
    (l r : tape) : multiStep target_tm ((0 >> l) <{{3}} r) 1 = some (l <{{0}} (0 >> r))
step_D0_L_default
    (r : tape) : multiStep target_tm (blank <{{3}} r) 1 = some (blank <{{0}} (0 >> r))
step_D0_R
    (l r : tape) : multiStep target_tm (l {{3}}> (0 >> r)) 1 = some (l <{{0}} (0 >> r))
step_D0_R_default
    (l : tape) : multiStep target_tm (l {{3}}> blank) 1 = some (l <{{0}} blank)
step_D1_L
    (l r : tape) : multiStep target_tm ((1 >> l) <{{3}} r) 1 = some (l <{{5}} (0 >> r))
step_D1_R
    (l r : tape) : multiStep target_tm (l {{3}}> (1 >> r)) 1 = some (l <{{5}} (0 >> r))
step_E0_R
    (l r : tape) : multiStep target_tm (l {{4}}> (0 >> r)) 1 = some ((0 >> l) {{5}}> r)
step_F0_L
    (l r : tape) : multiStep target_tm ((0 >> l) <{{5}} r) 1 = some ((1 >> l) {{0}}> r)
step_F0_R
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> r)) 1 = some ((1 >> l) {{0}}> r)
step_F0_R_default
    (l : tape) : multiStep target_tm (l {{5}}> blank) 1 = some ((1 >> l) {{0}}> blank)
step_F1_L
    (l r : tape) : multiStep target_tm ((1 >> l) <{{5}} r) 1 = some (l <{{0}} (1 >> r))
step_F1_R
    (l r : tape) : multiStep target_tm (l {{5}}> (1 >> r)) 1 = some (l <{{0}} (1 >> r))
step_A_111_once
    (l : tape) (R : List (TokR × ℕ)) : multiStep target_tm ((1 >> (1 >> (1 >> l))) <{{0}} encSideR R) 3 = some (l <{{0}} encSideR (pushR101 R))
sweep_A_ones
    ∀ (q : ℕ) (l : tape) (R : List (TokR × ℕ)), multiStep target_tm (rep1 (3 * q) l <{{0}} encSideR R) (3 * q) = some (l <{{0}} encSideR (pushR101Rep q R))
step_B_011_once
    (L : List (TokL × ℕ)) (r : tape) : multiStep target_tm ((1 >> encSideL L) {{1}}> (1 >> (1 >> (0 >> (1 >> (1 >> r)))))) 5 = some ((1 >> encSideL (pushL011 L)) {{1}}> (1 >> (1 >> r)))
sweep_B_011
    ∀ (n : ℕ) (L : List (TokL × ℕ)) (r : tape), multiStep target_tm ((1 >> encSideL L) {{1}}> (1 >> (1 >> rep011 n r))) (5 * n) = some ((1 >> encSideL (pushL011Rep n L)) {{1}}> (1 >> (1 >> r)))
reach_sweepBR011Go
    (Rs : List (TokR × ℕ)) : ∀ (acc : ℕ) (L : List (TokL × ℕ)) (c0 : Cfg (Fin 2) (Fin 6)), multiStep target_tm c0 acc = some (evalMacroCfg .mBR L ((.R1, 1) :: Rs)) → acc ≤ (sweepBR011Go Rs acc L).1 ∧ multiStep target_tm c0 (sweepBR011Go Rs acc L).1 = some (evalMacroCfg .mBR (sweepBR011Go Rs acc L).2.1 ((.R1, 1) :: (sweepBR011Go Rs acc L).2.2))
chain_B0C0D0_default
    (l : tape) : multiStep target_tm ((1 >> l) {{1}}> blank) 3 = some ((1 >> (0 >> (1 >> l))) <{{0}} blank)
chain_B0C0D0
    (l r : tape) : multiStep target_tm ((1 >> l) {{1}}> (0 >> (0 >> (0 >> r)))) 3 = some ((1 >> (0 >> (1 >> l))) <{{0}} (0 >> r))
chain_B0C0D1F1
    (l r : tape) : multiStep target_tm ((1 >> l) {{1}}> (0 >> (0 >> (1 >> r)))) 4 = some ((0 >> (1 >> l)) <{{0}} (1 >> (0 >> r)))
chain_B1C0D0_default
    (l : tape) : multiStep target_tm ((1 >> l) {{1}}> (1 >> blank)) 3 = some ((1 >> (1 >> (1 >> l))) <{{0}} blank)
chain_B1C0D0
    (l r : tape) : multiStep target_tm ((1 >> l) {{1}}> (1 >> (0 >> (0 >> r)))) 3 = some ((1 >> (1 >> (1 >> l))) <{{0}} (0 >> r))
chain_B1C0D1F1
    (l r : tape) : multiStep target_tm ((1 >> l) {{1}}> (1 >> (0 >> (1 >> r)))) 4 = some ((1 >> (1 >> l)) <{{0}} (1 >> (0 >> r)))
chain_B1C1E0
    (l r : tape) : multiStep target_tm ((1 >> l) {{1}}> (1 >> (1 >> (0 >> r)))) 3 = some ((0 >> (0 >> (1 >> (1 >> l)))) {{5}}> r)
chain_B0C1E0
    (l r : tape) : multiStep target_tm ((1 >> l) {{1}}> (0 >> (1 >> (0 >> r)))) 3 = some ((0 >> (0 >> (0 >> (1 >> l)))) {{5}}> r)
chain_F_01
    (l r : tape) : multiStep target_tm ((0 >> (0 >> l)) {{5}}> (0 >> (1 >> r))) 5 = some ((1 >> (1 >> (0 >> l))) {{1}}> (1 >> r))
chain_F_00
    (l r : tape) : multiStep target_tm ((0 >> (0 >> l)) {{5}}> (0 >> (0 >> r))) 2 = some ((1 >> (1 >> (0 >> (0 >> l)))) {{1}}> r)
chain_F_00000
    (l r : tape) : multiStep target_tm ((0 >> (0 >> l)) {{5}}> (0 >> (0 >> (0 >> (0 >> (0 >> r)))))) 5 = some ((1 >> (0 >> (1 >> (1 >> (0 >> (0 >> l)))))) <{{0}} (0 >> r))
halt_from_B_011
    (l r : tape) : ∃ cfg_h, multiStep target_tm (l {{1}}> (0 >> (1 >> (1 >> r)))) 2 = some cfg_h ∧ (step target_tm cfg_h).isNone
halt_from_F_00_011
    (l r : tape) : ∃ cfg_h, multiStep target_tm ((0 >> (0 >> l)) {{5}}> (0 >> (0 >> (0 >> (1 >> (1 >> r)))))) 4 = some cfg_h ∧ (step target_tm cfg_h).isNone
packStep
    {c : Cfg (Fin 2) (Fin 6)} {k : ℕ} {m' : SegMode} {L' : List (TokL × ℕ)} {R' : List (TokR × ℕ)} (hk : 0 < k) (hms : multiStep target_tm c k = some (evalMacroCfg m' L' R')) (hv' : validState m' L' R' = true) : ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_sound_finishF
    {c : Cfg (Fin 2) (Fin 6)} {k3 : ℕ} {L_mid : List (TokL × ℕ)} {R_tail : List (TokR × ℕ)} {d : ℕ} (hk3 : 0 < k3) (hvLm : validL L_mid = true) (hokLm : okForFinishF L_mid = true) (hvR : validR ((.R0, d) :: R_tail) = true) (h3 : multiStep target_tm c k3 = some ((0 >> (0 >> encSideL L_mid)) {{5}}> (rep0 d (encSideR R_tail)))) : ∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 1 1` | 2 | 1 of 2 cells wrong, once; always the cell 2 to the right | `halt_from_B_011` |
| `F> 0 0 0 1 1` | 4 | 1 of 4 cells wrong, 10 times; always the cell 1 to the right | `halt_from_F_00_011` |

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m107](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m107)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 3/2 Bell.
- Tracker: simulated to: 2.3e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^212,700,000 steps (trusted).
