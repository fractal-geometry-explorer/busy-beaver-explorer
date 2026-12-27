# What others know about 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_HHH1LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^29.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    ((init []) [target_tm]⊢⁺ evalCfg s₀)
chk_eq
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkL
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (r : tape) (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r)) (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkR
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default)) (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chk_to_DL
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) <{{3}} ((0 :: rs') +> r)) (hc : checkHeadRight bl br target_tm m q ls rs 2 ls' (1 :: rs') = true) : c₁ [target_tm]⊢^{m + 1} c₂
step12_L6
    (l r : tape) : (([011111] +> l) <{{3}} r) [target_tm]⊢^{12} (l <{{3}} ([011111] +> r))
walkL6
    ∀ (k : ℕ) (l r : tape), ((([011111] ^ k) +> l) <{{3}} r) [target_tm]⊢^{12 * k} (l <{{3}} (([011111] ^ k) +> r))
sweepDL_L6
    (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (evalCfg (mkSys .DL ((.L6, d) :: lr) R)) [target_tm]⊢^{12 * (d + 1)} evalCfg (mkSys .DL lr (pushR6 d R))
sweepSweepR_R6
    (L : List (TokL × ℕ)) (d : ℕ) (rr : List (TokR × ℕ)) : (evalCfg (mkSys .SweepR L ((.R6, d) :: rr))) [target_tm]⊢^{12 * (d + 1)} evalCfg (mkSys .SweepR (pushL6 d L) rr)
stepCL_sound
    (L : List (TokL × ℕ)) (R' : List (TokR × ℕ)) (s' : Sys) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R') (hvL : ValidL false L ∨ ValidL true L) (hsm : stepCL L R' = some s') : ValidState s' ∧ ∃ m, 1 ≤ m ∧ R'.length ≤ s'.R.length ∧ (PopsTop L s'.L → topFrameBitLen specL L ≤ 1) ∧ ((cfgCL L R') [target_tm]⊢^{m} evalCfg s')
br_to_ar
    (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (d : ℕ) (rr : List (TokR × ℕ)) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR ((.R1, d) :: rr)) (hvf : ValidL false L) : ValidState (mkSys .AR L rr) ∧ ∃ n, StrictFrameProgress specL specR ⟨.BR, rL, rR, L, (.R1, d) :: rr⟩ (mkSys .AR L rr) n ∧ ((evalCfg ⟨.BR, rL, rR, L, (.R1, d) :: rr⟩) [target_tm]⊢^{n} evalCfg (mkSys .AR L rr))
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepCL_none_halts
    (L : List (TokL × ℕ)) (R' : List (TokR × ℕ)) (hvL : ValidL false L ∨ ValidL true L) (hnone : stepCL L R' = none) : ∃ cfg_h, ((cfgCL L R') [target_tm]⊢^{1} cfg_h) ∧ (step target_tm cfg_h).isNone
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
step_CL_nil_halts
    (R : List ℕ) : ∃ cfg', ((evalCfg (.mCL, [], R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_CL_0_nil
    (R : List ℕ) : (evalCfg (.mCL, [0], R)) [target_tm]⊢⁺ evalCfg (.mCL0, [0], bumpStack R)
step_CL_0_0
    (Lt R : List ℕ) : (evalCfg (.mCL, 0 :: 0 :: Lt, R)) [target_tm]⊢⁺ evalCfg (.mCL0, Lt, 1 :: R)
step_CL_0_succ
    (a2 : ℕ) (Lt R : List ℕ) : (evalCfg (.mCL, 0 :: (a2 + 1) :: Lt, R)) [target_tm]⊢⁺ evalCfg (.mCL, a2 :: Lt, 1 :: R)
step_CL_succ
    (a : ℕ) (Lt R : List ℕ) : (evalCfg (.mCL, (a + 1) :: Lt, R)) [target_tm]⊢⁺ evalCfg (.mCL, a :: Lt, bumpStack R)
step_CL0_nil_halts
    (R : List ℕ) : ∃ cfg', ((evalCfg (.mCL0, [], R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_CL0_0_nil
    (R : List ℕ) : (evalCfg (.mCL0, [0], R)) [target_tm]⊢⁺ evalCfg (.mBR, [0], 0 :: R)
step_CL0_1_nil
    (R : List ℕ) : (evalCfg (.mCL0, [1], R)) [target_tm]⊢⁺ evalCfg (.mBR, [], 0 :: R)
step_CL0_ge2
    (a : ℕ) (Lt R : List ℕ) : (evalCfg (.mCL0, (a + 2) :: Lt, R)) [target_tm]⊢⁺ evalCfg (.mBR0, a :: Lt, 0 :: R)
step_BR_nil
    (L : List ℕ) : (evalCfg (.mBR, L, [])) [target_tm]⊢⁺ evalCfg (.mCL, L, [0])
step_BR0_nil
    (L : List ℕ) : (evalCfg (.mBR0, L, [])) [target_tm]⊢⁺ evalCfg (.mCL0, L, [0])
step_BR_0
    (L Rt : List ℕ) : (evalCfg (.mBR, L, 0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mBR, bumpStack (bumpStack L), Rt)
step_BR0_0
    (L Rt : List ℕ) : (evalCfg (.mBR0, L, 0 :: Rt)) [target_tm]⊢⁺ evalCfg (.mBR, 1 :: L, Rt)
step_BR_1
    (L Rt : List ℕ) : (evalCfg (.mBR, L, 1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mCL0, bumpStack L, bumpStack Rt)
step_BR0_1
    (L Rt : List ℕ) : (evalCfg (.mBR0, L, 1 :: Rt)) [target_tm]⊢⁺ evalCfg (.mCL0, 0 :: L, bumpStack Rt)
step_BR_ge2
    (d : ℕ) (L Rt : List ℕ) : (evalCfg (.mBR, L, (d + 2) :: Rt)) [target_tm]⊢⁺ evalCfg (.mBR0, bumpStack L, d :: Rt)
step_BR0_ge2
    (d : ℕ) (L Rt : List ℕ) : (evalCfg (.mBR0, L, (d + 2) :: Rt)) [target_tm]⊢⁺ evalCfg (.mBR0, 0 :: L, d :: Rt)
step_BR_sweep
    (R : List ℕ) (z0 : Bool) (L : List ℕ) (hv : ValidSeg (modeBR z0, L, R)) : ∃ cfg', ((evalCfg (modeBR z0, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (m : SegMode) (L R : List ℕ) (hv : ValidSeg (m, L, R)) : ∃ cfg', ((evalCfg (m, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
step_CL0_0_cons
    (b : ℕ) (Lt R : List ℕ) : (evalCfg (.mCL0, 0 :: b :: Lt, R)) [target_tm]⊢⁺ evalCfg (.mBR, (b + 1) :: Lt, 0 :: R)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 C> 0` | 1 | 1 of 1 cells wrong, 12,507,677 times | `stepCL_none_halts` |
| `0 1 1 C> 0 1 1 0 0 0` | 29 | 1 of 8 cells wrong, once; always the cell 2 to the left | `stepCL_none_halts` |
| `0 1 1 C> 0 1 1 0 1 1 1 0 0 0` | 51 | 2 of 12 cells wrong, 2 times | `stepCL_none_halts` |
| `0 1 1 C> 0 1 1 0 1 1 1 1 1 0 0 0` | 53 | 2 of 14 cells wrong, 2 times | `stepCL_none_halts` |
| `0 0 1 0 1 0 1 1 C> 0 1 0 0 0 0 0 0 0 0` | 126 | 2 of 17 cells wrong, once | `stepCL_none_halts` |
| `0 1 1 C> 0 1 0 1 1 0 1 0 0 0 0 0 0 0 0 0` | 153 | 3 of 18 cells wrong, 2 times | `stepCL_none_halts` |
| `0 0 0 1 0 1 1 C> 0 1 1 1 0 0 0 0 0 0 0 0 0 0` | 243 | 3 of 20 cells wrong, 2 times | `stepCL_none_halts` |
| `011 C> 01101111101111101111110000` | 119 | 4 of 28 cells wrong, 2 times | `stepCL_none_halts` |

9 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `step_CL_nil_halts`, `step_CL0_nil_halts`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A family of five-run tapes with its own rules. The end of the first level is out of reach.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's word-run map ran here for 61,500,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 100,663,295 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20.0 steps (trusted).
- DeepMind states a deeper reach (10^29.1).
