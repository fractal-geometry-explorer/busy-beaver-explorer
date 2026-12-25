# What others know about 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_HHH0RA.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^20.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
chk_eq
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkL
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (r : tape) (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r)) (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkR
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default)) (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
finishMB1_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R) (hnzR : R ≠ [] → dfaR R ≠ 0) (hv : validMB1 (dfaL L) (dfaR R) = true) : ValidState (finishMB1 L R) ∧ stackBitLen specL L ≤ stackBitLen specL (finishMB1 L R).L ∧ (PopsTop R (finishMB1 L R).R → topFrameBitLen specR R ≤ 2) ∧ ∃ n, 1 ≤ n ∧ (((eL L) {{2}}> ([1] +> eR R)) [target_tm]⊢^{n} evalCfg (finishMB1 L R))
finishMD0_sound
    (L : List (TokL × ℕ)) (R1 : List (TokR × ℕ)) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R1) (hnzR : R1 ≠ [] → dfaR R1 ≠ 0) (hv : validMD0 (dfaL L) (dfaR R1) = true) : ValidState (finishMD0 L R1) ∧ stackBitLen specL L + 1 ≤ stackBitLen specL (finishMD0 L R1).L ∧ (PopsTop R1 (finishMD0 L R1).R → topFrameBitLen specR R1 ≤ 2) ∧ ∃ n, 3 ≤ n ∧ (((eL L) {{0}}> ([01] +> eR R1)) [target_tm]⊢^{n} evalCfg (finishMD0 L R1))
sweepERR1_sound
    ∀ (d : ℕ) (L : List (TokL × ℕ)) (r_rest : List (TokR × ℕ)), MergedRunFrames specL L → MergedRunFrames specR ((.R1, d) :: r_rest) → validTuple .mER (dfaL L) (dfaR ((.R1, d) :: r_rest)) = true → ValidState (sweepERR1 d L r_rest) ∧ (sweepERR1 d L r_rest).R = r_rest ∧ stackBitLen specL L ≤ stackBitLen specL (sweepERR1 d L r_rest).L ∧ (L ≠ [] → stackBitLen specL L + d + 2 ≤ stackBitLen specL (sweepERR1 d L r_rest).L) ∧ ∃ n, 2 ≤ n ∧ d + 1 ≤ n ∧ ((evalCfg (mkSys .mER L ((.R1, d) :: r_rest))) [target_tm]⊢^{n} evalCfg (sweepERR1 d L r_rest))
sweepB0L1_sound
    ∀ (d : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)), MergedRunFrames specL ((.L1, d) :: l_rest) → MergedRunFrames specR R → validTuple .mB0 (dfaL ((.L1, d) :: l_rest)) (dfaR R) = true → ValidState (sweepB0L1 d l_rest R) ∧ stackBitLen specR R ≤ stackBitLen specR (sweepB0L1 d l_rest R).R ∧ ∃ n, 2 ≤ n ∧ d + 1 ≤ n ∧ ((evalCfg (mkSys .mB0 ((.L1, d) :: l_rest) R)) [target_tm]⊢^{n} evalCfg (sweepB0L1 d l_rest R))
stepZ01_00_sound
    (d1 : ℕ) (X : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hs : Starts00 X) (hmL : MergedRunFrames specL ((.Z01, d1) :: X)) (hmR : MergedRunFrames specR R) (hvt : validTuple .mB0 (dfaL ((.Z01, d1) :: X)) (dfaR R) = true) : ValidState (stepZ01_00 X R) ∧ ∃ n, 2 ≤ n ∧ StrictFrameProgress specL specR (mkSys .mB0 ((.Z01, d1) :: X) R) (stepZ01_00 X R) n ∧ ((evalCfg (mkSys .mB0 ((.Z01, d1) :: X) R)) [target_tm]⊢^{n} evalCfg (stepZ01_00 X R))
step00_sound
    (X : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hs : Starts00 X) (hmL : MergedRunFrames specL X) (hmR : MergedRunFrames specR R) (hvt : validTuple .mB0 (dfaL X) (dfaR R) = true) : ValidState (step00 X R) ∧ ∃ n, 2 ≤ n ∧ StrictFrameProgress specL specR (mkSys .mB0 X R) (step00 X R) n ∧ ((evalCfg (mkSys .mB0 X R)) [target_tm]⊢^{n} evalCfg (step00 X R))
step1_sound
    (s : Sys) (hv : ValidState s) (hh : isHaltSys s = false) : ValidState (step1 s) ∧ ∃ n, 2 ≤ n ∧ StrictFrameProgress specL specR s (step1 s) n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg (step1 s))
stepLoop_sound
    ∀ (fuel : ℕ) (cur : Sys), ValidState cur → ValidState (stepLoop cur fuel) ∧ ∃ m, ((evalCfg cur) [target_tm]⊢^{m} evalCfg (stepLoop cur fuel))
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: A binary shift-overflow counter with an exact phase law: time grows about 4 times per event.
- Tracker: simulated to: 1e111 steps

## Used here

- DeepMind's word-run map ran here for 4,200,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 67,583 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.0 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^7838 steps without a halt (`status.json`, computed; `tools/outside/our_depths.json`).
