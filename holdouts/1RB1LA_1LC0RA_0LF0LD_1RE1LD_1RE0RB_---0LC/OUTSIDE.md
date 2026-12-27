# What others know about 1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_HHH0LC.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^8.8 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`.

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
sweepSweepD_L1
    (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (evalCfg (mkSys .SweepD ((.L1, d) :: lr) R)) [target_tm]⊢^{d + 1} evalCfg (mkSys .SweepD lr (pushR1 d R))
sweepFwdA_R1
    (L : List (TokL × ℕ)) (dR : ℕ) (rr : List (TokR × ℕ)) : (evalCfg (mkSys .FwdA L ((.R1, dR) :: rr))) [target_tm]⊢^{3 * (dR + 1)} evalCfg (mkSys .FwdA (pushL1 dR L) rr)
stepModeB_R1_raw
    (dL dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) : (evalCfg (mkSys .ModeB ((.L1, dL) :: lr) ((.R1, dR) :: rr))) [target_tm]⊢^{3 * dR + 1} evalCfg (mkSys .FwdA (peelL1 dR ((.L01, 0) :: peelL1 dL lr)) rr)
stepModeB_dL3_raw
    (k : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hR : headR1 R = false) : (evalCfg (mkSys .ModeB ((.L1, k + 3) :: lr) R)) [target_tm]⊢^{k + 5} evalCfg (mkSys .SweepD lr ((.R1, k) :: (.R0001, 0) :: consume0R R))
stepModeB_raw_mrg
    (rL rR : Fin 0 → ℕ) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R) (hsm : stepMacro ⟨.ModeB, rL, rR, L, R⟩ = some s') : MergedRunFrames specL s'.L ∧ MergedRunFrames specR s'.R ∧ ∃ n, StrictFrameProgress specL specR ⟨.ModeB, rL, rR, L, R⟩ s' n ∧ ((evalCfg ⟨.ModeB, rL, rR, L, R⟩) [target_tm]⊢^{n} evalCfg s')
stepMacro_raw_mrg
    (s s' : Sys) (hmL : MergedRunFrames specL s.L) (hmR : MergedRunFrames specR s.R) (hsm : stepMacro s = some s') : MergedRunFrames specL s'.L ∧ MergedRunFrames specR s'.R ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Others have worked on it or discussed it.

## Used here

- DeepMind's word-run map ran here for 100,000,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 56,623,103 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20.8 steps (trusted).
