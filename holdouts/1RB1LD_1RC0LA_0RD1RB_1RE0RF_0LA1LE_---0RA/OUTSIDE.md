# What others know about 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_HHH0RA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^176.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSeg s₀
walkWordRightRatio
    {Γ Λ : Type} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ) (hbody : checkHeadRight false false M s q pL (pR ++ v ^ b) q (pL ++ u ^ a) pR = true) : ∀ (k : ℕ) (l r : ListBlank Γ), ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r))) [M]⊢^{s * k} ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r))
chk_eq
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkL
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (r : tape) (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r)) (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkR
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default)) (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
sweepFwdDW01
    (L : List (TokL × ℕ)) (dR : ℕ) (r_rest : List (TokR × ℕ)) : (evalCfg (mkSys .FwdD L ((.W01, dR) :: r_rest))) [target_tm]⊢^{2 * (dR + 1)} evalCfg (mkSys .FwdD (pushU1 (2 * dR + 1) L) r_rest)
sweepSweepBU1
    (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (evalCfg (mkSys .SweepB ((.U1, dL) :: l_rest) R)) [target_tm]⊢^{dL + 1} evalCfg (mkSys .SweepB l_rest (pushW1 dL R))
stepRetCU1_sound
    ∀ (dL : ℕ) (l_rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : Sys), MergedRunFrames specL ((.U1, dL) :: l_rest) → MergedRunFrames specR R → NoW1SuccW001 R → HeadNotW1W001 R → stepRetCU1 dL l_rest R = some s' → ValidState s' ∧ ∃ n, 2 ≤ n ∧ dL + 1 ≤ n ∧ R.length ≤ s'.R.length ∧ ((evalCfg (mkSys .RetC ((.U1, dL) :: l_rest) R)) [target_tm]⊢^{n} evalCfg s')
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_step_sound
    (s : SegState) (s' : Sys) (hv : ValidSeg s) (hsm : stepMacro (toSys s) = some s') : ValidSeg (s'.mode, s'.L, s'.R) ∧ ((evalSeg s) [target_tm]⊢⁺ evalSeg (s'.mode, s'.L, s'.R))
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalSeg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalSeg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 1.
- Newer tracker: Several tables share one chaotic Bell orbit. The interior is chaotic.
- Tracker: simulated to: 2.3e13 steps

## Used here

- DeepMind's map ran here for 520,093,695 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^12.0 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^1440 cells of tape without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
