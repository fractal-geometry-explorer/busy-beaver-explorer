# What others know about 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_HHH1RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^75.8 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalSeg s₀
walkWordRightRatio
    {Γ Λ : Type} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ) (hbody : checkHeadRight false false M s q pL (pR ++ v ^ b) q (pL ++ u ^ a) pR = true) : ∀ (k : ℕ) (l r : ListBlank Γ), ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r))) [M]⊢^{s * k} ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r))
walkWordLeftRatio
    {Γ Λ : Type} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Γ] [Inhabited Λ] {M : Machine Γ Λ} (s a b : ℕ) (q : Λ) (pL u pR v : List Γ) (hbody : checkHeadRight false false M s q (pL ++ u ^ a) pR q pL (pR ++ v ^ b) = true) : ∀ (k : ℕ) (l r : ListBlank Γ), ((pL +> ((u ^ (a * k)) +> l)) {{q}}> (pR +> r)) [M]⊢^{s * k} ((pL +> l) {{q}}> (pR +> ((v ^ (b * k)) +> r)))
chk_eq
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight bl br target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkL
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (r : tape) (h₁ : c₁ = (ls +> default) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> default) {{q'}}> (rs' +> r)) (hc : checkHeadRight true false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
chkR
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> default)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> default)) (hc : checkHeadRight false true target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
sweepSweepAW01
    (dL dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) : (evalSeg (.SweepA, (.U1, dL) :: lr, (.W01, dR) :: rr)) [target_tm]⊢^{2 * (dR + 1)} evalSeg (.SweepA, (.U1, dL + 2 * dR + 2) :: lr, rr)
sweepFwdDW1Odd
    (k : ℕ) (L : List (TokL × ℕ)) (rr : List (TokR × ℕ)) : (evalSeg (.FwdD, L, (.W1, 2 * k + 1) :: rr)) [target_tm]⊢^{2 * (k + 1)} evalSeg (.FwdD, pushU1 (2 * k + 1) L, rr)
sweepFwdDW1Even
    (k : ℕ) (L : List (TokL × ℕ)) (rr : List (TokR × ℕ)) : (evalSeg (.FwdD, L, (.W1, 2 * k + 2) :: rr)) [target_tm]⊢^{2 * (k + 1)} evalSeg (.FwdD, pushU1 (2 * k + 1) L, (.W1, 0) :: rr)
sweepMidEU01
    (d₂ : ℕ) (lr₂ : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (evalSeg (.MidE, (.U1, 0) :: (.U01, d₂) :: lr₂, R)) [target_tm]⊢^{2 * (d₂ + 1)} evalSeg (.MidE, pushU1 0 lr₂, pushW1 (2 * d₂ + 1) R)
sweepMidEU1Odd
    (k dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) : (evalSeg (.MidE, (.U1, 2 * k + 1) :: lr, (.W1, dR) :: rr)) [target_tm]⊢^{6 * (k + 1)} evalSeg (.MidE, lr, (.W1, 0) :: pushW01 k (peelW1 dR rr))
sweepMidEU1Even
    (k dR : ℕ) (lr : List (TokL × ℕ)) (rr : List (TokR × ℕ)) : (evalSeg (.MidE, (.U1, 2 * k + 2) :: lr, (.W1, dR) :: rr)) [target_tm]⊢^{6 * (k + 1)} evalSeg (.MidE, (.U1, 0) :: lr, (.W1, 0) :: pushW01 k (peelW1 dR rr))
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (hsm : stepMacro s = some s') : ValidSeg s' ∧ ((evalSeg s) [target_tm]⊢⁺ evalSeg s')
stepMacro_none_halts
    (s : SegState) (hv : ValidSeg s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ ((evalSeg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalSeg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalSeg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 2.29658815946450e20 steps.
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 34,603,007 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.4 steps (trusted).
- DeepMind states a deeper reach (10^75.8).
