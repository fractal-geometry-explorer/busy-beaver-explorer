# What others know about 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^22.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA`.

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
chk_to_CL1
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) <{{2}} ((1 :: rs') +> r)) (hc : checkHeadRight bl br target_tm m q ls rs 2 ls' (1 :: rs') = true) : c₁ [target_tm]⊢^{m + 1} c₂
chk_to_CL0
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) <{{2}} ((0 :: rs') +> r)) (hc : checkHeadRight bl br target_tm m q ls rs 4 ls' (1 :: rs') = true) : c₁ [target_tm]⊢^{m + 1} c₂
chk_to_EL
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (bl br : Bool) (m : ℕ) (q : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (hbl : bl = true → l = default) (hbr : br = true → r = default) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) <{{4}} ((1 :: rs') +> r)) (hc : checkHeadRight bl br target_tm m q ls rs 3 ls' (1 :: rs') = true) : c₁ [target_tm]⊢^{m + 1} c₂
step6_L6
    (l r : tape) : (([011111] +> l) <{{2}} ([11] +> r)) [target_tm]⊢^{6} (l <{{2}} ([11] +> ([101011] +> r)))
walkL6
    ∀ (k : ℕ) (l r : tape), ((([011111] ^ k) +> l) <{{2}} ([11] +> r)) [target_tm]⊢^{6 * k} (l <{{2}} ([11] +> (([101011] ^ k) +> r)))
sweepSweepL_L6
    (d : ℕ) (lr : List (TokL × ℕ)) (R : List (TokR × ℕ)) : (evalCfg (mkSys .SweepL ((.L6, d) :: lr) R)) [target_tm]⊢^{6 * (d + 1)} evalCfg (mkSys .SweepL lr (pushR6 d R))
sweepBR_R6
    (L : List (TokL × ℕ)) (d : ℕ) (rr : List (TokR × ℕ)) : (evalCfg (mkSys .BR L ((.R6, d) :: rr))) [target_tm]⊢^{6 * (d + 1)} evalCfg (mkSys .BR (pushL6 d L) rr)
stepEL_sound
    (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) (s' : Sys) (hmL : MergedRunFrames specL L) (hmR : MergedRunFrames specR R₀) (hvL : ValidL false L) (hsm : stepEL L R₀ = some s') : ValidState s' ∧ ∃ m, 1 ≤ m ∧ R₀.length + 1 ≤ s'.R.length ∧ (PopsTop L s'.L → topFrameBitLen specL L ≤ 1) ∧ ((cfgEL L R₀) [target_tm]⊢^{m} evalCfg s')
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepEL_none_halts
    (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) (hvL : ValidL false L) (hnone : stepEL L R₀ = none) : ∃ cfg_h, ((cfgEL L R₀) [target_tm]⊢^{1} cfg_h) ∧ (step target_tm cfg_h).isNone
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 E> 0` | 1 | 1 of 1 cells wrong, 12,325 times | `stepEL_none_halts` |
| `0 1 1 E> 0 1 0 0 0` | 15 | 1 of 7 cells wrong, 2 times; always the cell 3 to the left | `stepEL_none_halts` |
| `0 1 1 E> 0 1 0 1 0 0 0` | 19 | 2 of 9 cells wrong, 2,670 times | `stepEL_none_halts` |
| `0 1 1 E> 0 1 0 1 1 0 1` | 19 | 1 of 9 cells wrong, 13 times; always the cell 3 to the left | `stepEL_none_halts` |
| `0 1 1 E> 0 1 0 1 1 1 0 0 0` | 23 | 2 of 11 cells wrong, 4,494 times | `stepEL_none_halts` |
| `0 0 1 0 1 1 E> 0 1 1 0 1 0 1` | 34 | 5 of 12 cells wrong, 1,147 times | `stepEL_none_halts` |
| `0 0 1 0 1 1 E> 0 1 1 1 0 0 0 0 0` | 42 | 5 of 14 cells wrong, 153 times | `stepEL_none_halts` |
| `0 0 1 0 1 1 E> 0 1 1 1 0 1 0 1 0 0 0 0 0 0 0 0 0` | 114 | 5 of 22 cells wrong, 2 times | `stepEL_none_halts` |

13 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A family of five-run tapes with its own rules. The end of the first level is out of reach.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's word-run map ran here for 10,200,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 73,400,319 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^41.0 steps (native).
