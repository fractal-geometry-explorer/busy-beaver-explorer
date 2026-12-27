# What others know about 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RBHHH_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^906.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
walkOnesLeftC
    ∀ (k : ℕ) (l r : tape), (([1] ^ k +> l) <{{2}} r) [target_tm]⊢^{k} (l <{{2}} ([0] ^ k +> r))
shiftOnesLeftD
    ∀ (k : ℕ) (l r : tape), (([1] ^ k +> l) <{{3}} ([0] +> r)) [target_tm]⊢^{3 * k} (l <{{3}} ([0] +> ([1] ^ k +> r)))
walkPairsB
    ∀ (q : ℕ) (l r : tape), (l {{1}}> ([1] ^ (2 * q) +> r)) [target_tm]⊢^{2 * q} (([01] ^ q +> l) {{1}}> r)
finishOnesB_raw
    (m : ℕ) (L_at_B : List (TokL × ℕ)) (Rs : List (TokR × ℕ)) : ((eL L_at_B) {{1}}> ([1] ^ m +> eR Rs)) [target_tm]⊢^{m} evalCfg (finishOnesB L_at_B m Rs)
bounceTailB_raw
    (tailL : List (TokL × ℕ)) (r_ones extra : ℕ) (Rs : List (TokR × ℕ)) {s' : Sys} (hr : 1 ≤ r_ones) (hb : bounceTailB tailL r_ones extra Rs = some s') : ((eL tailL) <{{3}} ([0] +> ([1] ^ (r_ones + extra) +> eR Rs))) [target_tm]⊢^{3 + (r_ones + extra - 1)} evalCfg s'
stepClO01_h4
    (l r : tape) : (([01] +> l) <{{2}} r) [target_tm]⊢^{4} (l <{{3}} ([0] +> ([1] ^ 1 +> r)))
stepClO01_raw
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s1 : Sys} (hs : stepClO01 L R = some s1) : ∃ n1, 7 ≤ n1 ∧ ((eL L) <{{2}} (eR R)) [target_tm]⊢^{n1} evalCfg s1
stepBrO01_raw
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s2 : Sys} (hs : stepBrO01 L R = some s2) : ∃ n2, 8 ≤ n2 ∧ ((eL L) {{1}}> (eR R)) [target_tm]⊢^{n2} evalCfg s2
stepClChain_raw
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys} (hs : stepClChain L R = some s') : ∃ n, 7 ≤ n ∧ ((eL L) <{{2}} (eR R)) [target_tm]⊢^{n} evalCfg s'
sweepErW001
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) : (evalCfg (mkSys .ER L ((.W001, d) :: rest))) [target_tm]⊢^{5 * (d + 1)} evalCfg (mkSys .ER (pushO1 (3 * d + 2) L) rest)
er_z00_to_cl_raw
    {tok : TokR} (d0 : ℕ) (xs : List (TokL × ℕ)) (restR : List (TokR × ℕ)) (htok : ((peelZeroR restR).1 = 0 ∧ tok = .W01) ∨ ((peelZeroR restR).1 = 1 ∧ tok = .D011) ∨ ((peelZeroR restR).1 = 2 ∧ tok = .T0111)) : ((eL ((.O1, d0) :: xs)) {{4}}> (eR ((.Z00, 0) :: restR))) [target_tm]⊢^{5 + (d0 + 3)} ((eL xs) <{{2}} eR (pushZerosR (d0 + 2) ((tok, 0) :: (peelZeroR restR).2)))
er_ep_step_sound
    (rL : Fin 0 → ℕ) (rR : Fin 0 → ℕ) (d0 : ℕ) (xs : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys} (hmL : MergedRunFrames specL ((.O1, d0) :: xs)) (hmR : MergedRunFrames specR R) (haR : AnchoredFrames specR R) (hvB : validStateBool .ER ((.O1, d0) :: xs) R = true) (hep : isEpL xs = true) (hsm : stepMacro ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩ = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩ s' n ∧ ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩) [target_tm]⊢^{n} evalCfg s')
fr_to_cl_raw
    {tok : TokR} (d0 : ℕ) (xs : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hp0 : (peelZeroR R).1 = 0) (htok : ((peelZeroR (peelZeroR R).2).1 = 0 ∧ tok = .W01) ∨ ((peelZeroR (peelZeroR R).2).1 = 1 ∧ tok = .D011) ∨ ((peelZeroR (peelZeroR R).2).1 = 2 ∧ tok = .T0111)) : ((eL ((.O1, d0) :: xs)) {{0}}> (eR R)) [target_tm]⊢^{d0 + 4} ((eL xs) <{{2}} eR (pushZerosR (d0 + 1) ((tok, 0) :: (peelZeroR (peelZeroR R).2).2)))
word_run_step_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 7965](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7965): proved to halt together with `1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_0RE---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Near tables: tokens, then a binary counter in 2-cell digits. Local rules proved in Rocq for most of the family. The state before the halt is entered only at overflows. No proof.
- Tracker: simulated to: 1e119 steps

## Used here

- DeepMind's word-run map ran here for 100,000,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 14,680,063 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^219.0 steps (trusted).
- DeepMind states a deeper reach (10^906.2).
