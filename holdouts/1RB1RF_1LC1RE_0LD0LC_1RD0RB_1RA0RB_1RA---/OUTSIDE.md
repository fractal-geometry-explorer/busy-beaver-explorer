# What others know about 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH/Part2.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH/Part1.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RAHHH/Part0.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^138.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_word_system
    ((init []) [target_tm]⊢⁺ (evalCfg s0))
init_reaches_s0_tm
    ((init []) [tm]⊢^{59} evalCfg s0)
word_run_step_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} (evalCfg s'))
stepMacro_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
step_er_nil_raw
    (L : List (TokL × ℕ)) : (oldEvalCfg (mkOldSys .ER L [])) [tm]⊢^{2} oldEvalCfg (mkOldSys .BR (pushO1 1 L) [])
step_er_w01_raw
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) : (oldEvalCfg (mkOldSys .ER L ((.W01, d) :: rest))) [tm]⊢^{2} oldEvalCfg (mkOldSys .FR (pushO1 1 L) rest)
step_er_z00_raw
    (dL : ℕ) (xs : List (TokL × ℕ)) (dz : ℕ) (g : OldTokR × ℕ) (gs : List (OldTokR × ℕ)) (hno1 : notHeadO1 (g :: gs) = true) (hnz : noZ00BeforeO1 (g :: gs) = true) : (oldEvalCfg (mkOldSys .ER ((.O1, dL) :: xs) ((.Z00, dz) :: g :: gs))) [tm]⊢^{dL + 6} oldEvalCfg (mkOldSys .CL xs (pushZerosR (dL + 2) (pushW01Ones (peelZeroR (g :: gs)).1 (peelZeroR (g :: gs)).2)))
step_er_o1_raw
    (d0 : ℕ) (xs : List (TokL × ℕ)) (dR : ℕ) (rest : List (OldTokR × ℕ)) : (oldEvalCfg (mkOldSys .ER ((.O1, d0) :: xs) ((.O1, dR) :: rest))) [tm]⊢^{dR + 1} oldEvalCfg (finishOnesB (pushZeroFromO1 ((.O1, d0) :: xs)) dR rest)
step_fr_nil_raw
    (L : List (TokL × ℕ)) : (oldEvalCfg (mkOldSys .FR L [])) [tm]⊢^{2} oldEvalCfg (mkOldSys .BR (pushO1 1 L) [])
step_fr_z00_raw
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) : (oldEvalCfg (mkOldSys .FR L ((.Z00, d) :: rest))) [tm]⊢^{2} oldEvalCfg (mkOldSys .BR (pushO1 1 L) rest)
step_fr_w001_raw
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) : (oldEvalCfg (mkOldSys .FR L ((.W001, d) :: rest))) [tm]⊢^{3} oldEvalCfg (mkOldSys .ER (pushO1 2 L) (peelW001 d rest))
step_fr_w01_raw
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) : (oldEvalCfg (mkOldSys .FR L ((.W01, d) :: rest))) [tm]⊢^{2} oldEvalCfg (mkOldSys .FR (pushO1 1 L) rest)
step_br_o1_raw
    (d0 : ℕ) (xs : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) : (oldEvalCfg (mkOldSys .BR ((.O1, d0) :: xs) R)) [tm]⊢^{d0 + 2} oldEvalCfg (mkOldSys .CL xs (pushZerosR d0 (pushW01Ones (peelZeroR R).1 (peelZeroR R).2)))
oldStepMacro_tm_sound
    ∀ s s', OldValidState s → oldStepMacro s = some s' → OldValidState s' ∧ ∃ n, OldProgress s s' n ∧ ((oldEvalCfg s) [tm]⊢^{n} (oldEvalCfg s'))
oldStepMacro_tm_none_halts
    ∀ s, OldValidState s → oldStepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((oldEvalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone
stepUntil_sound
    ∀ (fuel : ℕ) (os : OldSys) (s' : Sys), OldValidState os → stepUntil fuel os = some s' → ValidState s' ∧ (∃ os1 n1, oldStepMacro os = some os1 ∧ OldProgress os os1 n1 ∧ ((fromOld os1 = some s' ∧ (oldEvalCfg os) [tm]⊢^{n1} (evalCfg s')) ∨ (fromOld os1 = none ∧ ∃ n2, 1 ≤ n2 ∧ (oldEvalCfg os) [tm]⊢^{n1 + n2} (evalCfg s'))))
stepMacro_tm_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [tm]⊢^{n} (evalCfg s'))
stepMacro_tm_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false tm n q ls rs q' ls' rs' = true) : c₁ [tm]⊢^{n} c₂
walkOnesLeftC
    ∀ (k : ℕ) (l r : tape), (([1] ^ k +> l) <{{2}} r) [tm]⊢^{k} (l <{{2}} ([0] ^ k +> r))
shiftOnesLeftD
    ∀ (k : ℕ) (l r : tape), (([1] ^ k +> l) <{{3}} ([0] +> r)) [tm]⊢^{3 * k} (l <{{3}} ([0] +> ([1] ^ k +> r)))
walkPairsB
    ∀ (q : ℕ) (l r : tape), (l {{1}}> ([1] ^ (2 * q) +> r)) [tm]⊢^{2 * q} (([01] ^ q +> l) {{1}}> r)
finishOnesB_raw
    (m : ℕ) (L_at_B : List (TokL × ℕ)) (Rs : List (OldTokR × ℕ)) : ((eL L_at_B) {{1}}> ([1] ^ m +> eR_old Rs)) [tm]⊢^{m} oldEvalCfg (finishOnesB L_at_B m Rs)
bounceTailB_raw
    (tailL : List (TokL × ℕ)) (r_ones extra : ℕ) (Rs : List (OldTokR × ℕ)) {s' : OldSys} (hr : 1 ≤ r_ones) (hb : bounceTailB tailL r_ones extra Rs = some s') : ((eL tailL) <{{3}} ([0] +> ([1] ^ (r_ones + extra) +> eR_old Rs))) [tm]⊢^{3 + (r_ones + extra - 1)} oldEvalCfg s'
stepClO01_h4
    (l r : tape) : (([01] +> l) <{{2}} r) [tm]⊢^{4} (l <{{3}} ([0] +> ([1] ^ 1 +> r)))
stepClO01_raw
    (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s1 : OldSys} (hs : stepClO01 L R = some s1) : ∃ n1, 7 ≤ n1 ∧ ((eL L) <{{2}} (eR_old R)) [tm]⊢^{n1} oldEvalCfg s1
stepBrO01_raw
    (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s2 : OldSys} (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) (hs : stepBrO01 L R = some s2) : ∃ n2, 8 ≤ n2 ∧ ((eL L) {{1}}> (eR_old R)) [tm]⊢^{n2} oldEvalCfg s2
stepClChain_raw
    (L : List (TokL × ℕ)) (R : List (OldTokR × ℕ)) {s' : OldSys} (hno1 : notHeadO1 R = true) (hnz : noZ00BeforeO1 R = true) (hs : stepClChain L R = some s') : ∃ n, 7 ≤ n ∧ ((eL L) <{{2}} (eR_old R)) [tm]⊢^{n} oldEvalCfg s'
sweepErW001
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (OldTokR × ℕ)) : (oldEvalCfg (mkOldSys .ER L ((.W001, d) :: rest))) [tm]⊢^{3 * (d + 1)} oldEvalCfg (mkOldSys .ER (pushO1 (3 * d + 2) L) rest)
```

### Tapes they prove halting

- No tape obtained from: `oldStepMacro_tm_none_halts`. Read them in their file.
- Against our open condition "No anomaly with a gap 3q pending, and no word-end collision with too much fuel": no tape obtained. The statement speaks about their step function on an index we could not sample. By its text it only repeats that the machine halts where their map stops.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 7929](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7929): proved to halt together with `1LB1LF_1RC1LE_0RD0RC_1LD0LB_0RA0LB_1LA---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Near tables: tokens, then a binary counter in 2-cell digits. Local rules proved in Rocq for most of the family. The state before the halt is entered only at overflows. No proof.
- Tracker: simulated to: 1e130 steps

## Used here

- DeepMind's word-run map ran here for 99,000,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 6,029,311 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.3 steps (trusted).
- DeepMind states a deeper reach (10^138.4).
