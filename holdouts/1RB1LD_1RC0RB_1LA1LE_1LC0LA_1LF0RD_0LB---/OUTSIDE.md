# What others know about 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LBHHH/Part0.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^110.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_word_system
    ((init []) [target_tm]⊢⁺ (evalCfg s0))
init_reaches_s0_tm
    ((init []) [tm]⊢^{33} (evalCfg s0))
word_run_step_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} (evalCfg s'))
stepMacro_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false tm n q ls rs q' ls' rs' = true) : c₁ [tm]⊢^{n} c₂
step1_RL
    {q q' : Fin 6} {a w : Fin 2} (h : tm q a = some (some q', Stmt.write w Dir.left)) (l r : tape) : (l {{q}}> ([a] +> r)) [tm]⊢^{1} (l <{{q'}} ([w] +> r))
step1_RR
    {q q' : Fin 6} {a w : Fin 2} (h : tm q a = some (some q', Stmt.write w Dir.right)) (l r : tape) : (l {{q}}> ([a] +> r)) [tm]⊢^{1} (([w] +> l) {{q'}}> r)
step1_LL
    {q q' : Fin 6} {a w : Fin 2} (h : tm q a = some (some q', Stmt.write w Dir.left)) (l r : tape) : (([a] +> l) <{{q}} r) [tm]⊢^{1} (l <{{q'}} ([w] +> r))
step1_LR
    {q q' : Fin 6} {a w : Fin 2} (h : tm q a = some (some q', Stmt.write w Dir.right)) (l r : tape) : (([a] +> l) <{{q}} r) [tm]⊢^{1} (([w] +> l) {{q'}}> r)
walkOnesB1
    ∀ (k : ℕ) (l r : tape), (l {{1}}> ([1] ^ k +> r)) [tm]⊢^{k} (([0] ^ k +> l) {{1}}> r)
walkOnesC
    ∀ (k : ℕ) (l r : tape), (([1] +> l) {{2}}> ([1] ^ k +> r)) [tm]⊢^{5 * k} (([1] ^ (k + 1) +> l) {{2}}> r)
walkPairsA
    ∀ (q : ℕ) (l r : tape), (([1] ^ (2 * q) +> l) <{{0}} r) [tm]⊢^{2 * q} (l <{{0}} ([01] ^ q +> r))
sweepDlW001
    ∀ (k : ℕ) (l r : tape), (([001] ^ k +> l) <{{3}} r) [tm]⊢^{3 * k} (l <{{3}} ([1] ^ (3 * k) +> r))
finishA_raw
    (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hm : 1 ≤ m_ones) : (([1] ^ m_ones +> eL Lb) <{{0}} eR R) [tm]⊢^{m_ones} evalCfg (finishA m_ones Lb R)
stepFromC_raw
    (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys} (hm : 1 ≤ m_ones) (hs : stepFromC m_ones Lb R = some s') : ∃ n, m_ones + 1 ≤ n ∧ (([1] ^ m_ones +> eL Lb) {{2}}> eR R) [tm]⊢^{n} evalCfg s'
bounceDl3Zeros_raw
    (l_sub : tape) (dR : ℕ) (xs : List (TokR × ℕ)) : (([000] +> l_sub) <{{3}} eR ((.O1, dR) :: xs)) [tm]⊢^{dR + 6} (((([0] ^ (dR + 2)) +> ([01] +> l_sub))) {{1}}> eR xs)
stepDl_nil_raw
    (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .DL [] ((.O1, dR) :: xs))) [tm]⊢^{dR + 6} evalCfg (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
stepDl_W001_raw
    (d : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .DL ((.W001, d) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{3 * (d + 1)} evalCfg (mkSys .DL rest ((.O1, dR + 3 * d + 3) :: xs))
stepDl_D0011_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .DL ((.D0011, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{4} evalCfg (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
stepDl_D011_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) {s' : Sys} (hs : stepFromC 2 rest ((.O1, dR + 1) :: xs) = some s') : ∃ n, 9 ≤ n ∧ (evalCfg (mkSys .DL ((.D011, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s'
stepDl_W01_prefix3
    (l1 r0 : tape) : (([010] +> l1) <{{3}} r0) [tm]⊢^{3} (l1 <{{5}} ([111] +> r0))
stepDl_W01_halts
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hp1 : (peelZeroL rest).1 ≠ 0) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone
stepDl_W01_ex2_0_ex3_0_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hp1 : (peelZeroL rest).1 = 0) (hp2 : (peelZeroL (peelZeroL rest).2).1 = 0) (hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 0) : (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{7} evalCfg (mkSys .DL (peelZeroL (peelZeroL (peelZeroL rest).2).2).2 ((.O1, dR + 5) :: xs))
stepDl_W01_ex2_0_ex3_1_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hp1 : (peelZeroL rest).1 = 0) (hp2 : (peelZeroL (peelZeroL rest).2).1 = 0) (hp3 : (peelZeroL (peelZeroL (peelZeroL rest).2).2).1 = 1) : (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{8} evalCfg (mkSys .AL0 (peelZeroL (peelZeroL (peelZeroL rest).2).2).2 ((.O1, dR + 5) :: xs))
stepDl_W01_ex2_1_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hp1 : (peelZeroL rest).1 = 0) (hp2 : (peelZeroL (peelZeroL rest).2).1 = 1) {s' : Sys} (hs : stepFromC 1 (bumpZeroL (peelZeroL (peelZeroL rest).2).2) ((.O1, dR + 3) :: xs) = some s') : ∃ n, 8 ≤ n ∧ (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s'
stepDl_W01_ex2_2_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hp1 : (peelZeroL rest).1 = 0) (hp2 : (peelZeroL (peelZeroL rest).2).1 = 2) {s' : Sys} (hs : stepFromC 1 ((.W01, 0) :: (peelZeroL (peelZeroL rest).2).2) ((.O1, dR + 3) :: xs) = some s') : ∃ n, 8 ≤ n ∧ (evalCfg (mkSys .DL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s'
stepDl_Z00_ex0_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hex : (peelZeroL rest).1 = 0) : (evalCfg (mkSys .DL ((.Z00, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{dR + 6} evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL rest).2)) xs)
stepDl_Z00_ex1_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hex : (peelZeroL rest).1 = 1) : (evalCfg (mkSys .DL ((.Z00, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{dR + 6} evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL rest).2)) xs)
stepBr_raw
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) {s' : Sys} (hs : stepFromC 1 L (pushO1 0 (peelO01 d rest)) = some s') : ∃ n, 3 ≤ n ∧ (evalCfg (mkSys .BR L ((.O01, d) :: rest))) [tm]⊢^{n} evalCfg s'
stepAl0_raw
    (L : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) {s' : Sys} (hs : stepFromC ((peelZeroL L).1 + 2) (peelZeroL L).2 ((.O1, dR) :: xs) = some s') : ∃ n, 5 ≤ n ∧ (evalCfg (mkSys .AL0 L ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s'
stepMacro1_sound_ge3
    ∀ s s', ValidState s → stepMacro1 s = some s' → ValidState s' ∧ ∃ n, 3 ≤ n ∧ StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
iterFastStep1_sound
    ∀ (k : ℕ) {s s' : Sys}, 1 ≤ k → ValidState s → iterFastStep1 k s = some s' → ValidState s' ∧ ∃ n, 3 ≤ n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
stepMacro_tm_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
stepMacro1_none_halts
    ∀ s, ValidState s → stepMacro1 s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone
stepMacro_tm_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 0 1 D> 0` | 3 | 1 of 3 cells wrong, 20 times | `stepDl_W01_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The odd token at the right end does no harm": already in our reduction. Their shapes are the last 2 to 5 steps before a halt, and our token models already give the exact halting conditions.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Close to a proved halter with one entry changed. It halts only in rare draws after a reset.
- Tracker: simulated to: 1.0e83 steps

## Used here

- DeepMind's word-run map ran here for 51,300,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 1,441,791 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^258.7 steps (trusted).
