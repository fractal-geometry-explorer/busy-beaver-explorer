# What others know about 1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- [Part0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_HHH0RE/Part0.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^301.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_word_system
    ((init []) [target_tm]⊢⁺ (evalCfg s0))
init_reaches_s0_tm
    ((init []) [tm]⊢^{80} (evalCfg s0))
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
walkOnesB1
    ∀ (k : ℕ) (l r : tape), (l {{1}}> ([1] ^ k +> r)) [tm]⊢^{k} (([0] ^ k +> l) {{1}}> r)
walkOnesC
    ∀ (k : ℕ) (l r : tape), (([1] +> l) {{2}}> ([1] ^ k +> r)) [tm]⊢^{5 * k} (([1] ^ (k + 1) +> l) {{2}}> r)
walkOnesD
    ∀ (k : ℕ) (l r : tape), (([11] +> l) {{3}}> ([1] ^ k +> r)) [tm]⊢^{7 * k} (([1] ^ (k + 2) +> l) {{3}}> r)
walkPairsE
    ∀ (q : ℕ) (l r : tape), (([1] ^ (2 * q) +> l) <{{4}} r) [tm]⊢^{2 * q} (l <{{4}} ([10] ^ q +> r))
sweepElW001
    ∀ (k : ℕ) (l r : tape), (([001] ^ k +> l) <{{4}} r) [tm]⊢^{3 * k} (l <{{4}} ([1] ^ (3 * k) +> r))
finishE_raw
    (m_ones : ℕ) (Lb : List (TokL × ℕ)) (d0 : ℕ) (r0 : List (TokR × ℕ)) : (([1] ^ m_ones +> eL Lb) <{{4}} eR ((.O1, d0) :: r0)) [tm]⊢^{m_ones} evalCfg (finishE m_ones Lb ((.O1, d0) :: r0))
stepFromD_raw
    (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys} (hm : 2 ≤ m_ones) (hs : stepFromD m_ones Lb R = some s') : ∃ n, 9 ≤ n ∧ (([1] ^ m_ones +> eL Lb) {{3}}> eR R) [tm]⊢^{n} evalCfg s'
stepFromC_raw
    (m_ones : ℕ) (Lb : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys} (hm : 1 ≤ m_ones) (hs : stepFromC m_ones Lb R = some s') : ∃ n, 4 ≤ n ∧ (([1] ^ m_ones +> eL Lb) {{2}}> eR R) [tm]⊢^{n} evalCfg s'
bounceEl3Zeros_raw
    (l_sub : tape) (dR : ℕ) (xs : List (TokR × ℕ)) : (([000] +> l_sub) <{{4}} eR ((.O1, dR) :: xs)) [tm]⊢^{dR + 6} (((([0] ^ (dR + 2)) +> ([01] +> l_sub))) {{1}}> eR xs)
stepEl_nil_raw
    (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .EL [] ((.O1, dR) :: xs))) [tm]⊢^{dR + 6} evalCfg (mkSys .BR (pushZerosL (dR + 2) [(.W01, 0)]) xs)
stepEl_W001_raw
    (d : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .EL ((.W001, d) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{3 * (d + 1)} evalCfg (mkSys .EL rest ((.O1, dR + 3 * d + 3) :: xs))
stepEl_W01_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .EL ((.W01, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{5 + (peelZeroL rest).1} evalCfg (finishE (peelZeroL rest).1 (peelZeroL rest).2 ((.O1, dR + 3) :: xs))
stepEl_Z00_ex0_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hex : (peelZeroL rest).1 = 0) : (evalCfg (mkSys .EL ((.Z00, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{dR + 6} evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.W01, 0) :: (peelZeroL rest).2)) xs)
stepEl_Z00_ex1_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) (hex : (peelZeroL rest).1 = 1) : (evalCfg (mkSys .EL ((.Z00, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{dR + 6} evalCfg (mkSys .BR (pushZerosL (dR + 2) ((.D011, 0) :: (peelZeroL rest).2)) xs)
stepEl_D0011_raw
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) : (evalCfg (mkSys .EL ((.D0011, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{4} evalCfg (mkSys .AL0 rest ((.O1, dR + 3) :: xs))
stepEl_D011_halts
    (d0 : ℕ) (rest : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg (mkSys .EL ((.D011, d0) :: rest) ((.O1, dR) :: xs))) [tm]⊢^{n_h} cfg_h) ∧ (step tm cfg_h).isNone
stepBr_raw
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) {s' : Sys} (hs : stepFromC 1 L (pushO1 0 (peelO01 d rest)) = some s') : ∃ n, 5 ≤ n ∧ (evalCfg (mkSys .BR L ((.O01, d) :: rest))) [tm]⊢^{n} evalCfg s'
stepAl0_raw
    (L : List (TokL × ℕ)) (dR : ℕ) (xs : List (TokR × ℕ)) {s' : Sys} (hs : stepFromC ((peelZeroL L).1 + 2) (peelZeroL L).2 ((.O1, dR) :: xs) = some s') : ∃ n, 6 ≤ n ∧ (evalCfg (mkSys .AL0 L ((.O1, dR) :: xs))) [tm]⊢^{n} evalCfg s'
stepMacro1_sound
    ∀ s s', ValidState s → stepMacro1 s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
iterWordMacro_step1_sound
    ∀ (k : ℕ) {s s' : Sys}, 1 ≤ k → ValidState s → iterWordMacro stepMacro1 k s = some s' → ValidState s' ∧ ∃ n, k ≤ n ∧ ((evalCfg s) [tm]⊢^{n} evalCfg s')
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
| `0 1 1 E> 0` | 3 | 1 of 3 cells wrong, 3,571,401 times | `stepEl_D011_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The up/down counters' rebuild walk always stops below the top": end of a case we reduce to. For the second machine the shape is the last 3 steps before the halt; the other one was not decoded. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 7983](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7983): proved to halt together with `1RB1LE_1RC0RB_1RD0LF_1LA0LC_1LD0LA_---1RB`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 1e218 steps

## Used here

- DeepMind's word-run map ran here for 100,000,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 4,980,735 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^465.0 steps (trusted).
