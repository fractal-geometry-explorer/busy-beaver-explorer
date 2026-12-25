# What others know about 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart1.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart0.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart2.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart4.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart4.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart3.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> for `797:#794 / 608:#605` (`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`).
>
> Owned by `w4-m794-coord-spec`. Strict `SolutionPart0` star-contract core:
> - Six nullary control modes (`mDR0, mDR1, mER, mBL, mCL, mFL`; `6 ≤ 6`), eliminating raw TM
>   state `q_elim = 0` (`A`). Splitting `D>` into `mDR0` (`modePfxL = []`, head token `.L01`) and
>   `mDR1` (`modePfxL = [1]`), together with `modePfxL .mCL = [1]`, ensures `(.L1, d)` with `d ≥ 4`
>   never occurs in `s.L` in any valid state.
> - Bare `stride = 1, base = []` bilateral multi-cell word alphabets:
>   `TokL = {L01=[0,1], L0=[0], L1=[1]}`, `TokR = {R01=[0,1], R0=[0], R1=[1]}` (`3 ≤ 5` each).
> - Pure computable one-sided `.leftSide` bottom-up DFA `guardSpec` (`ndDfaStates = 38 ≤ 47`,
>   `Fin 39`, absorbing dead state `19`, `37` interned 39-bit masks split into `< 2^20` lo/hi words,
>   seeded strictly from `(mode, R.take 4)` via `tagBitAtR` and exact prefix tries `rTrie_*`),
>   strictly isolated from `stepStack`, `tm794`, `evalStackCfg`, and `ListBlank`.
> - Pure computable 6-mode `stepStack` + `O(1)` canonical push combinators + `s₀`.
> - Shared `tm794`, `evalStackCfg`, `IsInOneSidedWordStackSystem`, `validCanonL/R`, and core
>   `ListBlank`/`enc*`/`bitLen*`/`validCanon*` combinator soundness lemmas for `SolutionPart1..3`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_tm794
    (init []) [tm794]⊢⁺ evalStackCfg s₀
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
raw_step_AR_0
    (l r : tape) : multiStep tm794 (l {{0}}> (0 >> r)) 1 = some ((1 >> l) {{1}}> r)
raw_step_AR_1
    (l r : tape) : multiStep tm794 (l {{0}}> (1 >> r)) 1 = some ((0 >> l) {{3}}> r)
raw_step_BR_0
    (l r : tape) : multiStep tm794 (l {{1}}> (0 >> r)) 1 = some (l <{{2}} (1 >> r))
raw_step_BR_1
    (l r : tape) : multiStep tm794 (l {{1}}> (1 >> r)) 1 = some (l <{{1}} (1 >> r))
raw_step_DR_0
    (l r : tape) : multiStep tm794 (l {{3}}> (0 >> r)) 1 = some ((1 >> l) {{0}}> r)
raw_step_DR_1
    (l r : tape) : multiStep tm794 (l {{3}}> (1 >> r)) 1 = some ((0 >> l) {{4}}> r)
raw_step_ER_0
    (l r : tape) : multiStep tm794 (l {{4}}> (0 >> r)) 1 = some ((1 >> l) {{3}}> r)
raw_step_ER_1
    (l r : tape) : multiStep tm794 (l {{4}}> (1 >> r)) 1 = some (l <{{5}} (0 >> r))
sweep_mDR_01
    (n : ℕ) : ∀ (l r : tape), multiStep tm794 (l {{3}}> (([01] ^ n) +> r)) (2 * n) = some ((([01] ^ n) +> l) {{3}}> r)
sweep_mER_01
    (n : ℕ) : ∀ (l r : tape), multiStep tm794 (l {{4}}> (([01] ^ n) +> r)) (2 * n) = some ((([01] ^ n) +> l) {{4}}> r)
step_tm_mDR0
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validCanonL L = true) (hvR : validCanonR R = true) (hHeadL : headOkL .mDR0 ((L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true) (hs : stepStack ⟨.mDR0, L, R⟩ = some s') : validCanonL s'.L = true ∧ validCanonR s'.R = true ∧ headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ ∃ k, StepProgress794 ⟨.mDR0, L, R⟩ s' k ∧ multiStep tm794 (evalStackCfg ⟨.mDR0, L, R⟩) k = some (evalStackCfg s')
step_tm_mDR1
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validCanonL L = true) (hvR : validCanonR R = true) (hs : stepStack ⟨.mDR1, L, R⟩ = some s') : validCanonL s'.L = true ∧ validCanonR s'.R = true ∧ headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ ∃ k, StepProgress794 ⟨.mDR1, L, R⟩ s' k ∧ multiStep tm794 (evalStackCfg ⟨.mDR1, L, R⟩) k = some (evalStackCfg s')
step_tm_mER
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validCanonL L = true) (hvR : validCanonR R = true) (hs : stepStack ⟨.mER, L, R⟩ = some s') : validCanonL s'.L = true ∧ validCanonR s'.R = true ∧ headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ ∃ k, StepProgress794 ⟨.mER, L, R⟩ s' k ∧ multiStep tm794 (evalStackCfg ⟨.mER, L, R⟩) k = some (evalStackCfg s')
raw_step_AR_0
    (l r : tape) : multiStep tm794 (l {{0}}> (0 >> r)) 1 = some ((1 >> l) {{1}}> r)
raw_step_AR_1
    (l r : tape) : multiStep tm794 (l {{0}}> (1 >> r)) 1 = some ((0 >> l) {{3}}> r)
raw_step_BR_0
    (l r : tape) : multiStep tm794 (l {{1}}> (0 >> r)) 1 = some (l <{{2}} (1 >> r))
raw_step_BR_1
    (l r : tape) : multiStep tm794 (l {{1}}> (1 >> r)) 1 = some (l <{{1}} (1 >> r))
raw_step_BL_0
    (l r : tape) : multiStep tm794 ((0 >> l) <{{1}} r) 1 = some (l <{{2}} (1 >> r))
raw_step_BL_1
    (l r : tape) : multiStep tm794 ((1 >> l) <{{1}} r) 1 = some (l <{{1}} (1 >> r))
raw_step_CL_1
    (l r : tape) : multiStep tm794 ((1 >> l) <{{2}} r) 1 = some (l <{{3}} (1 >> r))
raw_step_DL_0
    (l r : tape) : multiStep tm794 ((0 >> l) <{{3}} r) 1 = some ((1 >> l) {{0}}> r)
raw_step_DL_1
    (l r : tape) : multiStep tm794 ((1 >> l) <{{3}} r) 1 = some ((0 >> l) {{4}}> r)
raw_step_EL_0
    (l r : tape) : multiStep tm794 ((0 >> l) <{{4}} r) 1 = some ((1 >> l) {{3}}> r)
raw_step_EL_1
    (l r : tape) : multiStep tm794 ((1 >> l) <{{4}} r) 1 = some (l <{{5}} (0 >> r))
raw_step_FL_0
    (l r : tape) : multiStep tm794 ((0 >> l) <{{5}} r) 1 = some (l <{{4}} (1 >> r))
raw_step_FL_1
    (l r : tape) : multiStep tm794 ((1 >> l) <{{5}} r) 1 = some (l <{{3}} (0 >> r))
sweep_mBL_1_p2
    (n : ℕ) : ∀ (l r : tape), multiStep tm794 ((([1] ^ n) +> l) <{{1}} r) n = some (l <{{1}} (([1] ^ n) +> r))
sweep_mFL_01_p2
    (n : ℕ) : ∀ (l r : tape), multiStep tm794 ((([01] ^ n) +> l) <{{5}} r) (2 * n) = some (l <{{5}} (([01] ^ n) +> r))
step_tm_mBL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validCanonL L = true) (hvR : validCanonR R = true) (hs : stepStack ⟨.mBL, L, R⟩ = some s') : validCanonL s'.L = true ∧ validCanonR s'.R = true ∧ headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ ∃ k, StepProgress794_B ⟨.mBL, L, R⟩ s' k ∧ multiStep tm794 (evalStackCfg ⟨.mBL, L, R⟩) k = some (evalStackCfg s')
step_tm_mCL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validCanonL L = true) (hvR : validCanonR R = true) (hs : stepStack ⟨.mCL, L, R⟩ = some s') : validCanonL s'.L = true ∧ validCanonR s'.R = true ∧ headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ ∃ k, StepProgress794_B ⟨.mCL, L, R⟩ s' k ∧ multiStep tm794 (evalStackCfg ⟨.mCL, L, R⟩) k = some (evalStackCfg s')
raw_mFL_10_R0
    (l' r' : tape) : multiStep tm794 ((1 >> 0 >> l') <{{5}} (0 >> r')) 5 = some ((1 >> l') <{{3}} (1 >> 1 >> r'))
step_tm_mFL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validCanonL L = true) (hvR : validCanonR R = true) (hRne : ∀ d Ls, L = (.L1, d + 1) :: Ls → R ≠ []) (hR_not_R1 : ∀ d Rs, R ≠ (.R1, d) :: Rs) (hs : stepStack ⟨.mFL, L, R⟩ = some s') : validCanonL s'.L = true ∧ validCanonR s'.R = true ∧ headOkL s'.mode ((s'.L.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ headOkR s'.mode ((s'.R.take 2).map fun f => (f.1, tagWordStackCount f.2)) = true ∧ ∃ k, StepProgress794_B ⟨.mFL, L, R⟩ s' k ∧ multiStep tm794 (evalStackCfg ⟨.mFL, L, R⟩) k = some (evalStackCfg s')
one_sided_word_stack_halt_sound_core
    ∀ s : GuardedStackState StackMode TokL TokR, validCanonL s.L = true → validCanonR s.R = true → (s.mode = .mFL → ∀ d Rs, s.R ≠ (.R1, d) :: Rs) → stepStack s = none → ∃ n_h cfg_h, n_h ≤ 64 ∧ multiStep tm794 (evalStackCfg s) n_h = some cfg_h ∧ (step tm794 cfg_h).isNone = true
multiStep_succ_left
    (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) : multiStep tm794 c (k + 1) = match step tm794 c with | none => none | some c1 => multiStep tm794 c1 k
multiStep_succ_split
    {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ} (h : multiStep tm794 c (k + 1) = some c') : ∃ c_mid, multiStep tm794 c k = some c_mid ∧ step tm794 c_mid = some c'
multiStep_exists_dirInv
    ∀ {k : ℕ} {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)}, dirInv d c → multiStep tm794 c k = some c' → ∃ d', dirInv d' c'
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ n_h cfg_h, n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone = true
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 0` | 1 | 1 of 1 cells wrong, 8,248,479 times | `one_sided_word_stack_halt_sound_core`, `one_sided_word_stack_halt_sound` |
| `0 0 0 F> 1 1` | 7 | 1 of 4 cells wrong, 3,567 times; always the cell 1 to the right | `one_sided_word_stack_halt_sound_core`, `one_sided_word_stack_halt_sound` |
| `0 0 E> 0 0 0 1` | 8 | 1 of 5 cells wrong, 581,468 times | `one_sided_word_stack_halt_sound_core`, `one_sided_word_stack_halt_sound` |
| `0 0 1 1 1 E> 0 0 0 1` | 11 | 1 of 8 cells wrong, 699,878 times; always the cell 1 to the right | `one_sided_word_stack_halt_sound_core`, `one_sided_word_stack_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No left tape leads to a halt": already in our reduction. Our theorem names the exact word on which the machine halts. Their shapes are the last 1 to 11 steps before a halt.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Studied here for weeks. Detailed structure is known, but no complete proof.
- Tracker: simulated to: 1.0e11 steps

## Used here

- DeepMind's map ran here for 46,137,343 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.0 steps (trusted).
