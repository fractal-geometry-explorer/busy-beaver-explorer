# What others know about 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof:** nonhalting, by Javier De Jesus: https://github.com/google-deepmind/cryptids/pull/123 (open), standalone version https://github.com/javierdejesusda/bb6-block-words. The pull request was compiled here on 27 December 2026; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/SolutionPart1.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/SolutionPart0.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/SolutionPart2.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^188.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Shared locked specification for `HasOneSidedWordStackReduction`:
> - Zero-DFA local `OneSidedWordStackGuard` (`ndDfaStates = 0`, `.leftSide` nowhere-dense)
> - Pure symbolic `stepStack` with 1-branch 12-step fusion on `(.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR)`
> - Exact `evalOneSidedValid guardSpec s = validState s` bridge
> - Stack helper soundness (`valid`, `enc`, `bitLen`, `HalfUpdateGLC`) and raw `target_tm_204` transitions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_626
    (init []) [target_tm]⊢⁺ evalCfg626 start626
fused_mCL_nil_3
    (_l_unused : Unit := ()) (r : tape) : ReachesInLastDir 8 Dir.right (blank <{{2}} (1 >> 1 >> 1 >> r)) ((1 >> 0 >> default) {{0}}> (1 >> 0 >> 1 >> 0 >> r))
pack_sound
    {m m' : StackMode} {L L' : List (TokL × ℕ)} {R R' : List (TokR × ℕ)} {k : ℕ} (hv' : validState ⟨m', L', R'⟩ = true) (hj : SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight m) (modeIsRight m') 0 0 0 0 L L' R R' k) (hr : ReachesInLastDir k (if modeIsRight m' then Dir.right else Dir.left) (evalCfg204 ⟨m, L, R⟩) (evalCfg204 ⟨m', L', R'⟩)) : validState ⟨m', L', R'⟩ = true ∧ ∃ k_step, SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight m) (modeIsRight m') 0 0 0 0 L L' R R' k_step ∧ multiStep target_tm_204 (evalCfg204 ⟨m, L, R⟩) k_step = some (evalCfg204 ⟨m', L', R'⟩)
step_sound_mCL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validL L = true) (hvR : validR R = true) (hs : stepMacroOrig ⟨.mCL, L, R⟩ = some s') : validState s' = true ∧ ∃ k_step, SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mCL) (modeIsRight s'.mode) 0 0 0 0 L s'.L R s'.R k_step ∧ multiStep target_tm_204 (evalCfg204 ⟨.mCL, L, R⟩) k_step = some (evalCfg204 s')
step_sound_mBL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validL L = true) (hvR : validR R = true) (hs : stepMacroOrig ⟨.mBL, L, R⟩ = some s') : validState s' = true ∧ ∃ k_step, SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mBL) (modeIsRight s'.mode) 0 0 0 0 L s'.L R s'.R k_step ∧ multiStep target_tm_204 (evalCfg204 ⟨.mBL, L, R⟩) k_step = some (evalCfg204 s')
step_sound_mAR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validL L = true) (hvR : validR R = true) (hs : stepMacroOrig ⟨.mAR, L, R⟩ = some s') : validState s' = true ∧ ∃ k_step, SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mAR) (modeIsRight s'.mode) 0 0 0 0 L s'.L R s'.R k_step ∧ multiStep target_tm_204 (evalCfg204 ⟨.mAR, L, R⟩) k_step = some (evalCfg204 s')
step_sound_mER
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (s' : GuardedStackState StackMode TokL TokR) (hvL : validL L = true) (hvR : validR R = true) (hs : stepMacroOrig ⟨.mER, L, R⟩ = some s') : validState s' = true ∧ ∃ k_step, SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight .mER) (modeIsRight s'.mode) 0 0 0 0 L s'.L R s'.R k_step ∧ multiStep target_tm_204 (evalCfg204 ⟨.mER, L, R⟩) k_step = some (evalCfg204 s')
step_sound_orig_204
    (s s' : GuardedStackState StackMode TokL TokR) (hv : validState s = true) (hs : stepMacroOrig s = some s') : validState s' = true ∧ ∃ k_step, SignedDirectedUnifiedJBLUGLC specL specR (modeIsRight s.mode) (modeIsRight s'.mode) 0 0 0 0 s.L s'.L s.R s'.R k_step ∧ multiStep target_tm_204 (evalCfg204 s) k_step = some (evalCfg204 s')
step_none_halts_orig_204
    (s : GuardedStackState StackMode TokL TokR) (hv : validState s = true) (hnone : stepMacroOrig s = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm_204 (evalCfg204 s) k_halt = some cfg_h ∧ (step target_tm_204 cfg_h).isNone
step_sound_mCL_fused_w10_3
    (e : ℕ) (rL : List (TokL × ℕ)) (rR : List (TokR × ℕ)) (hv : validState ⟨.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR⟩ = true) : validState ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩ = true ∧ ∃ k_step, UnifiedJBLU specL specR false false 0 0 0 0 ((.w10, 3) :: rL) rL ((.t1, e + 7) :: rR) ((.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR) k_step ∧ multiStep target_tm_204 (evalCfg204 ⟨.mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR⟩) k_step = some (evalCfg204 ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩)
step_none_halts_204
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ multiStep target_tm_204 (evalCfg204 s) n_h = some cfg_h ∧ (step target_tm_204 cfg_h).isNone
step_none_halts_626
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ multiStep target_tm_626 (evalCfg626 s) n_h = some cfg_h ∧ (step target_tm_626 cfg_h).isNone
multiStep_relabel
    (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm_626 (mapCfg perm204to626 c) n = (multiStep target_tm_204 c n).map (mapCfg perm204to626)
rld_step1
    (c₁ c₂ : Cfg (Fin 2) (Fin 6)) (d : Dir) (hstep : step target_tm_204 c₁ = some c₂) (hdir : gsStepMoveDir target_tm_204 c₁ = some d) : ReachesInLastDir 1 d c₁ c₂
rld_trans
    {m n : ℕ} {d : Dir} {a b c : Cfg (Fin 2) (Fin 6)} (h1 : multiStep target_tm_204 a m = some b) (h2 : ReachesInLastDir n d b c) : ReachesInLastDir (m + n) d a c
rld_cast
    {m n : ℕ} {d : Dir} {a b : Cfg (Fin 2) (Fin 6)} (h : ReachesInLastDir m d a b) (heq : m = n) : ReachesInLastDir n d a b
step_mCL_nil_zero
    (r : tape) : ReachesInLastDir 2 Dir.right (blank <{{2}} (1 >> r)) ((1 >> 1 >> default) {{4}}> r)
step_mCL_zero
    (l r : tape) : ReachesInLastDir 3 Dir.right ((1 >> 0 >> l) <{{2}} r) ((1 >> 1 >> l) {{4}}> r)
step_mCL_one
    (l r : tape) : ReachesInLastDir 1 Dir.left ((1 >> l) <{{2}} r) (l <{{2}} (1 >> r))
phase_mCL_drain
    ∀ (k : ℕ) (l r : tape), multiStep target_tm_204 ((rep1 k l) <{{2}} r) k = some (l <{{2}} (rep1 k r))
phase_mCL_drain_dir
    (d : ℕ) (l r : tape) : ReachesInLastDir (d + 1) Dir.left ((rep1 (d + 1) l) <{{2}} r) (l <{{2}} (rep1 (d + 1) r))
step_mBL_nil
    (r : tape) : ReachesInLastDir 1 Dir.left (blank <{{1}} r) (blank <{{2}} (1 >> r))
step_mBL_zero
    (l r : tape) : ReachesInLastDir 2 Dir.right ((1 >> 0 >> l) <{{1}} r) ((1 >> l) {{0}}> (1 >> r))
step_mBL_one
    (l r : tape) : ReachesInLastDir 3 Dir.left ((1 >> 1 >> 0 >> l) <{{1}} r) (l <{{2}} (1 >> 0 >> 1 >> r))
step_mBL_two
    (l r : tape) : ReachesInLastDir 2 Dir.left ((1 >> 1 >> l) <{{1}} r) (l <{{1}} (0 >> 1 >> r))
phase_mBL_drain
    ∀ (q : ℕ) (l r : tape), multiStep target_tm_204 ((rep1 (2 * q) l) <{{1}} r) (2 * q) = some (l <{{1}} (rep01 q r))
phase_mBL_drain_dir
    (q : ℕ) (l r : tape) : ReachesInLastDir (2 * (q + 1)) Dir.left ((rep1 (2 * (q + 1)) l) <{{1}} r) (l <{{1}} (rep01 (q + 1) r))
step_mAR_nil
    (l : tape) : ReachesInLastDir 2 Dir.left (l {{0}}> blank) ((1 >> l) <{{2}} (1 >> default))
step_mAR_10
    (l r : tape) : ReachesInLastDir 2 Dir.right (l {{0}}> (1 >> 0 >> r)) ((1 >> 0 >> l) {{0}}> r)
step_mAR_11
    (l r : tape) : ReachesInLastDir 3 Dir.left (l {{0}}> (1 >> 1 >> r)) (l <{{2}} (1 >> 0 >> r))
step_mAR_01
    (l r : tape) : ReachesInLastDir 3 Dir.left (l {{0}}> (0 >> 1 >> r)) (l <{{1}} (0 >> 1 >> r))
step_mAR_00
    (l r : tape) : ReachesInLastDir 2 Dir.left (l {{0}}> (0 >> 0 >> r)) ((1 >> l) <{{2}} (1 >> r))
phase_mAR_sweep01
    ∀ (k : ℕ) (l r : tape), multiStep target_tm_204 (l {{0}}> (1 >> rep01 k r)) (2 * k) = some ((rep10 k l) {{0}}> (1 >> r))
phase_mAR_sweep01_dir
    (m : ℕ) (l r : tape) : ReachesInLastDir (2 * (m + 1)) Dir.right (l {{0}}> (1 >> rep01 (m + 1) r)) ((rep10 (m + 1) l) {{0}}> (1 >> r))
step_mER_10
    (l r : tape) : ReachesInLastDir 2 Dir.right (l {{4}}> (1 >> 0 >> r)) ((1 >> 1 >> l) {{0}}> r)
step_mER_11
    (l r : tape) : ReachesInLastDir 2 Dir.left (l {{4}}> (1 >> 1 >> r)) ((1 >> l) <{{1}} (0 >> r))
step_mER_01
    (l r : tape) : ReachesInLastDir 4 Dir.right (l {{4}}> (0 >> 1 >> r)) ((1 >> 1 >> l) {{4}}> r)
step_mER_001
    (l r : tape) : ReachesInLastDir 3 Dir.right (l {{4}}> (0 >> 0 >> 1 >> r)) ((1 >> 1 >> 0 >> l) {{4}}> r)
phase_mER_sweep1
    ∀ (k : ℕ) (l r : tape), multiStep target_tm_204 (l {{4}}> (rep01 k r)) (4 * k) = some ((rep1 (2 * k) l) {{4}}> r)
phase_mER_sweep1_dir
    (m : ℕ) (l r : tape) : ReachesInLastDir (4 * (m + 1)) Dir.right (l {{4}}> (rep01 (m + 1) r)) ((rep1 (2 * (m + 1)) l) {{4}}> r)
halt_mCL_zero
    (r : tape) : ∃ cfg_h, multiStep target_tm_204 (blank <{{2}} (0 >> r)) 1 = some cfg_h ∧ (step target_tm_204 cfg_h).isNone
halt_mER_000
    (l r : tape) : ∃ cfg_h, multiStep target_tm_204 (l {{4}}> (0 >> 0 >> 0 >> r)) 2 = some cfg_h ∧ (step target_tm_204 cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 0` | 1 | 1 of 1 cells wrong, 21,428,307 times | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `F> 0 0 0` | 2 | 1 of 2 cells wrong, 175 times | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `0 0 1 0 1 B> 0 0 0 0` | 25 | 1 of 8 cells wrong, 91 times | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `0 0 0 C> 1 0 0 0 0 0` | 29 | 1 of 8 cells wrong, once; always the cell 2 to the right | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `0 0 1 1 1 C> 1 0 0 0` | 17 | 1 of 8 cells wrong, 101 times | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `0 0 0 F> 1 1 0 0 0 0` | 31 | 2 of 8 cells wrong, once | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `0 0 1 0 1 B> 0 0 0 1 0 0 0` | 28 | 2 of 11 cells wrong, 91 times | `step_none_halts_orig_204`, `step_none_halts_204` and others |
| `0 0 1 1 1 0 1 1 B> 0 0 0 0 0` | 36 | 4 of 12 cells wrong, 2 times | `step_none_halts_orig_204`, `step_none_halts_204` and others |

5 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No turn at the left end faces a dead word": already in our reduction. Their shapes are the last steps before a halt. Among them are short tapes with three 0s right after 1 0 pairs, the form of the dead words in our `halts_iff`.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One table, two starts. Recursive token law proved in Rocq for all sizes. Invariant open.
- Tracker: simulated to: 1.0e79 steps

## Used here

- DeepMind's map ran here for 96,468,991 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^29.8 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^72 trips without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- DeepMind states a deeper reach (10^188.3).
