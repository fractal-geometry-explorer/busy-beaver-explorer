# What others know about 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained pure-kernel `HasOneSidedWordStackReduction target_tm` (`Option B`)
> for E1 Group 69 (`E1-149`), with ZERO dependency on `PriorGuarded` and ZERO `set_option`:
> - **4 nullary control modes (`StackMode`, `4 ≤ 6`):** `mA` (`0`), `mB` (`1`),
>   `mC` (`2`), `mD` (`3`), eliminating 2 raw TM states (`4` and `5`; `q_elim = 4`).
> - **Nowhere-dense `R` alphabet (`TokR`, `3 ≤ 5`, `NoFactor [0, 0, 1]` on `.rightSide`):**
>   `R1 = [1]`, `R01 = [0, 1]`, `R5 = [0, 1, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
> - **Dense `L` alphabet (`TokL`, `3 ≤ 5`):**
>   `L0 = [0]`, `L1 = [1]`, `LW = [0, 0, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.rightSide`):**
>   every structural invariant is purely local (`winOkL`/`winOkR`/`tailOkL`/`tailOkR`).
> - **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
>   - `orbit_word_sweep_L` (`tL = .LW`, `d = 4 ≥ 3`): `k_orbL = 3033`.
>   - `orbit_word_sweep_R` (`tR = .R5`, `d = 4 ≥ 3`): `k_orbR = 3046`.
> - **Exact halting exit-gate soundness (`one_sided_word_stack_halt_sound`):** `n_h ∈ {1, 2} ≤ 64`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
walk_A_1
    (k : ℕ) (d n : tape) : ((d) {{0}}> ((([1] ^ k) +> n))) [target_tm]⊢^{k} (((([1] ^ k) +> d)) {{0}}> (n))
step_B_1
    (d n : tape) : (((1 >> d)) {{1}}> ((1 >> n))) [target_tm]⊢^{3} (((1 >> 0 >> d)) {{1}}> (n))
walk_B_1
    (k : ℕ) (d n : tape) : (((1 >> d)) {{1}}> ((([1] ^ k) +> n))) [target_tm]⊢^{3 * k} (((1 >> (([0] ^ k) +> d))) {{1}}> (n))
step_C_111
    (d n : tape) : (((1 >> 1 >> 1 >> d)) <{{2}} (n)) [target_tm]⊢^{3} ((d) <{{2}} ((0 >> 1 >> 1 >> n)))
walk_C_111
    (q : ℕ) (d n : tape) : (((([1] ^ (3 * q)) +> d)) <{{2}} (n)) [target_tm]⊢^{3 * q} ((d) <{{2}} ((([011] ^ q) +> n)))
step_D_111
    (d n : tape) : (((1 >> 1 >> 1 >> d)) <{{3}} (n)) [target_tm]⊢^{3} ((d) <{{3}} ((1 >> 0 >> 1 >> n)))
walk_D_111
    (q : ℕ) (d n : tape) : (((([1] ^ (3 * q)) +> d)) <{{3}} (n)) [target_tm]⊢^{3 * q} ((d) <{{3}} ((([101] ^ q) +> n)))
step_D_W
    (d n : tape) : (((0 >> 0 >> 1 >> 1 >> 1 >> 1 >> d)) <{{3}} (n)) [target_tm]⊢^{6} ((d) <{{3}} ((1 >> 0 >> 1 >> 1 >> 1 >> 1 >> n)))
walk_D_W
    (k : ℕ) (d n : tape) : (((([001111] ^ k) +> d)) <{{3}} (n)) [target_tm]⊢^{6 * k} ((d) <{{3}} ((([101111] ^ k) +> n)))
step_A_N5_one
    (d n : tape) : ((d) {{0}}> ((0 >> 1 >> 1 >> 1 >> 1 >> 1 >> n))) [target_tm]⊢^{16} (((1 >> 0 >> 0 >> 0 >> 0 >> 0 >> d)) {{1}}> (n))
step_B_N5_one
    (d n : tape) : (((1 >> 0 >> 0 >> 0 >> 0 >> 0 >> d)) {{1}}> ((0 >> 1 >> 1 >> 1 >> 1 >> 1 >> n))) [target_tm]⊢^{14} (((([111111111100] ^ 1) +> d)) {{0}}> (n))
walk_A_N5_pair
    (m : ℕ) (d n : tape) : ((d) {{0}}> ((([011111] ^ (2 * m)) +> n))) [target_tm]⊢^{30 * m} (((([111111111100] ^ m) +> d)) {{0}}> (n))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10000](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10000): proved to halt together with `1RB1LD_1RC1RB_1LA0LF_1LC1LE_1LA0LA_---0RB`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 5.8e12 steps

## Used here

- DeepMind's map ran here for 29,360,127 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.2 steps (trusted).
