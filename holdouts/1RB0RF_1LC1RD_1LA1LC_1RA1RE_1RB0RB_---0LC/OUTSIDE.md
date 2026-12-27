# What others know about 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_HHH0LC.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained pure-kernel `HasOneSidedWordStackReduction target_tm` (`Option B`)
> for E1 Group 69 (`E1-149`), with ZERO dependency on `PriorGuarded` and ZERO `set_option`:
> - **4 nullary control modes (`StackMode`, `4 ≤ 6`):** `mA` (`2`), `mB` (`0`),
>   `mC` (`1`), `mD` (`3`), eliminating 2 raw TM states (`4` and `5`; `q_elim = 4`).
> - **Nowhere-dense `L` alphabet (`TokL`, `3 ≤ 5`, `NoFactor [0, 0, 1]` on `.leftSide`):**
>   `L1 = [1]`, `L01 = [0, 1]`, `L5 = [0, 1, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
> - **Dense `R` alphabet (`TokR`, `3 ≤ 5`):**
>   `R0 = [0]`, `R1 = [1]`, `RW = [0, 0, 1, 1, 1, 1]`. All `stride = 1, offset = 1, base = []`.
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.leftSide`):**
>   every structural invariant is purely local (`winOkL`/`winOkR`/`tailOkL`/`tailOkR`).
> - **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
>   - `orbit_word_sweep_L` (`tL = .L5`, `d = 3 ≥ 3`): `k_orbL = 12401`.
>   - `orbit_word_sweep_R` (`tR = .RW`, `d = 4 ≥ 3`): `k_orbR = 7505`.
> - **Exact halting exit-gate soundness (`one_sided_word_stack_halt_sound`):** `n_h ∈ {1, 2} ≤ 64`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
walk_A_1
    (k : ℕ) (d n : tape) : (((([1] ^ k) +> n)) <{{2}} (d)) [target_tm]⊢^{k} ((n) <{{2}} ((([1] ^ k) +> d)))
step_B_1
    (d n : tape) : (((1 >> n)) <{{0}} ((1 >> d))) [target_tm]⊢^{3} ((n) <{{0}} ((1 >> 0 >> d)))
walk_B_1
    (k : ℕ) (d n : tape) : (((([1] ^ k) +> n)) <{{0}} ((1 >> d))) [target_tm]⊢^{3 * k} ((n) <{{0}} ((1 >> (([0] ^ k) +> d))))
step_C_111
    (d n : tape) : ((n) {{1}}> ((1 >> 1 >> 1 >> d))) [target_tm]⊢^{3} (((0 >> 1 >> 1 >> n)) {{1}}> (d))
walk_C_111
    (q : ℕ) (d n : tape) : ((n) {{1}}> ((([1] ^ (3 * q)) +> d))) [target_tm]⊢^{3 * q} (((([011] ^ q) +> n)) {{1}}> (d))
step_D_111
    (d n : tape) : ((n) {{3}}> ((1 >> 1 >> 1 >> d))) [target_tm]⊢^{3} (((1 >> 0 >> 1 >> n)) {{3}}> (d))
walk_D_111
    (q : ℕ) (d n : tape) : ((n) {{3}}> ((([1] ^ (3 * q)) +> d))) [target_tm]⊢^{3 * q} (((([101] ^ q) +> n)) {{3}}> (d))
step_D_W
    (d n : tape) : ((n) {{3}}> ((0 >> 0 >> 1 >> 1 >> 1 >> 1 >> d))) [target_tm]⊢^{6} (((1 >> 0 >> 1 >> 1 >> 1 >> 1 >> n)) {{3}}> (d))
walk_D_W
    (k : ℕ) (d n : tape) : ((n) {{3}}> ((([001111] ^ k) +> d))) [target_tm]⊢^{6 * k} (((([101111] ^ k) +> n)) {{3}}> (d))
step_A_N5_one
    (d n : tape) : (((0 >> 1 >> 1 >> 1 >> 1 >> 1 >> n)) <{{2}} (d)) [target_tm]⊢^{16} ((n) <{{0}} ((1 >> 0 >> 0 >> 0 >> 0 >> 0 >> d)))
step_B_N5_one
    (d n : tape) : (((0 >> 1 >> 1 >> 1 >> 1 >> 1 >> n)) <{{0}} ((1 >> 0 >> 0 >> 0 >> 0 >> 0 >> d))) [target_tm]⊢^{14} ((n) <{{2}} ((([111111111100] ^ 1) +> d)))
walk_A_N5_pair
    (m : ℕ) (d n : tape) : (((([011111] ^ (2 * m)) +> n)) <{{2}} (d)) [target_tm]⊢^{30 * m} ((n) <{{2}} ((([111111111100] ^ m) +> d)))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 0` | 1 | 1 of 1 cells wrong, 41,644,028 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 0 0 0 0 0 0 D> 1 1 1 0 0 0 0 0` | 161 | 3 of 16 cells wrong, once | `one_sided_word_stack_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 21910](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L21910): proved to halt together with `1RB0RB_1LC1RE_1LD1LC_1RB0RF_1RD1RA_---0LC`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 6.9e12 steps

## Used here

- DeepMind's map ran here for 44,040,191 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^11.0 steps (trusted).
