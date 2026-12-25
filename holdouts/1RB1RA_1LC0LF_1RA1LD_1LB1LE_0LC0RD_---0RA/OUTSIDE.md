# What others know about 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_HHH0RA.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone kernel-verified `HasOneSidedWordStackReduction target_tm` witness (`5` modes, `(3 + 3)` tokens,
> `ndDfaStates = 0 ≤ 47`, bilateral `PopsTop` 6-cell word sweeps):
> - **5 nullary control modes (`StackMode`, `5 ≤ 6`):** `mC1`, `mC0`, `mA1`, `mA0`, `mD`,
>   eliminating TM states `1, 4, 5` (`q_elim = 5`).
> - **Nowhere-dense word-stack side (`R`, `NoFactor [0, 0, 1]`):** `R1 = [1]`, `R10 = [1, 0]`, `R50 = [1, 1, 1, 1, 1, 0]` (`t_R = .R50`).
> - **Dense word-stack side (`L`):** `Z = [0]`, `O = [1]`, `W = [1, 0, 0, 1, 1, 1]` (`t_L = .W`).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** sliding-window head/window/tail checks only.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
tm_main_111_step
    (L R : tape) : ((1 >> 1 >> 1 >> L) <{{2}} R) [target_tm]⊢^{5} (L <{{2}} (0 >> 1 >> 1 >> R))
tm_main_W_step
    (L R : tape) : ((1 >> 0 >> 0 >> 1 >> 1 >> 1 >> L) <{{2}} R) [target_tm]⊢^{8} (L <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> 1 >> R))
tm_alt_1_step
    (L R : tape) : (L {{0}}> (1 >> R)) [target_tm]⊢^{1} ((1 >> L) {{0}}> R)
tm_alt_0_step
    (L R : tape) : (L {{0}}> (0 >> 1 >> R)) [target_tm]⊢^{3} ((0 >> L) {{0}}> (0 >> R))
tm_alt_5zeros
    (L R : tape) : ((0 >> 0 >> 0 >> 0 >> 0 >> L) {{0}}> (0 >> 0 >> R)) [target_tm]⊢^{10} ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> L) {{0}}> R)
tm_alt_1pow5
    (L R : tape) : (L {{0}}> (1 >> 1 >> 1 >> 1 >> 1 >> R)) [target_tm]⊢^{5} ((1 >> 1 >> 1 >> 1 >> 1 >> L) {{0}}> R)
tm_main_0
    (L R : tape) : (((0 >> L) <{{2}} R) [target_tm]⊢^{1} ((1 >> L) {{0}}> R))
tm_main_1_nil
    (R : tape) : ((1 >> blank) <{{2}} R) [target_tm]⊢^{3} ((blank) <{{2}} (1 >> 1 >> 1 >> R))
tm_main_1100
    (L R : tape) : (((1 >> 1 >> 0 >> 0 >> L) <{{2}} R) [target_tm]⊢^{4} ((1 >> L) {{0}}> (0 >> 1 >> 1 >> R)))
tm_main_1011
    (L R : tape) : (((1 >> 0 >> 1 >> 1 >> L) <{{2}} R) [target_tm]⊢^{4} ((0 >> L) {{0}}> (0 >> 1 >> 1 >> R)))
tm_main_100
    (L R : tape) : ((1 >> 0 >> 0 >> L) <{{2}} R) [target_tm]⊢^{3} (L <{{2}} (1 >> 1 >> 1 >> R))
tm_main_1000
    (L R : tape) : (((1 >> 0 >> 0 >> 0 >> L) <{{2}} R) [target_tm]⊢^{4} ((1 >> L) {{0}}> (1 >> 1 >> 1 >> R)))
tm_main_11_nil
    (R : tape) : ((1 >> 1 >> blank) <{{2}} R) [target_tm]⊢^{3} ((blank) <{{2}} (0 >> 1 >> 1 >> R))
tm_main_11100
    (L R : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> L) <{{2}} R) [target_tm]⊢^{6} ((1 >> 0 >> L) {{0}}> (0 >> 1 >> 1 >> R)))
tm_main_110_r
    (L R : tape) : ((1 >> 1 >> 0 >> L) <{{2}} R) [target_tm]⊢^{3} (L <{{2}} (0 >> 1 >> 1 >> R))
tm_main_1111_toD
    (L R : tape) : (((1 >> 1 >> 1 >> 1 >> L) <{{2}} R) [target_tm]⊢^{3} ((0 >> 1 >> L) {{3}}> (1 >> 1 >> R)))
tm_alt_1_nil
    (L : tape) : ((L {{0}}> (1 >> blank)) [target_tm]⊢^{3} ((1 >> 1 >> L) <{{2}} (1 >> blank)))
tm_alt_0_1_nil
    (L : tape) : ((L {{0}}> (0 >> 1 >> blank)) [target_tm]⊢^{5} ((1 >> 0 >> L) <{{2}} (1 >> blank)))
tm_alt_0_10_nonempty
    (L R : tape) : ((L {{0}}> (0 >> 1 >> 0 >> R)) [target_tm]⊢^{5} ((1 >> 0 >> L) <{{2}} (1 >> R)))
tm_alt_0_10_empty
    (R : tape) : (((blank) {{0}}> (0 >> 1 >> 0 >> R)) [target_tm]⊢^{8} ((blank) <{{2}} (1 >> 1 >> 1 >> 1 >> R)))
tm_halt_1010
    (L R : tape) : ∃ c_h, (((1 >> 0 >> 1 >> 0 >> L) <{{2}} R) [target_tm]⊢^{3} c_h) ∧ step target_tm c_h = none
sweep_main_111
    (k : ℕ) (L R : tape) : (((([111] ^ k) +> L) <{{2}} R)) [target_tm]⊢^{5 * k} (L <{{2}} (([011] ^ k) +> R))
sweep_main_W
    (k : ℕ) (L R : tape) : (((([100111] ^ k) +> L) <{{2}} R)) [target_tm]⊢^{8 * k} (L <{{2}} (([011111] ^ k) +> R))
sweep_alt_1
    (k : ℕ) (L R : tape) : (L {{0}}> (([1] ^ k) +> R)) [target_tm]⊢^{k} (((([1] ^ k) +> L) {{0}}> R))
sweep_alt_0
    (k : ℕ) (L R : tape) : (L {{0}}> (0 >> (([1] ^ k) +> R))) [target_tm]⊢^{3 * k} (((([0] ^ k) +> L) {{0}}> (0 >> R)))
tm_alt_0_50_step
    (L R : tape) : (L {{0}}> (0 >> (([111110] ^ 1) +> R))) [target_tm]⊢^{25} ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> L) {{0}}> R)
tm_alt_1_50_double
    (L R : tape) : (L {{0}}> (([111110] ^ 2) +> R)) [target_tm]⊢^{30} (((([111110011111] ^ 1) +> L) {{0}}> R))
sweep_alt_50
    (k : ℕ) (L R : tape) : (L {{0}}> (([111110] ^ (2 * k)) +> R)) [target_tm]⊢^{30 * k} (((([111110011111] ^ k) +> L) {{0}}> R))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ n_h c_h, n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧ (step target_tm c_h).isNone = true
tm_aux_to_main
    (L R : tape) : (((0 >> L) {{3}}> (1 >> R)) [target_tm]⊢^{2} (L <{{2}} (0 >> 1 >> R)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 0 A> 0 0` | 5 | 1 of 4 cells wrong, 5,775,145 times | `one_sided_word_stack_halt_sound` |
| `0 1 0 0 1 1 A> 0 0 0 0 0` | 42 | 2 of 10 cells wrong, 607 times | `one_sided_word_stack_halt_sound` |
| `0 1 0 0 0 A> 1 1 1 1 1 1 1 0 0` | 37 | 2 of 13 cells wrong, 123 times | `one_sided_word_stack_halt_sound` |
| `0 1 0 0 0 1 1 0 0 0 A> 0 0 0 0` | 40 | 3 of 13 cells wrong, 685 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 A> 1 1 1 0 1 0 0 0 0 0 0 0 0 0` | 171 | 3 of 16 cells wrong, 1,214 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 1 0 0 0 0 A> 0 0 0 0 0 0 0 0 0` | 150 | 1 of 16 cells wrong, 607 times; always the cell 5 to the left | `one_sided_word_stack_halt_sound` |
| `0 0 1 1 1 0 0 1 0 0 A> 0 0 0 0 0 0 0` | 126 | 4 of 16 cells wrong, 1,616 times | `one_sided_word_stack_halt_sound` |
| `010000000000000000000 A> 00000000` | 335 | 1 of 28 cells wrong, 47 times; always the cell 20 to the left | `one_sided_word_stack_halt_sound` |

11 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 5013](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L5013): proved to halt together with `1LB1LA_1RC0RF_1LA1RD_1RB1RE_0RC0RC_---0LA`
- [verify/RWLAccHaltv9.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv9.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 3.8e13 steps

## Used here

- DeepMind's map ran here for 47,185,919 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.1 steps (native).
