# What others know about 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_HHH0LC.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone kernel-verified `HasOneSidedWordStackReduction target_tm` witness (`5` modes, `(3 + 3)` tokens,
> `ndDfaStates = 0 ≤ 47`, bilateral `PopsTop` 6-cell word sweeps):
> - **5 nullary control modes (`StackMode`, `5 ≤ 6`):** `mB1`, `mB0`, `mC1`, `mC0`, `mD`,
>   eliminating TM states `0, 4, 5` (`q_elim = 5`).
> - **Nowhere-dense word-stack side (`L`, `NoFactor [0, 0, 1]`):** `L1 = [1]`, `L10 = [1, 0]`, `L50 = [1, 1, 1, 1, 1, 0]` (`t_L = .L50`).
> - **Dense word-stack side (`R`):** `Z = [0]`, `O = [1]`, `W = [1, 0, 0, 1, 1, 1]` (`t_R = .W`).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** sliding-window head/window/tail checks only.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
tm_main_111_step
    (L R : tape) : (L {{1}}> (1 >> 1 >> 1 >> R)) [target_tm]⊢^{5} ((0 >> 1 >> 1 >> L) {{1}}> R)
tm_main_W_step
    (L R : tape) : (L {{1}}> (1 >> 0 >> 0 >> 1 >> 1 >> 1 >> R)) [target_tm]⊢^{8} ((0 >> 1 >> 1 >> 1 >> 1 >> 1 >> L) {{1}}> R)
tm_alt_1_step
    (L R : tape) : ((1 >> L) <{{2}} R) [target_tm]⊢^{1} (L <{{2}} (1 >> R))
tm_alt_0_step
    (L R : tape) : ((0 >> 1 >> L) <{{2}} R) [target_tm]⊢^{3} ((0 >> L) <{{2}} (0 >> R))
tm_alt_5zeros
    (L R : tape) : ((0 >> 0 >> L) <{{2}} (0 >> 0 >> 0 >> 0 >> 0 >> R)) [target_tm]⊢^{10} (L <{{2}} (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> R))
tm_alt_1pow5
    (L R : tape) : ((1 >> 1 >> 1 >> 1 >> 1 >> L) <{{2}} R) [target_tm]⊢^{5} (L <{{2}} (1 >> 1 >> 1 >> 1 >> 1 >> R))
tm_main_0
    (L R : tape) : ((L {{1}}> (0 >> R)) [target_tm]⊢^{1} (L <{{2}} (1 >> R)))
tm_main_1_nil
    (L : tape) : (L {{1}}> (1 >> blank)) [target_tm]⊢^{3} ((1 >> 1 >> 1 >> L) {{1}}> (blank))
tm_main_1100
    (L R : tape) : ((L {{1}}> (1 >> 1 >> 0 >> 0 >> R)) [target_tm]⊢^{4} ((0 >> 1 >> 1 >> L) <{{2}} (1 >> R)))
tm_main_1011
    (L R : tape) : ((L {{1}}> (1 >> 0 >> 1 >> 1 >> R)) [target_tm]⊢^{4} ((0 >> 1 >> 1 >> L) <{{2}} (0 >> R)))
tm_main_100
    (L R : tape) : (L {{1}}> (1 >> 0 >> 0 >> R)) [target_tm]⊢^{3} ((1 >> 1 >> 1 >> L) {{1}}> R)
tm_main_1000
    (L R : tape) : ((L {{1}}> (1 >> 0 >> 0 >> 0 >> R)) [target_tm]⊢^{4} ((1 >> 1 >> 1 >> L) <{{2}} (1 >> R)))
tm_main_11_nil
    (L : tape) : (L {{1}}> (1 >> 1 >> blank)) [target_tm]⊢^{3} ((0 >> 1 >> 1 >> L) {{1}}> (blank))
tm_main_11100
    (L R : tape) : ((L {{1}}> (1 >> 1 >> 1 >> 0 >> 0 >> R)) [target_tm]⊢^{6} ((0 >> 1 >> 1 >> L) <{{2}} (1 >> 0 >> R)))
tm_main_110_r
    (L R : tape) : (L {{1}}> (1 >> 1 >> 0 >> R)) [target_tm]⊢^{3} ((0 >> 1 >> 1 >> L) {{1}}> R)
tm_main_1111_toD
    (L R : tape) : ((L {{1}}> (1 >> 1 >> 1 >> 1 >> R)) [target_tm]⊢^{3} ((1 >> 1 >> L) <{{3}} (0 >> 1 >> R)))
tm_alt_1_nil
    (R : tape) : (((1 >> blank) <{{2}} R) [target_tm]⊢^{3} ((1 >> blank) {{1}}> (1 >> 1 >> R)))
tm_alt_0_1_nil
    (R : tape) : (((0 >> 1 >> blank) <{{2}} R) [target_tm]⊢^{5} ((1 >> blank) {{1}}> (1 >> 0 >> R)))
tm_alt_0_10_nonempty
    (L R : tape) : (((0 >> 1 >> 0 >> L) <{{2}} R) [target_tm]⊢^{5} ((1 >> L) {{1}}> (1 >> 0 >> R)))
tm_alt_0_10_empty
    (L : tape) : (((0 >> 1 >> 0 >> L) <{{2}} (blank)) [target_tm]⊢^{8} ((1 >> 1 >> 1 >> 1 >> L) {{1}}> (blank)))
tm_halt_1010
    (L R : tape) : ∃ c_h, ((L {{1}}> (1 >> 0 >> 1 >> 0 >> R)) [target_tm]⊢^{3} c_h) ∧ step target_tm c_h = none
sweep_main_111
    (k : ℕ) (L R : tape) : (L {{1}}> (([111] ^ k) +> R)) [target_tm]⊢^{5 * k} (((([011] ^ k) +> L) {{1}}> R))
sweep_main_W
    (k : ℕ) (L R : tape) : (L {{1}}> (([100111] ^ k) +> R)) [target_tm]⊢^{8 * k} (((([011111] ^ k) +> L) {{1}}> R))
sweep_alt_1
    (k : ℕ) (L R : tape) : (((([1] ^ k) +> L) <{{2}} R)) [target_tm]⊢^{k} (L <{{2}} (([1] ^ k) +> R))
sweep_alt_0
    (k : ℕ) (L R : tape) : ((0 >> (([1] ^ k) +> L)) <{{2}} R) [target_tm]⊢^{3 * k} ((0 >> L) <{{2}} (([0] ^ k) +> R))
tm_alt_0_50_step
    (L R : tape) : ((0 >> (([111110] ^ 1) +> L)) <{{2}} R) [target_tm]⊢^{25} (L <{{2}} (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> R))
tm_alt_1_50_double
    (L R : tape) : ((([111110] ^ 2) +> L) <{{2}} R) [target_tm]⊢^{30} (L <{{2}} (([111110011111] ^ 1) +> R))
sweep_alt_50
    (k : ℕ) (L R : tape) : (((([111110] ^ (2 * k)) +> L) <{{2}} R)) [target_tm]⊢^{30 * k} (L <{{2}} (([111110011111] ^ k) +> R))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ n_h c_h, n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} c_h) ∧ (step target_tm c_h).isNone = true
tm_aux_to_main
    (L R : tape) : (((1 >> L) <{{3}} (0 >> R)) [target_tm]⊢^{2} ((0 >> 1 >> L) {{1}}> R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 C> 0 0 1 0` | 5 | 1 of 4 cells wrong, 4,581,370 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 C> 0 0 0 0 0 0 1 0` | 37 | 1 of 10 cells wrong, 566 times; always the cell 6 to the right | `one_sided_word_stack_halt_sound` |
| `0 0 0 C> 0 0 0 0 1 0 1 0` | 25 | 1 of 10 cells wrong, once; always the cell 6 to the right | `one_sided_word_stack_halt_sound` |
| `0 C> 0 1 1 1 1 1 1 1 1 0 0 1 0` | 32 | 1 of 13 cells wrong, 117 times; always the cell 11 to the right | `one_sided_word_stack_halt_sound` |
| `0 0 0 0 0 C> 0 0 0 0 0 0 0 0 0 0 1 0` | 85 | 1 of 16 cells wrong, 566 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 0 0 0 0 0 0 C> 0 0 1 1 1 1 0 0` | 167 | 1 of 16 cells wrong, 566 times; always the cell 1 to the right | `one_sided_word_stack_halt_sound` |
| `00111111111111111 C> 100000010` | 100 | 3 of 25 cells wrong, 312 times | `one_sided_word_stack_halt_sound` |
| `0000 C> 0100111100111100111111010` | 90 | 5 of 28 cells wrong, 35 times | `one_sided_word_stack_halt_sound` |

4 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 7680](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7680): proved to halt together with `1LB1RD_1LC1LB_1RA0RF_1RC1RE_0RA0LD_---0LB`
- [verify/Eqv_v3.v, line 6939](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L6939): proved to halt together with `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0RB_---0LC`
- [verify/Eqv_v4.v, line 819](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v4.v#L819): proved to halt together with `1RB1LD_1RC1RB_1LA0LF_1LC1LE_1RD0LA_---0RB`
- [verify/RWLAccHaltv9.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv9.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 3.7e13 steps

## Used here

- DeepMind's map ran here for 37,748,735 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.2 steps (trusted).
