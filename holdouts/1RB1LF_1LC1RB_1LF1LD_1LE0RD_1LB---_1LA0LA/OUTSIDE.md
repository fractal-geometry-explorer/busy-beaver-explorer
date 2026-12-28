# What others know about 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LBHHH_1LA0LA.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LBHHH_1LA0LA.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^134.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
tm_FL_w_one
    (L R : tape) : (((0 >> 1 >> 1 >> 1 >> 1 >> 1 >> L) <{{5}} R) [target_tm]⊢^{6} (L <{{5}} (1 >> 0 >> 1 >> 0 >> 1 >> 1 >> R)))
tm_BR0_rw_one
    (L R : tape) : (((1 >> 1 >> L) {{1}}> (0 >> 1 >> 1 >> 1 >> 0 >> 1 >> 0 >> R)) [target_tm]⊢^{20} ((1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 0 >> L) {{1}}> (0 >> R)))
tm_F10_bounce
    (L R : tape) : (((1 >> 0 >> L) <{{5}} R) [target_tm]⊢^{2} ((1 >> L) {{1}}> (0 >> R)))
tm_BR0_fall
    (L R : tape) : ((L {{1}}> (0 >> R)) [target_tm]⊢^{1} (L <{{2}} (1 >> R)))
tm_BR1_10
    (L R : tape) : ((L {{1}}> (1 >> 0 >> R)) [target_tm]⊢^{1} ((1 >> L) {{1}}> (0 >> R)))
tm_BR1_10_c
    (L R : tape) : ((L {{1}}> (1 >> 0 >> R)) [target_tm]⊢^{2} ((1 >> L) <{{2}} (1 >> R)))
tm_DR_nil
    (L : tape) : ((L {{3}}> blank) [target_tm]⊢^{1} (L <{{4}} (1 >> blank)))
tm_DR_0
    (L R : tape) : ((L {{3}}> (0 >> R)) [target_tm]⊢^{1} (L <{{4}} (1 >> R)))
tm_EL_nil
    (R : tape) : ((blank <{{4}} R) [target_tm]⊢^{5} ((1 >> blank) {{1}}> (1 >> 1 >> 1 >> 1 >> R)))
tm_EL_01
    (L R : tape) : (((0 >> 1 >> L) <{{4}} R) [target_tm]⊢^{2} ((1 >> L) {{1}}> (1 >> R)))
tm_EL_00
    (L R : tape) : (((0 >> 0 >> L) <{{4}} R) [target_tm]⊢^{2} (L <{{2}} (1 >> 1 >> R)))
tm_EL_000
    (L R : tape) : (((0 >> 0 >> 0 >> L) <{{4}} R) [target_tm]⊢^{3} (L <{{5}} (1 >> 1 >> 1 >> R)))
tm_EL_00001
    (L R : tape) : (((0 >> 0 >> 0 >> 0 >> 1 >> L) <{{4}} R) [target_tm]⊢^{5} (L <{{5}} (1 >> 1 >> 1 >> 1 >> 1 >> R)))
tm_EL_00000
    (L R : tape) : (((0 >> 0 >> 0 >> 0 >> 0 >> L) <{{4}} R) [target_tm]⊢^{5} ((1 >> L) {{1}}> (1 >> 1 >> 1 >> 1 >> R)))
tm_FL_nil
    (R : tape) : ((blank <{{5}} R) [target_tm]⊢^{2} ((1 >> blank) {{1}}> (1 >> R)))
tm_FL_01
    (L R : tape) : (((0 >> 1 >> L) <{{5}} R) [target_tm]⊢^{2} (L <{{5}} (1 >> 1 >> R)))
tm_FL_00
    (L R : tape) : (((0 >> 0 >> L) <{{5}} R) [target_tm]⊢^{2} ((1 >> L) {{1}}> (1 >> R)))
tm_CL_nil
    (R : tape) : ((blank <{{2}} R) [target_tm]⊢^{1} (blank <{{5}} (1 >> R)))
tm_CL_0
    (L R : tape) : (((0 >> L) <{{2}} R) [target_tm]⊢^{1} (L <{{5}} (1 >> R)))
tm_CL_001
    (L R : tape) : (((0 >> 0 >> 1 >> L) <{{2}} R) [target_tm]⊢^{3} (L <{{5}} (1 >> 1 >> 1 >> R)))
tm_CL_000
    (L R : tape) : (((0 >> 0 >> 0 >> L) <{{2}} R) [target_tm]⊢^{3} ((1 >> L) {{1}}> (1 >> 1 >> R)))
tm_CL_1_nil
    (R : tape) : (((1 >> blank) <{{2}} R) [target_tm]⊢^{2} (blank <{{4}} (1 >> 1 >> R)))
tm_CL_10
    (L R : tape) : (((1 >> 0 >> L) <{{2}} R) [target_tm]⊢^{2} (L <{{4}} (1 >> 1 >> R)))
tm_CL_11
    (L R : tape) : (((1 >> 1 >> L) <{{2}} R) [target_tm]⊢^{2} ((0 >> L) {{3}}> (1 >> R)))
tm_CL_11_nil_pre
    (R : tape) : (((1 >> 1 >> blank) <{{2}} R) [target_tm]⊢^{2} (blank {{3}}> (1 >> R)))
tm_CL_11_nil_10
    (R : tape) : (((1 >> 1 >> blank) <{{2}} (1 >> 0 >> R)) [target_tm]⊢^{10} ((1 >> blank) {{1}}> (1 >> 1 >> 1 >> 1 >> 1 >> R)))
tm_CL_11_nil_rw
    (R : tape) : (((1 >> 1 >> blank) <{{2}} (1 >> 1 >> 1 >> 0 >> R)) [target_tm]⊢^{12} ((1 >> blank) {{1}}> (1 >> 1 >> 1 >> 1 >> 1 >> R)))
tm_DR0_to_BR1_5
    (R : tape) : ((blank {{3}}> (0 >> R)) [target_tm]⊢^{6} ((1 >> blank) {{1}}> (1 >> 1 >> 1 >> 1 >> 1 >> R)))
tm_DR_010_to_BR0
    (R : tape) : ((blank {{3}}> (0 >> 1 >> 0 >> R)) [target_tm]⊢^{12} ((1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> blank) {{1}}> (0 >> R)))
sweep_B1
    (k : ℕ) (L R : tape) : (L {{1}}> (([1] ^ k) +> R)) [target_tm]⊢^{k} (((([1] ^ k) +> L) {{1}}> R))
sweep_D1
    (k : ℕ) (L R : tape) : (L {{3}}> (([1] ^ k) +> R)) [target_tm]⊢^{k} (((([0] ^ k) +> L) {{3}}> R))
tm_DR_10_nil
    (R : tape) : ((blank {{3}}> (1 >> 0 >> R)) [target_tm]⊢^{4} (blank <{{2}} (1 >> 1 >> 1 >> R)))
tm_DR_rw_nil
    (R : tape) : ((blank {{3}}> (1 >> 1 >> 1 >> 0 >> R)) [target_tm]⊢^{7} (blank <{{5}} (1 >> 1 >> 1 >> 1 >> R)))
sweep_F11
    (q : ℕ) (L R : tape) : (((([11] ^ q) +> L) <{{5}} R)) [target_tm]⊢^{2 * q} (L <{{5}} (([10] ^ q) +> R))
sweep_FL_w_raw
    (k : ℕ) (L R : tape) : (((([011111] ^ k) +> L) <{{5}} R)) [target_tm]⊢^{6 * k} (L <{{5}} (([101011] ^ k) +> R))
sweep_BR0_rw_tail
    (k : ℕ) (L R : tape) : ((([1] ^ 7) +> L) {{1}}> (0 >> (([111010] ^ k) +> R))) [target_tm]⊢^{20 * k} ((([1] ^ 7) +> (([011111] ^ k) +> L)) {{1}}> (0 >> R))
sweepOddL_props
    {restL : List (TokL × ℕ)} (hv : validL restL = true) (hno : notHeadO restL) : headL .mBR0 (sweepOddL restL) = true ∧ validL (sweepOddL restL) = true ∧ guardedStackBitLen specL restL ≤ guardedStackBitLen specL (sweepOddL restL) ∧ (∀ R_lb : tape, (((1 >> encGuardedHalf specL restL) <{{5}} R_lb) [target_tm]⊢^{2} (encGuardedHalf specL (sweepOddL restL) {{1}}> (0 >> R_lb)))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1` | 0 | never in this state on this cell | `one_sided_word_stack_halt_sound` |
| `1 0 C> 1` | 2 | 1 of 2 cells wrong, 11,539,303 times | `one_sided_word_stack_halt_sound` |
| `1 0 0 0 0 B> 1 1 1 1 0 0 0 0 0` | 73 | 2 of 13 cells wrong, 3 times | `one_sided_word_stack_halt_sound` |
| `1 D> 11111110101110101110101110100` | 145 | 2 of 29 cells wrong, 655 times | `one_sided_word_stack_halt_sound` |
| `00000000000000000 C> 11010111010000000` | 341 | 5 of 33 cells wrong, once | `one_sided_word_stack_halt_sound` |
| `000000011111011111011111011111000 B> 111000000000000` | 557 | 9 of 47 cells wrong, 2 times | `one_sided_word_stack_halt_sound` |
| `0000000000001111101111101111101111101111100 C> 00000000000` | 777 | 14 of 53 cells wrong, once | `one_sided_word_stack_halt_sound` |
| `000000000000111110111110111110111110111110111110111110111110 D> 1111111110000000000000000000` | 2420 | 12 of 87 cells wrong, 2 times | `one_sided_word_stack_halt_sound` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 2490](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L2490): proved to halt together with `1LB---_1LC1RB_1LD1LF_1LE0LE_1RB1LD_1LA0RF`
- [verify/RWL_mod_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWL_mod_v3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Newer tracker: One table, two starts. Law proved in Rocq, plus a terminal regime: tapes of one specific form never halt. Open question: does the real run from blank reach that form?
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 54,525,951 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^24,000 steps (native).
- Our own model ran deeper, a run that the ledger does not count: 10^51200 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
