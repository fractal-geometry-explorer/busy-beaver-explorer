# What others know about 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_1RC1RA_1RD1RE_1LCHHH_0RB1LF_1RA0LE.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LA_1RC1RA_1RD1RE_1LCHHH_0RB1LF_1RA0LE.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm` (`G511` sibling):
> - **3 nullary control modes (`StackMode`, `3 ≤ 6`):** `mCR` (`q = 1`), `mAL` (`q = 5`), `mBL` (`q = 0`),
>   eliminating 3 raw TM states (`q ∈ {2, 3, 4}`, witness `q_elim = 2`).
> - **Zero cushions (`modePfxL = []`, `modePfxR = []`).**
> - **Nowhere-dense left word-stack alphabet (`3 ≤ 5`, `NoFactor [0, 0, 1]`):**
>   `L1 = [1]`, `L01 = [0, 1]`, `L011 = [0, 1, 1]` (designated).
> - **Dense right word-stack alphabet (`3 ≤ 5`):**
>   `R0 = [0]`, `R1 = [1]`, `R01 = [0, 1]` (designated).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** purely local window/head/tail invariants.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
walk_mBL_L1
    (k : ℕ) (L R : tape) : (((([1] ^ k) +> L) <{{0}} R)) [target_tm]⊢^{k} (L <{{0}} (([0] ^ k) +> R))
walk_mAL_11
    (k : ℕ) (L R : tape) : (((([11] ^ k) +> L) <{{5}} R)) [target_tm]⊢^{2 * k} (L <{{5}} (([10] ^ k) +> R))
walk_mCR_10
    (k : ℕ) (L R : tape) : (L {{1}}> (([10] ^ k) +> R)) [target_tm]⊢^{2 * k} (((([11] ^ k) +> L) {{1}}> R))
tm_mBL_nil
    (R : tape) : ((blank <{{0}} R) [target_tm]⊢^{1} ((1 >> blank) {{1}}> R))
tm_mBL_0
    (L : tape) (R : tape) : (((0 >> L) <{{0}} R) [target_tm]⊢^{1} ((1 >> L) {{1}}> R))
tm_mAL_nil
    (R : tape) : ((blank <{{5}} (1 >> (0 >> R))) [target_tm]⊢^{3} (blank <{{0}} (0 >> (0 >> (0 >> R)))))
tm_mAL_odd_nil
    (R : tape) : (((1 >> blank) <{{5}} R) [target_tm]⊢^{2} (blank {{1}}> (0 >> R)))
tm_mAL_odd_0
    (L : tape) (R : tape) : (((1 >> (0 >> L)) <{{5}} R) [target_tm]⊢^{2} ((0 >> L) {{1}}> (0 >> R)))
tm_mAL_L01_0
    (L : tape) (R : tape) : (((0 >> (1 >> L)) <{{5}} (1 >> (0 >> R))) [target_tm]⊢^{3} ((1 >> L) <{{0}} (0 >> (0 >> (0 >> R)))))
tm_mAL_L01_succ
    (L : tape) (R : tape) : (((0 >> (1 >> (0 >> (1 >> L)))) <{{5}} (1 >> (0 >> R))) [target_tm]⊢^{5} ((1 >> (1 >> L)) {{1}}> (0 >> (0 >> (0 >> (0 >> R))))))
tm_mAL_L011_0
    (L : tape) (R : tape) : (((0 >> (1 >> (1 >> L))) <{{5}} (1 >> (0 >> R))) [target_tm]⊢^{3} ((1 >> (1 >> L)) <{{0}} (0 >> (0 >> (0 >> R)))))
tm_mAL_L011_succ
    (L : tape) (R : tape) : (((0 >> (1 >> (1 >> (0 >> (1 >> (1 >> L)))))) <{{5}} (1 >> (0 >> R))) [target_tm]⊢^{6} ((1 >> (1 >> (1 >> L))) {{1}}> (0 >> (0 >> (0 >> (0 >> (0 >> R)))))))
tm_mCR_nil
    (L : tape) : ((L {{1}}> blank) [target_tm]⊢^{7} (L <{{5}} (1 >> (0 >> (1 >> blank)))))
tm_mCR_010
    (L : tape) (R : tape) : ((L {{1}}> (0 >> (1 >> (0 >> R)))) [target_tm]⊢^{3} ((0 >> (1 >> (1 >> L))) {{1}}> R))
tm_mCR_011
    (L : tape) (R : tape) : ((L {{1}}> (0 >> (1 >> (1 >> R)))) [target_tm]⊢^{5} (L <{{5}} (1 >> (0 >> (1 >> R)))))
tm_mCR_10
    (L : tape) (R : tape) : ((L {{1}}> (1 >> (0 >> R))) [target_tm]⊢^{2} ((1 >> (1 >> L)) {{1}}> R))
tm_mCR_1_nil
    (L : tape) : ((L {{1}}> (1 >> blank)) [target_tm]⊢^{2} ((1 >> (1 >> L)) {{1}}> blank))
tm_mCR_11
    (L : tape) (R : tape) : ((L {{1}}> (1 >> (1 >> R))) [target_tm]⊢^{3} (L <{{0}} (0 >> (0 >> R))))
tm_mCR_11_exit_succ
    (L : tape) (R : tape) : ((L {{1}}> (1 >> (1 >> R))) [target_tm]⊢^{2} ((1 >> L) <{{0}} (0 >> R)))
tm_bounce_000
    (L : tape) (R : tape) : ((L {{1}}> (0 >> (0 >> (0 >> R)))) [target_tm]⊢^{7} (L <{{5}} (1 >> (0 >> (1 >> R)))))
symRunB_sound
    (n : ℕ) {dirR dirR' : Bool} {q q' : RawQ} {l r l' r' : List Bool} (h : symRunB n dirR q l r = some (dirR', q', l', r')) (R : tape) : (symCfgB dirR q l r R) [target_tm]⊢^{n} (symCfgB dirR' q' l' r' R)
tm_mAL_L011_3_special
    (R : tape) : ((appendB specialInitLB blank <{{5}} appendB specialInitRB R) [target_tm]⊢^{467} (blank {{1}}> appendB specialExpRB R))
halt_mCR_001
    (L R : tape) : ∃ cfg_h, ((L {{1}}> (0 >> 0 >> 1 >> R)) [target_tm]⊢^{2} cfg_h) ∧ (step target_tm cfg_h).isNone
halt_mCR_0_111
    (L R : tape) : ∃ cfg_h, (((0 >> L) {{1}}> (1 >> 1 >> 1 >> R)) [target_tm]⊢^{6} cfg_h) ∧ (step target_tm cfg_h).isNone
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
tm_mCR_R01_prefix
    (d : ℕ) (L : List (TokL × ℕ)) (r2 : tape) : ((encGuardedHalf specL L {{1}}> (([01] ^ (d + 1)) +> (0 >> r2))) [target_tm]⊢^{2 * d + 3} (encGuardedHalf specL (lOutR01 d L) {{1}}> r2))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 0 1` | 2 | 1 of 2 cells wrong, 9,671,234 times; always the cell 2 to the right | `halt_mCR_001`, `one_sided_word_stack_halt_sound` |
| `0 B> 1 1 1` | 6 | 1 of 3 cells wrong, 9,671,003 times | `halt_mCR_0_111`, `one_sided_word_stack_halt_sound` |
| `0 F> 0 1 1` | 6 | 2 of 3 cells wrong, 4,835,509 times | `one_sided_word_stack_halt_sound` |
| `0 F> 1 0 1` | 4 | 2 of 3 cells wrong, 4,835,938 times | `one_sided_word_stack_halt_sound` |
| `F> 0 0 0 0 1` | 4 | 3 of 4 cells wrong, 4,835,509 times | `one_sided_word_stack_halt_sound` |
| `B> 0 1 0 1 1 1` | 9 | 1 of 5 cells wrong, 9,671,003 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 B> 0 0 0 1` | 29 | 1 of 6 cells wrong, 429 times; always the cell 1 to the right | `one_sided_word_stack_halt_sound` |
| `F> 0 0 1 0 0 0 1` | 6 | 3 of 6 cells wrong, once | `one_sided_word_stack_halt_sound` |

31 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The parity law of the 0-runs": used in a proof. DeepMind's shapes are complete: every halt passes one of them. That pointed at the one step here that rested on reading the table, and it is now a Lean theorem (`halts_blank_iff_B`, `lean/OnlyWayIn.lean`): the machine halts if and only if the run reaches B> 0 0 1. The parity law itself is untouched.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 11871](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L11871): proved to halt together with `1LB0RA_1LC1LA_1LD1LF_1RE---_1LA0RF_0LB1RE`

## Wiki and community tracker

- Tracker class: Counter Class 2.
- Newer tracker: One entry away from a table whose two-stack law is proved in Rocq. A halt needs parity defects on a small item, never seen.
- Tracker: simulated to: 8.4e12 steps

## Used here

- DeepMind's map ran here for 26,738,687 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^14.8 steps (trusted).
