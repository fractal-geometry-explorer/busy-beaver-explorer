# What others know about 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RAHHH.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^500.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
sd_prepend
    ∀ {m n : ℕ} {d : Dir} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}, (c₁ [target_tm]⊢^{m} c₂) → StepsDir n d c₂ c₃ → StepsDir (m + n) d c₁ c₃
sweep_C_11s_ms
    ∀ (q : ℕ) (l r : tape), (l {{2}}> (([1] ^ (2 * q)) +> r)) [target_tm]⊢^{2 * q} ((([10] ^ q) +> l) {{2}}> r)
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `F> 1` | 0 | never in this state on this cell | `one_sided_word_stack_halt_sound` |
| `B> 1 0 1` | 2 | 1 of 2 cells wrong, 11,538,649 times | `one_sided_word_stack_halt_sound` |
| `000000000000000000 C> 000000011111011111000000000000` | 863 | 12 of 47 cells wrong, once | `one_sided_word_stack_halt_sound` |
| `0100000111010111010111010111010111010111010111010 C> 00000000000` | 484 | 20 of 59 cells wrong, once | `one_sided_word_stack_halt_sound` |
| `0000000000000111010111010111010111010 B> 00000111110111110111111100000000000` | 998 | 17 of 71 cells wrong, once | `one_sided_word_stack_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/RWL_mod_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWL_mod_v3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow structural counter.
- Newer tracker: One table, two starts. Law proved in Rocq, plus a terminal regime: tapes of one specific form never halt. Open question: does the real run from blank reach that form?
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 88,080,383 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^19.5 steps (trusted).
- DeepMind states 10^500.4. Lean now proves no halt in the first 10^688695 steps (`lean/LongRun.lean`, 27 December 2026).
