# What others know about 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1LC1LB_1RE0LD_1RA0LB_HHH0RF_1RC0RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^9.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`.
>
> In the **Halving Tower (2-Adic Stack)** family, the machine enters a compact 2-mode (`BR`, `C`)
> asymmetric `(1, 2)`-separator digit-stack system (`0`-separators on the left, `00`-separators on
> the right) in 4 raw steps.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_C
    (init []) [target_tm]⊢⁺ (cfg_C [] [3])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
a_walk_right
    (k : ℕ) (l r : tape) : (l {{A}}> (([1] ^ k) +> r)) [target_tm]⊢* ((l <+ ([1] ^ k)) {{A}}> r)
b_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{B}} r) [target_tm]⊢* (l <{{B}} (([1] ^ k) +> r))
rule_BR_nil
    (R : List ℕ) : (cfg_BR [] R) [target_tm]⊢⁺ (cfg_C [] (tailWeight R :: R.tail))
rule_BR_zero_nil
    (R : List ℕ) : (cfg_BR [0] R) [target_tm]⊢⁺ (cfg_BR [] ((tailWeight R + 3) :: R.tail))
rule_BR_succ
    (a : ℕ) (L R : List ℕ) : (cfg_BR ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_BR L (a :: tailWeight R :: R.tail))
rule_C_nil
    (L : List ℕ) : ((cfg_C L []) [target_tm]⊢⁺ (cfg_Halt_C_nil L)) ∧ (step target_tm (cfg_Halt_C_nil L)).isNone
rule_C_zero
    (L R : List ℕ) : (cfg_C L (0 :: R)) [target_tm]⊢⁺ (cfg_C (0 :: bumpHead L) R)
rule_C_one_nil
    (L : List ℕ) : (cfg_C L [1]) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [3])
rule_C_ge2
    (L R : List ℕ) (d : ℕ) : (cfg_C L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead L) (d :: bumpHead R))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_C_peel_all
    (L R : List ℕ) (a d e k : ℕ) : (cfg_C (a :: L) ((d + 2 * k) :: e :: R)) [target_tm]⊢* (cfg_C ((a + k) :: L) (d :: (e + k) :: R))
rule_BR_zero_cons
    (b : ℕ) (L R : List ℕ) : (cfg_BR (0 :: b :: L) R) [target_tm]⊢⁺ (cfg_BR L ((b + tailWeight R + 4) :: R.tail))
rule_C_one_cons
    (L R : List ℕ) (e : ℕ) : (cfg_C L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) ((e + 4) :: R))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0` | 1 | 1 of 1 cells wrong, 326,425 times | `rule_C_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Unary blocks used up together": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.7e19 steps

## Used here

- DeepMind's map ran here for 48,234,495 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^39.3 steps (trusted).
