# What others know about 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_HHH0LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: 2nd-Order Stride-k Digit-Stack. Their stated simulation reach: 10^8.2 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting (wiki cryptid); trigger: era-recursive; shield: none; hazard: not quantified; perturbed all-even seeds halt in Era 2/3 (bottom extension recurrence).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver machine
> `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB`
> (https://wiki.bbchallenge.org/wiki/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB).
>
> Each half-tape stack encodes unary blocks $1^{3a + 2}$ separated by single zeros, ordered from the
> tape head outward. Starting from `init []`, the machine enters a closed 2-mode (`SweepR`, `CarryD`)
> 2nd-order digit-stack system in 14 raw steps.
>
> ## Hardness
>
> *Hardness class:* Wiki stack — trigger **era-recursive (3-case bottom-extension recurrence)**,
> growth doubly-exponential era lengths ($T_0..T_3 = 1, 2, 8, 256$), shield none closed (all-even
> $R$ + $L.\mathrm{last}=0$ refuted across eras).
>
> *Verdict (heuristic; community analysis, see the wiki page):* probviously non-halting (wiki
> cryptid).
>
> *Hazard:* not quantified; perturbed all-even seeds halt in Era 2/3 (bottom extension recurrence)
>
> *Simulated horizon:* pumping test: 46 perturbed configurations, 0 halts in $10^5$ steps
>
> *Why it is hard:* exact 3-case composition theorem verified on all 1,024 stacks of weight $\le10$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
rule_odd_carry_init
    (L : List ℕ) (j : ℕ) : (cfg_SweepR ((2 * j + 1) :: L) []) [target]⊢⁺ (cfg_CarryD L [2 * j + 2])
init_to_CarryD
    (init []) [target]⊢⁺ (cfg_CarryD [0] [0])
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg1 .CarryD [0] [0, 2]
step_C_triple
    (l r : tape) : (l {{C}}> ([1] ^ 3 +> r)) [target]⊢⁺ ((l <+ ([1] ^ 3)) {{C}}> r)
loop_C_sweep
    (k : ℕ) (l r : tape) : (l {{C}}> ([1] ^ (3 * k) +> r)) [target]⊢* ((l <+ ([1] ^ (3 * k))) {{C}}> r)
loop_D_rewind
    (n : ℕ) (l r : tape) : ((l <+ ([1] ^ (2 * n))) <{{D}} r) [target]⊢* (l <{{D}} (([1] ^ (2 * n)) +> r))
rule_sweepR_nil_nil
    (cfg_SweepR [] []) [target]⊢⁺ (cfg_CarryD [0] [0])
rule_sweepR_step
    (L R : List ℕ) (c : ℕ) : (cfg_SweepR L (c :: R)) [target]⊢⁺ (cfg_SweepR (c :: L) R)
sweepA_step
    (L R : List ℕ) (c : ℕ) : (⟨some A, ⟨0, encStack1 L, encStack1 (c :: R)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target]⊢⁺ (cfg_SweepR (c :: L) R)
right_bounce_to_RewindD
    (L : List ℕ) (a : ℕ) : (cfg_SweepR (a :: L) []) [target]⊢⁺ (cfg_RewindD L a [])
carry_zero_to_RewindD
    (L R : List ℕ) (a : ℕ) : (cfg_CarryD (0 :: a :: L) R) [target]⊢⁺ (cfg_RewindD L a R)
rewindD_even
    (L R : List ℕ) (m : ℕ) : (cfg_RewindD L (2 * m) R) [target]⊢⁺ (cfg_SweepR ((2 * m + 1) :: L) R)
rewindD_odd
    (L R : List ℕ) (m : ℕ) : (cfg_RewindD L (2 * m + 1) R) [target]⊢* (cfg_CarryD L ((2 * m + 2) :: R))
rule_even_bump
    (L : List ℕ) (j : ℕ) : (cfg_SweepR ((2 * j) :: L) []) [target]⊢⁺ (cfg_SweepR ((2 * j + 1) :: L) [])
rule_carryD_split_step
    (L R : List ℕ) (a : ℕ) : (cfg_CarryD ((a + 1) :: L) R) [target]⊢⁺ (cfg_CarryD (a :: L) (0 :: R))
rule_carryD_absorb_even
    (L R : List ℕ) (m : ℕ) : (cfg_CarryD (0 :: (2 * m) :: L) R) [target]⊢⁺ (cfg_SweepR ((2 * m + 1) :: L) R)
rule_carryD_prop_odd
    (L R : List ℕ) (m : ℕ) : (cfg_CarryD (0 :: (2 * m + 1) :: L) R) [target]⊢⁺ (cfg_CarryD L ((2 * m + 2) :: R))
rule_overflow_start
    (R : List ℕ) : (cfg_CarryD [0] R) [target]⊢⁺ (cfg_ShiftC [0] R)
rule_shiftC_step
    (L R : List ℕ) (d : ℕ) : (cfg_ShiftC L (d :: R)) [target]⊢⁺ (cfg_ShiftC (d :: L) R)
rule_shiftC_end
    (L : List ℕ) : (cfg_ShiftC L []) [target]⊢⁺ (cfg_CarryD L [0])
rule_shiftC_all
    (R L : List ℕ) : (cfg_ShiftC L R) [target]⊢* (cfg_ShiftC (R.reverse ++ L) [])
rule_left_shift_overflow
    (R : List ℕ) : (cfg_CarryD [0] R) [target]⊢⁺ (cfg_CarryD (R.reverse ++ [0]) [0])
rule_left_halt
    (R : List ℕ) : ((cfg_CarryD [] R) [target]⊢⁺ (cfg_Halt R)) ∧ (step target (cfg_Halt R)).isNone
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 D> 0` | 1 | 1 of 1 cells wrong, 14,771 times | `rule_left_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10070](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10070): proved to halt together with `1RB0RB_1RC0LA_1LD1RA_1RB1LE_0LF1LD_---0LB`

## Other repositories

- [rwst/bbchallenge: 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB) (4 files name this machine)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid (Racheline, February 2025).
- Wiki pages that name it (export of 17 November 2026): [1RB1LD 1RC0LE 1LA1RE 0LF1LA 1RB0RB ---0LB](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Shift-overflow bouncer counter, listed as a cryptid.
- Tracker note: Probviously halting cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^16.8 steps (trusted).
