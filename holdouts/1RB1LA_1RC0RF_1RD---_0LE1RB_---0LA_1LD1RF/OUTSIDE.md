# What others know about 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LA_1RC0RF_1RDHHH_0LE1RB_HHH0LA_1LD1RF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^11.3 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting, slowly critical; trigger: POW; shield: partial; hazard: 846 exposures in $10^7$ steps ($14\to35\to90\to275$ fresh starts per decade), $\approx0.05$ expected halts per decade; near-misses $4,13,61,65,252,513,1020,1027$.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver machine
> `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`
> (https://wiki.bbchallenge.org/wiki/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF).
>
> Each half-tape stack encodes unary blocks $1^{a + 1}$ separated by single zeros (`encStack`),
> ordered from the tape head outward. Starting from `init []`, the machine enters a closed 2-mode
> (`D`, `FR`) 2nd-order digit-stack system in 3 raw steps.
>
> ## Hardness
>
> *Hardness class:* Problem S5 — trigger **POW (Mersenne bottom rung $2^k-1$)**, growth —, shield
> partial (the empty-stack halt is unreachable).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting, slowly critical.
>
> *Hazard:* 846 exposures in $10^7$ steps ($14\to35\to90\to275$ fresh starts per decade),
> $\approx0.05$ expected halts per decade; near-misses $4,13,61,65,252,513,1020,1027$
>
> *Simulated horizon:* $10^7$ macro-steps (exact)
>
> *Why it is hard:* the community's *Sweeper* re-measured; two-mode halving sweeper
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_D
    (init []) [target]⊢⁺ (cfg_D [2] [])
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg1 .FR [4, 0] [0]
a_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{A}} r) [target]⊢* (l <{{A}} (([1] ^ k) +> r))
f_walk_right
    (k : ℕ) (l r : tape) : (l {{F}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{F}}> r)
rule_D_nil
    (R : List ℕ) : ((cfg_D [] R) [target]⊢⁺ (cfg_Halt_D_nil R)) ∧ (step target (cfg_Halt_D_nil R)).isNone
rule_D_zero_nil
    (L : List ℕ) : (cfg_D (0 :: L) []) [target]⊢⁺ (cfg_D (bumpHead (bumpHead (bumpHead L))) [])
rule_D_zero_zero_nil
    (L : List ℕ) : (cfg_D (0 :: L) [0]) [target]⊢⁺ (cfg_D (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead L)))))) [])
rule_D_zero_one
    (L R : List ℕ) : (cfg_D (0 :: L) (1 :: R)) [target]⊢⁺ (cfg_D (bumpHead (bumpHead (bumpHead (bumpHead L)))) (bumpHead R))
rule_D_zero_ge2
    (L R : List ℕ) (d : ℕ) : (cfg_D (0 :: L) ((d + 2) :: R)) [target]⊢⁺ (cfg_FR (d :: bumpHead (bumpHead (bumpHead (bumpHead L)))) (bumpHead R))
rule_D_one
    (L R : List ℕ) : (cfg_D (1 :: L) R) [target]⊢⁺ (cfg_D (bumpHead L) (0 :: R))
rule_D_ge2
    (L R : List ℕ) (a : ℕ) : (cfg_D ((a + 2) :: L) R) [target]⊢⁺ (cfg_FR (a :: bumpHead L) (0 :: R))
rule_FR_nil
    (R : List ℕ) : (cfg_FR [] R) [target]⊢⁺ (cfg_D [] (tailWeight R :: R.tail))
rule_D_zero_zero_cons
    (L R : List ℕ) (e : ℕ) : ((cfg_D (0 :: L) (0 :: e :: R)) [target]⊢⁺ (cfg_Halt_D_zero L e R)) ∧ (step target (cfg_Halt_D_zero L e R)).isNone
rule_FR_cons_nil
    (L : List ℕ) (a : ℕ) : (cfg_FR (a :: L) []) [target]⊢⁺ (cfg_D (a :: L) [0])
rule_FR_cons_zero
    (L R : List ℕ) (a : ℕ) : (cfg_FR (a :: L) (0 :: R)) [target]⊢⁺ (cfg_D (a :: L) (bumpHead R))
rule_FR_cons_succ
    (L R : List ℕ) (a d : ℕ) : (cfg_FR (a :: L) ((d + 1) :: R)) [target]⊢⁺ (cfg_FR (d :: a :: L) (bumpHead R))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 D> 0` | 1 | 1 of 1 cells wrong, 338,665 times | `rule_D_nil` |
| `0 1 D> 0 1 0 1` | 7 | 1 of 5 cells wrong, 2,526 times | `rule_D_zero_zero_cons` |

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1828](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1828): proved to halt together with `1RB0LE_1RC0RF_1RD---_0LA1RB_1RB1LE_1LD1RF`
- [verify/Eqv_v2.v, line 19120](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L19120): proved to halt together with `1RB---_0LC1RE_---0LD_1RE1LD_1RA0RF_1LB1RF`
- [verify/RWLAccHaltv2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv2.v): the same table started in another state.

## Other repositories

- [rwst/bbchallenge: 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF) (8 files name this machine)
- [rwst/bbchallenge: 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/era-sim](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/era-sim) (2 files name this machine)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)

## Wiki and community tracker

- Wiki: **potential Cryptid**, chaotic.
- Wiki pages that name it (export of 17 November 2026): [1RB1LA 1RC0RF 1RD--- 0LE1RB ---0LA 1LD1RF](https://wiki.bbchallenge.org/wiki/1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)).
- Tracker class: Cubic Mess.
- Tracker note: Potential cryptid. One of 3 holdouts with 2 undefined transitions, may be cryptid. 10^14 doesn't halt. Analysed thoroughly using formal proofs from Claude Opus 4.6.
- Newer tracker: Others have worked on it or discussed it.

## Used here

- DeepMind's map ran here for 35,651,583 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^36.7 steps (trusted).
