# What others know about 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RAHHH_1RB1LF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^21.1 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: POW; shield: partial; hazard: as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` (same sandpile law); E3 macro twin of `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`; busycoq `Eqv_*` merges `1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---` into this class.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` (Halving Tower family).
>
> Each half-tape stack encodes unary blocks $1^{a + 1}$ separated by single zeros (`encStack`),
> ordered from the tape head outward. The closed 2-mode 2nd-order digit-stack system has the
> configurations `A(L, R)` (state `A` reading the `0` separator between `encStack L` and
> `encStack R`) and `BR(L, R)` (state `B` reading the `0` separator between `encStack L` and
> `(encStack R).tail`). Below, `bumpHead` increments the head digit of a stack (pushing `0` onto an
> empty stack) and `tailWeight R` is the head digit of `R` (`0` if `R = []`).
>
> ## Accelerated Transition Rules
>
> ```text
> A(L, [])            -> BR(bumpHead L, [])
> A(L, [0])           -> A(1 :: bumpHead L, [])
> A(L, 0 :: e :: R)   -> Halt
> A(L, (d + 1) :: R)  -> A(d :: bumpHead L, R)
>
> BR([], R)           -> Halt
> BR(0 :: L, R)       -> A((tailWeight R + 1) :: L, R.tail)
> BR(1 :: L, R)       -> BR(bumpHead L, 0 :: tailWeight R :: R.tail)
> BR(2 :: L, R)       -> A((tailWeight R + 2) :: bumpHead L, R.tail)
> BR((a + 3) :: L, R) -> BR((a + 1) :: bumpHead L, (tailWeight R + 1) :: R.tail)
>
> Start: A([2, 0], []), reached after 16 raw TM steps
> ```
>
> ## Hardness
>
> *Hardness class:* Problem S4 — trigger **POW**, growth mass-conserving sandpile, shield partial.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` (same sandpile law); E3 macro twin of `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`; busycoq `Eqv_*` merges `1RB0LE_0RC1RB_1LC1RD_1RF0LA_0RD1LE_1RB---` into this
> class
>
> *Simulated horizon:* family-level
>
> *Why it is hard:* see `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_A
    (init []) [target]⊢⁺ (cfg_A [2, 0] [])
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg1 .BR [11] [1]
a_walk_right
    (k : ℕ) (l r : tape) : (l {{A}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{A}}> r)
f_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{F}} r) [target]⊢* (l <{{F}} (([1] ^ k) +> r))
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target]⊢⁺ (cfg_BR (bumpHead L) [])
rule_A_zero_nil
    (L : List ℕ) : (cfg_A L [0]) [target]⊢⁺ (cfg_A (1 :: bumpHead L) [])
rule_BR_nil
    (R : List ℕ) : ((cfg_BR [] R) [target]⊢⁺ (cfg_Halt_BR R)) ∧ (step target (cfg_Halt_BR R)).isNone
rule_BR_zero
    (L R : List ℕ) : (cfg_BR (0 :: L) R) [target]⊢⁺ (cfg_A ((tailWeight R + 1) :: L) R.tail)
rule_BR_one
    (L R : List ℕ) : (cfg_BR (1 :: L) R) [target]⊢⁺ (cfg_BR (bumpHead L) (0 :: tailWeight R :: R.tail))
rule_BR_two
    (L R : List ℕ) : (cfg_BR (2 :: L) R) [target]⊢⁺ (cfg_A ((tailWeight R + 2) :: bumpHead L) R.tail)
rule_BR_ge3
    (L R : List ℕ) (a : ℕ) : (cfg_BR ((a + 3) :: L) R) [target]⊢⁺ (cfg_BR ((a + 1) :: bumpHead L) ((tailWeight R + 1) :: R.tail))
rule_A_zero_cons
    (L R : List ℕ) (e : ℕ) : ((cfg_A L (0 :: e :: R)) [target]⊢⁺ (cfg_Halt_A L e R)) ∧ (step target (cfg_Halt_A L e R)).isNone
rule_A_succ_cons
    (L R : List ℕ) (d : ℕ) : (cfg_A L ((d + 1) :: R)) [target]⊢⁺ (cfg_A (d :: bumpHead L) R)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 0` | 2 | 1 of 1 cells wrong, 233,140 times | `rule_BR_nil` |
| `A> 0 1 0 1` | 3 | 1 of 3 cells wrong, 9,941 times | `rule_A_zero_cons` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A carry of value 2^t - 1 or 2^t - 2 at the end": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_CarryWaveShort.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_CarryWaveShort.v#L9): `to_zig:  wave i (2+n) (put L y) R -[i]=> zig i (1+y) n 1 L R`
- [verify/Eqv_WordPairs.v, line 7](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L7): `f_spec:  match f c with | Some c' => to_config b c -[machine b]->+ to_config b c' | None => halts (machine b) (to_config b c) end`
- [verify/Eqv_v2.v, line 24300](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L24300): proved to halt together with `1RB0LE_1RC---_1RD1RC_1LA0RA_0RB0LF_1RD1LF`
- [verify/Eqv_v2.v, line 25530](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L25530): proved to halt together with `1RB1LA_1LC0RC_1RE0LD_0RE0LA_1RF---_1RB1RF`

## Other repositories

- [Yeyito777/bbchallenge-discoveries: bb6-reductions/g16](https://github.com/Yeyito777/bbchallenge-discoveries/tree/36e60d3/bb6-reductions/g16) (11 files name this machine)

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 39,845,887 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^53.0 steps (trusted).
