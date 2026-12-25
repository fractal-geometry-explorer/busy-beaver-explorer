# What others know about 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_HHH0RF_0LB0RD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^14.9 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: POW; shield: partial; hazard: as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`/`1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` (Halving Tower family).
>
> The left half-tape stack encodes unary blocks $1^{a + 1}$ separated by double zeros (`encStack2`),
> and the right half-tape stack encodes unary blocks $1^{d + 1}$ separated by single zeros
> (`encStack`), both ordered from the tape head outward. The closed 2-mode 2nd-order digit-stack
> system has the configurations `D(L, R)` (state `D` reading the `0` separator between `encStack2 L`
> and `encStack R`) and `AL(L, R)` (state `A` reading the `0` separator between `(encStack2 L).tail`
> and `encStack R`). Below, `bumpHead` increments the head digit of a stack (pushing `0` onto an
> empty stack) and `tailWeight L` is the head digit of `L` (`0` if `L = []`).
>
> ## Accelerated Transition Rules
>
> ```text
> D([], R)            -> AL([], bumpHead R)
> D(a :: L, R)        -> D(L, a :: bumpHead R)
>
> AL(L, [])           -> D(L.tail, [tailWeight L + 2])
> AL(L, 0 :: R)       -> Halt
> AL(L, 1 :: R)       -> D((tailWeight L + 2) :: L.tail, R)
> AL(L, 2 :: R)       -> AL(0 :: tailWeight L :: L.tail, bumpHead R)
> AL(L, (d + 3) :: R) -> AL((tailWeight L + 1) :: L.tail, (d + 1) :: bumpHead R)
>
> Start: D([3], [0]), reached after 23 raw TM steps
> ```
>
> ## Hardness
>
> *Hardness class:* S4 sibling — trigger **POW**, growth mass-conserving sandpile, shield partial
> (strict digit positivity blocks the sole $d=0$ halt).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`/`1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`
>
> *Simulated horizon:* family-level
>
> *Why it is hard:* E1 pair of `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB` (different seed)
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_D
    (init []) [target]⊢⁺ (cfg_D [3] [0])
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg1 .AL [1] [2, 2]
c_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{C}} r) [target]⊢* (l <{{C}} (([1] ^ k) +> r))
d_walk_right
    (k : ℕ) (l r : tape) : (l {{D}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{D}}> r)
rule_D_nil
    (R : List ℕ) : (cfg_D [] R) [target]⊢⁺ (cfg_AL [] (bumpHead R))
rule_AL_nil
    (L : List ℕ) : (cfg_AL L []) [target]⊢⁺ (cfg_D L.tail [tailWeight L + 2])
rule_AL_zero
    (L R : List ℕ) : ((cfg_AL L (0 :: R)) [target]⊢⁺ (cfg_Halt_AL L R)) ∧ (step target (cfg_Halt_AL L R)).isNone
rule_AL_one
    (L R : List ℕ) : (cfg_AL L (1 :: R)) [target]⊢⁺ (cfg_D ((tailWeight L + 2) :: L.tail) R)
rule_AL_two
    (L R : List ℕ) : (cfg_AL L (2 :: R)) [target]⊢⁺ (cfg_AL (0 :: tailWeight L :: L.tail) (bumpHead R))
rule_AL_ge3
    (d : ℕ) (L R : List ℕ) : (cfg_AL L ((d + 3) :: R)) [target]⊢⁺ (cfg_AL ((tailWeight L + 1) :: L.tail) ((d + 1) :: bumpHead R))
rule_D_cons
    (a : ℕ) (L R : List ℕ) : (cfg_D (a :: L) R) [target]⊢⁺ (cfg_D L (a :: bumpHead R))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 0` | 2 | 1 of 2 cells wrong, 222,460 times | `rule_AL_zero` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A carry of value 2^t - 1 or 2^t - 2 at the end": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v): the same table started in another state.
- [verify/Eqv_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 385,875,967 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^18.2 steps (trusted).
