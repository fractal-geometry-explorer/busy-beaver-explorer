# What others know about 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^2,469 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`,
> a 6-mode (`B0`, `C0`, `D0`, `BL`, `CL`, `CR`) symmetric `(2, 2)`-separator pair-stack
> (`dSym = 1, sSym = 0`) with bounded `CR` lookahead.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
right_excursion_returns
    (W : tape) (R : List (ℕ × ℕ)) : ∃ cfg', ((W {{4}}> encRight R) [target_tm]⊢⁺ cfg') ∧ IsExcursionExit W cfg'
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Indv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Indv3.v): the same table started in another state.
- [verify/Indv5.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Indv5.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: An exact phase law. Other starts of this table were closed by deciders.
- Tracker: simulated to: 1.8e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^21.8 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^649 cells of tape without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- DeepMind states a deeper reach (10^2,469).
