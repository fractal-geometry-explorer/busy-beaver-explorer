# What others know about 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LEHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^40,443 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: None; trigger: as; shield: None; hazard: as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (community estimate).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`
> (https://wiki.bbchallenge.org/wiki/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---, which redirects to the
> wiki page of `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`).
>
> This machine is the transition table of `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` restarted from
> its state `D` and brought to tree normal form: reading its states `A`, `B`, `C`, `D`, `E`, `F` as
> the states `D`, `E`, `C`, `F`, `B`, `A` of that machine and mirroring the tape left/right, the two
> transition tables coincide, so both machines run the same closed pair-stack system. The proof below
> transports the closed stack witness of
> [`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`](./M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.lean)
> via `ClosedStackSystem.mirror`; only the blank-tape entry theorem `init_reaches_nontrivial` is
> specific to this start state.
>
> ## Hardness
>
> *Hardness class:* Wiki stack — trigger **as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (same table, started from its state `D`,
> mirrored)**, growth as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`, shield as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`.
>
> *Verdict (heuristic; community analysis, see the wiki page):* same dynamics as
> `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`; this is the start state analysed by @-d on the
> wiki (halting path of length 108, $\approx 235{,}000$ right-side words explored).
>
> *Hazard:* as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (community estimate)
>
> *Simulated horizon:* as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`
>
> *Why it is hard:* the proof is the relabelling and left/right mirror of the `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` proof with its own
> blank-tape entry (7 raw steps)
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_nontrivial
    ReachesPlus target (init []) (closedStackSystem.evalStackCfg StackMode.DR_n_n [(0, 0), (0, 0)] [(1, 0)])
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Other repositories

- [int-y1/proofs: BusyLean/BusyLean.lean](https://github.com/int-y1/proofs/tree/a730c63/BusyLean/BusyLean.lean)
- [int-y1/proofs: BusyLean/Individual/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---.lean](https://github.com/int-y1/proofs/tree/a730c63/BusyLean/Individual/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---.lean)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m44](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m44) (4 files name this machine)

## Wiki and community tracker

- Wiki: **probviously halting**, on the BB(6) page's probviously-halting list.
- Wiki pages that name it (export of 17 November 2026): [1RB--- 0RC0RE 1RD1RF 1LE0LB 1RC0LD 1RC1RA](https://wiki.bbchallenge.org/wiki/1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^114,345,000 steps (native).
