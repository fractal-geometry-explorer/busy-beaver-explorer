# What others know about 1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1REHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^9,093 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously halting; trigger: as; shield: None; hazard: as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (community estimate).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`
> (https://wiki.bbchallenge.org/wiki/1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---, which redirects to the
> wiki page of `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`).
>
> This machine is the transition table of `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` restarted from
> its state `C` and brought to tree normal form: reading its states `A`, `B`, `C`, `D`, `E`, `F` as
> the states `C`, `D`, `E`, `F`, `B`, `A` of that machine, the two transition tables coincide, so both
> machines run the same closed pair-stack system. The proof below transports the closed stack witness
> of [`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`](./M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.lean)
> via `ClosedStackSystem.relabel`; only the blank-tape entry theorem `init_reaches_nontrivial` is
> specific to this start state.
>
> ## Hardness
>
> *Hardness class:* Wiki stack — trigger **as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (same table, started from its state `C`)**, growth
> as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`, shield as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`.
>
> *Verdict (heuristic; community analysis, see the wiki page):* same dynamics as
> `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (wiki: "when the TM starts on any starting state,
> it exhibits the same probviously halting behaviour").
>
> *Hazard:* as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` (community estimate)
>
> *Simulated horizon:* as `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`
>
> *Why it is hard:* the proof is the state relabelling of the `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` proof with its own blank-tape entry
> (12 raw steps)
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_nontrivial
    ReachesPlus target (init []) (closedStackSystem.evalStackCfg StackMode.DR_n_n [(3, 0)] [(0, 0), (0, 0)])
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Wiki: no wiki page of its own; mentioned on the page 1RB--- 0RC0RE 1RD1RF 1LE0LB 1RC0LD 1RC1RA.
- Wiki pages that name it (export of 17 November 2026): [1RB--- 0RC0RE 1RD1RF 1LE0LB 1RC0LD 1RC1RA](https://wiki.bbchallenge.org/wiki/1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA).
- Tracker class: Bell-like.
- Tracker note: Could be solvable
- Newer tracker: Others have worked on it or discussed it.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^114,345,000 steps (native).
