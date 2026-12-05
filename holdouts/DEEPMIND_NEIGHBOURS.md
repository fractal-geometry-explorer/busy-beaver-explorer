# Holdouts one transition from a DeepMind non-halting proof

Google DeepMind has proved many BB(6) tables never halt: 161 modules in
[google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) (`BusyBeaver/BB6/NonHalt`, commit `3647718`)
and the Rocq proofs in their busycoq pull requests (23, 47 to 54, 56, 67, 68, 78 to 80, 85 to 87, 90, 92, 95, 96).
Together that is 184 distinct tables (`tools/deepmind/neighbours/nonhalt_tables.txt`). Can a holdout that is one
transition away from one of them be settled by changing their proof a little? This page reports the search
(18 November 2026). All credit for the proofs it starts from goes to DeepMind.

**Result.** 10 open holdouts are one transition away from a DeepMind table, up to renaming states, exchanging left and
right, and starting in another state. They form 4 tables. None of DeepMind's proofs carries over unchanged. For one
holdout, Lean now proves that it halts exactly when DeepMind's table, started in another state, halts. For the
others the search found exactly which of DeepMind's lemmas fail and why.

## Method

`tools/deepmind/neighbours/screen.py` renames the states of each of the 608 holdouts in all 720 ways, with and
without a mirror, and looks for a DeepMind table that differs in at most one of the 12 transitions. The holdout's start
state may become any state, so a match can be "DeepMind's table with one transition changed, started elsewhere".
The output is `tools/deepmind/neighbours/neighbours.json`. 30 holdouts are DeepMind's own proved machines. 10 others
are one transition away.

For each match, DeepMind's step lemmas were run again by simulation on the holdout's table. These are the lemmas
their Lean proofs check by `execute` or `decide` on tapes with symbolic ends. `seg.py` runs a machine from such a
configuration and fails if it reads the symbolic part. `vkq.py` and `u3.py` restate two of their proofs' lemma lists.
On DeepMind's own tables every lemma passes, which checks the restatement.

## The four tables

### 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB: a reduction proved in Lean

DeepMind proves `1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA` never halts from state A, with a large run
certificate (`M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean`, 18,380 lines: macro rules, 46 run chunks and a final
"glider" configuration). Started in state C instead, with states renamed to tree normal form, that table is
`1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`. That machine is not on the list. The holdout differs from it only in
B0 (`1LC` against `1RC`).

- B is entered only by `1RB`, so whenever the machine is in B the cell to its left is 1. Where the other machine does
  B0 in one step, the holdout does `1LC` and then C1 (`1RC`). It is then in the same configuration after two steps.
- In 4·10⁸ steps the two runs give the same tape at all 9,783 F0 events, with the holdout about 9% slower.
- **Lean proof:** `holdouts/1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB/lean/SyncDM.lean`, `halts_iff`. It is a
  re-sync certificate (`TM.Sync`, found by `tools/py/syncpair.py` with windows of 2 cells, 67 abstract
  configurations) and checks in 3 seconds. It states that the holdout halts from blank tape if and only if
  `1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` does.

This does not settle the holdout. DeepMind's certificate starts from state A. The runs from A and from C never share a
configuration at F0 events in 4·10⁸ steps. DeepMind's macro rules are facts about the table, so they hold for both
starts. What is missing is a new run certificate from state C, which needs their search tool or a reimplementation of
it.

### 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA--- and its three other starts

The holdouts are `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`, `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`,
`1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` and `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`. They are one table
started in four states. DeepMind proves the neighbouring table `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RA---` from all
four starts. Their proofs use the word calculus `WordVKQ` (`Calculi/WordCalculusF.lean`, `WordCalculusG.lean`). In it,
the tape right of the head is a list of words V, K, Q and primed copies. A pass through the tape is a sequence of
calls that obey 12 segment rules (`SegSpec`). A potential argument on the word list (`Traj114.Good`) shows that the
passes go on forever.

The holdout changes E1 from `1RF` to `0RF`.

- 11 of the 12 segment rules still hold.
- The rule `seg_ca_V` (one `ca` call on V gives one `ch` call and leaves Vp) becomes `[ca] → [ch, ca, ca]`, through
  the left words `0001`, `0111` and `0101`, still leaving Vp. So each such segment makes three calls instead of one.
- Two of the seven turnaround pieces (`zP0`, `zP4`) also fail, because the left end of the tape is built differently.

DeepMind's potential argument counts calls, so it would have to be redone for the new call pattern. That is a new
proof, not an edit.

### 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- and 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---

These two holdouts are one table started in two states. DeepMind proves the neighbouring table from four starts. All
four proofs go back to `M_1RB0LD_1RC0RE_1LD0RE_1LA0LA_1RB1RF_1RBHHH.lean`. Its model is a stack of counters on the
left and items `00`/`01` on the right (`cfgC`, `cfgD`, `cfgE`), with 11 macro rules and a numerical invariant. In that
frame the holdout changes C1 from `0RE` to `0RA`.

- Every macro rule still holds except where it produces an E configuration with counter 0. These are `step_D0`,
  `step_C_nil_item00_to_E` and `step_D1` with c = 0, and `step_E3` with c₂ = 0 (`u3.py`).
- The reason: after C1, if the next cell is 0, the two machines agree again one step later (E0 = A0 = `1RB`). If it
  is 1, DeepMind's machine goes E1 → F. This is one of its two routes into F, the state whose 1-transition halts.
  The holdout does A1 (`0LD`) instead.
- So the holdout never takes this route into F. From the c₂ = 0 case of `step_E3` it runs for hundreds of steps
  without returning to one of DeepMind's configuration forms.

New macro rules for counter 0 would be needed, and then a new invariant.

### 1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---, 1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---, 1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE

One table, three starts. It is one transition from three DeepMind tables, which differ from it in the same slot
(`1LA`, `1LB`, `1RB` in place of `0RA`). DeepMind's own repository classes these three holdouts as cryptids
(`Accelerations/…`, kind `cryptid`), so they were not attempted here.

## Refresh, 5 December 2026: every proved table, not only DeepMind's

The first screen used 184 DeepMind tables. `tools/deepmind/neighbours/refresh.py` screens the 497 holdouts still open
here against every table proved anywhere since: all 6-state tables in busycoq's `verify/` (BB6 branch 69c20cb, which
holds the merged PRs 100 to 125, FIBv7, SpaghettiS16FAR, CubicMachines and PR_SOMDC23Halt), every BB6 `NonHalt` and
`Halt` module of cryptids main (ab67d84, after PRs 37, 42, 45, 60, 61, 68), and every holdout decided in this
repository. That is 240,645 tables, most of them from busycoq's decider lists. Files that only name holdouts are left
out: the equivalence lists `Eqv*.v`, the AntiHydra and CubicCap reductions, and five individual files that hold an
open holdout itself. The result is `tools/deepmind/neighbours/neighbours_20261205.json`.

- **245 open holdouts are one transition from a proved table.** For 148 of them the only neighbours are in decider
  lists (CTL, RWL_mod, CPS, NG, Ind, TC). Those deciders were already run on the holdouts, so a certificate of a
  neighbour is not expected to carry over.
- **97 have a neighbour with an individual proof, 66 of them a non-halting proof from the same start.** 39 of
  those 66 were already tried by the 24 Nov template transplants (BUSYCOQ_TEMPLATES.md), the translated counter below
  among them. Of the 27 new ones:
  - 24 are F05 machines (one five-state core, only F0 varied) next to `TCv3.v` or `Sk1like_TC_v1.v`. Their
    neighbours are F0 variants proved as translated cyclers, or by the template whose `RInc_spec` already fails on
    other F05 machines, so these were not pursued.
  - `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` is next to two `LongLoopv3.v` machines (D1 changed, mirrored). Those
    proofs need segment tables made by a busycoq search that is not published. Not attempted.
  - `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` is next to a translated cycler of `TCv3.v` in F1, the transition
    that leads towards the halt, so the cycle does not carry over.
  - `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` is the third table of the first screen, which cryptids classes as a
    cryptid.
- **43 holdouts are a proved table started in another state** (mostly busycoq decider lists). No run from the
  holdout's start shares a configuration with the proved start in the first 200,000 steps (`sync.c` check in the
  project notes), so none of these settles anything.

### The translated counter: everything holds except the end of an epoch

The best match is the one the leads list named: `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` differs from busycoq's
`1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA` (`PR_TranslatedCounter.v`) only in D0. busycoq's proof is written for
any machine that satisfies 36 hypotheses. With busycoq's own parameters, 35 of them hold for this holdout **and**
for its sibling `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`. This is checked in Coq, in
`holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/TCNeighbour.v`. The 24 Nov transplant reported only
"`nonhalt` fails". The one hypothesis that fails is `exhaust`, the end of an epoch, the only place where state D
reads a 0. The holdout leaves `0^10 1^12 001111` where busycoq's machine leaves `0^10 1^12 0111`, so the counter
after the merge is different. Closing the gap means redoing busycoq's epoch arithmetic for the holdout's words. The
machine READMEs give the details.

## Reproducing

    python3 tools/deepmind/neighbours/screen.py BB6_holdouts_608.txt tools/deepmind/neighbours/nonhalt_tables.txt out.json
    python3 tools/deepmind/neighbours/vkq.py 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA1RF_0RA--- 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---
    python3 tools/deepmind/neighbours/u3.py 1RB0LD_1RC0RE_1LD0RE_1LA0LA_1RB1RF_1RB--- 1RB0LD_1RC0RE_1LD0RA_1LA0LA_1RB1RF_1RB---
    holdouts/1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB/lean/check.sh
    python3 tools/deepmind/neighbours/refresh.py BUSYCOQ/verify CRYPTIDS/BusyBeaver/BB6 out.json   # 5 Dec refresh, ~20 s
    sh holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/check.sh BUSYCOQ                  # Coq 8.20.1, ~10 min
