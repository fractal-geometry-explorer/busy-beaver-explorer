# Mutant neighbours of the newly proved machines (23 December 2026)

Item 20 of `notes/brainstorm-50-dec23.md`: an open machine one transition away from a newly proved one, with the
same reachable rules, would inherit the proof's template. This note screens for such machines.

**Result: there is none.** No undecided machine is one transition away from any of the 13 machines decided by the
proofs merged into busycoq's BB6 branch since 14 December 2026 (pull requests 157, 158, 159, 156, 137, 53, 66, 92,
102 and 106; BB6 is at `2e09779` and has not moved since 21 December). That holds for all 720 renamings of the
states in both orientations, and it still holds when transitions that a machine stops using are ignored. No proof
was ported and no machine is decided.

Tool and raw output: [`../../../tools/mutant-neighbours/`](../../../tools/mutant-neighbours/).

## What is new compared with the 21 December screen

The 21 December screen (`holdouts/recent-proofs/upstream-template-screen-dec21.md`, in the merge-train patch
`upstream-template-screen.patch`) already counted differing table slots
between the same 13 machines and the 460 open machines that have a folder. This screen adds three things.

1. **Dead transitions do not count.** `tuse.c` runs every machine for 3·10^8 steps and records, for each table
   slot, how often it is used and its first and last use. A slot is *dead* if it is never used or not used after
   step 3·10^5, *live* if it is used after step 3·10^7, and *rare* in between (rare counts as live). The
   *effective* distance counts only slots that are live in at least one of the two machines. A neighbour that
   differs only in a start-up transition would then show up at effective distance 0. This is a heuristic: a slot
   used at exponentially growing intervals can look dead. It can only add candidates, never hide one. **It adds
   none**: for every pair within two transitions, each differing slot is live in both machines, with one exception
   listed below.
2. **All 466 undecided machines**, including the six on the list of 608 that have no folder here
   (`1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`, `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`,
   `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`, `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`,
   `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`, `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`).
3. **All 142 decided machines** on the decided side, not only the 13 new ones, so that the screen is a standing
   check: `run.sh` with a machine name screens one newly proved machine in about four minutes.

## The 13 newly proved machines ([`near-new-proofs-20261223.tsv`](../../../tools/mutant-neighbours/near-new-proofs-20261223.tsv))

| distance | newly proved | undecided | reading |
|---|---|---|---|
| 0 (same table, other start, mirrored) | `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` (PR 159, halts) | `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | the GoodPair twin; it has its own thread |
| 1 | none | none | |
| 2 | `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---` (PR 102, halts) | the eleven machines of the PR 93 family | known; both differing slots are live in both machines, so PR 102's run does not carry over |

## All 142 decided machines ([`near-all-20261223.tsv`](../../../tools/mutant-neighbours/near-all-20261223.tsv))

Five same-table pairs, 19 pairs one transition apart and 35 pairs two apart. All but one two-step pair lie in
families that the pages already describe:

- **The vampire family** (4 same-table pairs, 8 one-step pairs). The three machines that halt by computation
  (`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`, `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`,
  `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`) against the four open members
  (`1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA`, `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`,
  `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE`, `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---`).
- **The PR 159 twin** (1 same-table pair), as above.
- **The PR 93 family** (11 one-step pairs, 33 two-step pairs). `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE`
  (PR 109, halts) is one transition (F1, live in both) from eleven open machines. The machines of PR 100
  (`1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---`), PR 108 (`1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---`) and PR 102
  are each two transitions from the same eleven.
- **A counter pair** (1 two-step pair). `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC` (PR 58, never halts) against
  `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`. This is the one pair where a differing slot is dead: PR 58's machine
  uses F1 seven times, last at step 2,927. In the open machine F1 is the rebuild event (four uses, last at step
  702,460) and E1 differs in the bulk. Its README already names PR 58's machine.
- **Not noted before** (1 two-step pair). `1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA` (PR 44, never halts) against
  `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`, mirrored and started elsewhere; both differing slots are in the
  bulk of both runs. PR 44's proof is a closed set of hand-written tape shapes for its own machine, so nothing
  carries over without redoing it. This is recorded, not followed.

## Reproduce

```
./tools/mutant-neighbours/run.sh                 # all decided machines, about 5 minutes on 4 cores
./tools/mutant-neighbours/run.sh 1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---    # one newly proved machine
```

Evidence level: trusted computation (table comparison; the dead/live split is a heuristic from 3·10^8 steps).
