# Mutation sensitivity map of the open holdouts (4 December 2026)

Item 21 of `notes/next-30-20261204.md`: change each transition of each open machine and record which variants
cheap deciders then settle. Interactive page: [`pages/holdouts/mutation-map.html`](../../../pages/holdouts/mutation-map.html).
Data: [`mutation-map.json`](mutation-map.json) (summary) and `pages/holdouts/mutation-map-data.json` (every variant).

**This decides nothing.** It is a screen of 125,189 machines that are not holdouts. Its use is to show, for each open
machine, which transitions its hard behaviour depends on.

## What was run

- **Machines.** The 495 holdouts this repository does not mark as decided (the list of the globcycle sweep).
- **Variants.** For each of the 11 real transitions, the 23 other values (write 0 or 1, move L or R, next state A to F).
  The halt transition is left out: filling it in removes the only halt, so those variants trivially never halt.
  That gives 253 variants per machine, 125,189 in all.
- **Deciders, in order** ([`tools/py/mutmap/mutmap.py`](../../../tools/py/mutmap/mutmap.py), longrun job
  `mutation-map-494`, 1.7 hours on 4 cores):
  1. `tcyc` to 2·10⁶ steps: a halt, or a translated cycle at record events;
  2. `bkr`: backward reasoning to depth 40;
  3. `ngramcps`: windows 2, 3, 4, 5, history 1 at windows 2 and 3, LRU history at window 3;
  4. for the survivors, `tcyc` to 10⁸ steps;
  5. for the survivors, 16 FAR settings of mxdys's `main.exe` (CPS_LRU and RWL_mod, `maxT` 10⁶; list in `far_actions.txt`).
- **Use of each transition.** `tools/c/tuse.c` counts how often the original machine uses each transition in its
  first 10⁸ steps, and the first and last step. A transition is **bulk** if it is at least 1 step in 10⁴, **rare** if
  less but still used after step 10⁶, **transient** if it is not used after step 10⁶.

### Checks

- The first 40 originals all come out open in stages 1 to 3 (a decider claiming one of them would be a bug).
- 3,000 random variants that `tcyc` called translated cyclers were run directly for 10⁸ steps: none halts.
- The TNF normaliser (`tnf.py`) maps all 608 machines of bbchallenge's holdout list to themselves.

## Results

| | variants | share |
|---|---:|---:|
| halt within 10⁸ steps | 30,843 | 24.6% |
| never halt, translated cycler | 76,189 | 60.9% |
| never halt, backward reasoning | 6,059 | 4.8% |
| never halt, n-gram CPS | 9,927 | 7.9% |
| never halt, FAR (stage 5) | 811 | 0.6% |
| still open | 1,360 | 1.1% |

### 1. Open variants sit on the rarely used transitions

| class of the changed transition | variants | still open | share open |
|---|---:|---:|---:|
| bulk | 112,746 | 209 | 0.2% |
| rare | 11,362 | 884 | 7.8% |
| transient | 1,081 | 267 | 24.7% |

Changing a transition the machine uses all the time almost always (99.8%) turns it into something a simple decider
settles: these machines are finely tuned in their bulk dynamics, and no "nearby" bulk rule keeps the hard behaviour.
Changing a rare transition leaves the long run untouched up to the event, so the hard behaviour survives far more often.

### 2. Three kinds of machine

- **241 machines have no open variant at all**: every one of their 253 variants is settled. Their hard behaviour depends
  on every transition.
- **120 machines have open variants only on rare or transient transitions.**
- **134 machines have at least one open variant on a bulk transition**, mostly a single one (122 of the 156 such
  transitions have exactly one open variant). Only two bulk transitions have six open variants:
  B1 of 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- and D1 of 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB.

### 3. Rare transitions: gateways and inert slots

Of 494 rare transitions, 312 have no open variant: whatever the event does instead, the machine becomes decidable. Only
29 have 16 or more open variants, and all 29 are **F0 of the base-5 marker counter family R01 (F05)**, the slot in
which that family's members differ. So the screen finds the family's free slot by itself, and finds no other slot like
it among the open machines.

For **196 machines**, changing a rare transition lets n-gram CPS or FAR (not only a cycler) prove the variant never
halts (`gateway_transitions` in the JSON: 118 machines with one such transition, 55 with two, 20 with three, 3 with
four). In those machines the abstraction reaches the halt only through that rare transition. A proof for the original
has to control exactly the event that uses it; everything else is already within reach of a small closed set. This is
a list of where to look, not a reduction: the variants' proofs say nothing about how often or in what context the
original meets the event.

### 4. Families

| family | machines | no open variant | mean open variants |
|---|---:|---:|---:|
| R01 base-5 marker counter (F05) | 45 | 3 | 15.6 |
| R09 word map phi with a counter | 7 | 0 | 10.6 |
| R12 two-word sweepers | 11 | 0 | 10.5 |
| R10 visit laws on streams | 3 | 0 | 6.3 |
| R07 up/down counters | 9 | 2 | 5.8 |
| R03 blocks of 10s split by 01100 | 15 | 0 | 4.5 |
| R06 neighbours of DeepMind's PR 93 tables | 11 | 0 | 3.5 |
| R02 clock and word | 15 | 5 | 1.7 |
| R13 shifted-run quartet | 3 | 0 | 1.7 |
| R14 block lists like a CA | 6 | 0 | 1.5 |
| R08 reservoir counters | 10 | 3 | 1.0 |
| R11 nested ternary counters | 7 | 3 | 0.9 |
| R15 Collatz-like maps | 92 | 49 | 0.8 |
| R04 base-4 counters with timers | 15 | 9 | 0.5 |
| R05 cellular-automaton sweeps | 10 | 10 | 0.0 |
| no family | 236 | 157 | |

The Collatz-like machines (R15) and the CA sweepers (R05) are the most rigid: almost any change settles them.

### 5. One-transition pairs among the holdouts

179 open variants are, up to TNF, themselves machines of bbchallenge's 608 list. In 170 of these pairs both machines
are in the same family of `families.json`. The other 9 pairs are already named together in the repository (in a machine's
folder or in `FAMILIES.md`). **No new twin pair.**

### 6. Long-running halting variants

The longest halting variant runs 74,335,281 steps (1RB1LB_1LC0RD_0LE1LA_1RF1RA_1LE0LA_---0RB, F0 of
1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB changed to 1RF). The top 25 are in the JSON. None is anywhere near the BB(6)
champion, as expected.

## Files

- `tools/py/mutmap/mutmap.py`: the longrun job (stages 1 to 5); `far_actions.txt`: the FAR settings.
- `tools/py/mutmap/analyze.py`: usage classes, TNF pairs, halters; `tnf.py`; `build_data.py`: the page's data.
- `tools/c/tuse.c`: per-transition use counts.
- Raw per-variant verdicts (2.6 MB): `/mnt/project-files/mutation-map/res.json` in the project folder and the longrun job's
  last checkpoint.
