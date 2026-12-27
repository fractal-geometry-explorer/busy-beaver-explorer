# Technique matching: which open machines behave like the ones decided in December? (23 December 2026)

Item 19 of `notes/brainstorm-50-dec23.md`. Every one of the 608 holdouts is turned into 67 numbers (14 about its
transition table, 53 about its run to 10^8 steps). Each of the 142 decided machines carries the name of its proof.
The 466 open machines are then ranked by how close their run is to the run of a machine decided since 1 December
(35 machines, 17 proofs). Tools, tables and raw output:
[`../../tools/technique-match/`](../../tools/technique-match/).

**Result.** The similarity does recover proof techniques, but mostly between machines whose tables are nearly the
same. It decides nothing. Between machines with really different tables it is right about three times in ten for
the closest matches, and not at all beyond them. For the open machines this means:

- The **three closest** open machines (distance below 0.42) are relatives we already knew: the Return436 twin
  `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`, and two Collatz-type machines next to the halts of 4 December
  (`1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`, `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA`).
- **Twelve open machines** in the next band (distance 0.42 to 0.61; the thirteenth is another known relative) have no table in common with their neighbour and
  no mention of its proof on their pages. By the calibration below, three or four of them should really be the
  neighbour's kind of machine. They form two clusters, listed in section 3: six machines next to **PR 136's halting
  proof** (a binary clock that drives a word), and four next to the **Sk1Class1 proofs** of PRs 146 to 151 (walls or
  segment boundaries moving through one periodic word).
- For the other **431 open machines** the nearest December proof is no closer than unrelated decided machines are to
  each other. The ranking says nothing about them.
- Would this ranking have predicted December? Barely. Made on 1 December from the 107 machines decided before, it
  puts a machine that was decided in December above one that is still open 58% of the time (62% inside the same
  tracker class). Being similar to a decided machine is weak evidence of being decided next.

## 1. Features and proof names

`feat.c` runs a machine from the blank tape and stops at 10^6, 10^7 and 10^8 steps (80 seconds for all 608 on four
cores). `features.py` turns that into numbers that do not change when the machine is mirrored or its states are
renamed. Side A is the side on which the tape reaches further.

| group | features |
|---|---|
| table (14) | which symbol the halting transition reads, how many transitions write 1, flip the cell, stay in their state, lead into the halting state; states that always move one way; left/right imbalance |
| growth (6) | tape extent on each side, and its growth over the last two decades of steps |
| tape (16) | density and run-length count per side, longest runs, number and entropy of 8- and 12-cell windows, best short period, LZ78 phrase count, how much of the tape was visited or changed in the last tenth of the run |
| head (16) | turn rate and its trend, share of turns at each end, share of time in sweeps of four length classes, where the head spends its time |
| usage (15) | how often each transition fires (sorted), unused transitions, how often the machine is in the halting state and how that changes |

Each feature is replaced by its rank among the 608 machines, and the distance between two machines is the root mean
square difference over the 53 behaviour features. Two unrelated decided machines are typically 1.3 apart, and two
with the same proof 0.46.

The proof name of a decided machine is the Coq file it was merged in (`external.json`, `merged.files`), or its pull
request when nothing is merged. For the 35 machines decided since 1 December `technique_names.json` gives each proof a
readable name, taken from the notes in this folder. Known relatives (same table from another start, same run, same
tapes) come from `related.json`. Table distance is the smallest number of differing transitions over all 720
renamings and the mirror.

## 2. Does it work? Three checks on the decided machines

**Check 1: is the nearest decided machine proved the same way?** Leave one decided machine out, find its nearest
decided machine, compare proof names. Only machines whose proof covers at least two machines can score.

| allowed neighbours | chance | table features | behaviour features | both |
|---|---|---|---|---|
| any decided machine | 1.1 of 74 | 46 | 56 | 58 |
| known relatives excluded | 0.6 of 45 | 16 | 28 | 29 |

Behaviour beats the table, and adding the table gains one machine, so the ranking uses behaviour alone. The tracker
class adds nothing on top of it (28 of 45 either way). The 12-cell windows of the tape alone give 22 of 45
(`match.py --lang`).

**Check 2: how does that depend on the distance, and on the table?** Nearest decided machine, known relatives
excluded, in bins of 24 machines:

| any table: distance to the nearest | same proof |
|---|---|
| 0.13 to 0.42 | 16 of 24 |
| 0.42 to 0.58 | 8 of 24 |
| 0.59 to 0.70 | 3 of 24 |
| above 0.70 | 1 of 70 |

| tables at least 4 transitions apart: distance to the nearest | same proof |
|---|---|
| 0.31 to 0.61 | 7 of 24 |
| 0.61 to 0.70 | 1 of 24 |
| above 0.70 | 0 of 70 |

Of the 28 hits in Check 1, 24 are pairs whose tables differ in at most three transitions. When only neighbours with
a really different table are allowed, eight machines still find their proof, all below 0.70: four of the six
machines of PRs 146 to 151, three of PR 54's and one of PR 60's. So most of what the similarity finds is table
relatives, found again by their behaviour. The second table is the one that applies to open machines, because no
open machine in the top bands is a table relative of its neighbour except the three named above and one more
same-table start at 0.46.

**Check 3: would it have predicted December?** Rank the 501 machines that were open on 1 December by distance to the
nearest of the 107 decided before, and ask how often a machine decided since ranks above one that is still open.

| score | AUC (0.5 is no signal) |
|---|---|
| table features | 0.47 |
| behaviour features | 0.58 |
| behaviour, neighbour in the same tracker class | 0.62 |
| tracker class alone | 0.56 |

**Stability.** Dropping a random quarter of the features 200 times keeps each of the 16 closest open machines in the
top 32 at least 98% of the time.

## 3. The ranking

Full list: [`ranking.tsv`](../../tools/technique-match/ranking.tsv) (466 rows, two nearest December machines each).
`validation.txt` lists the five nearest open machines for each of the 17 December proofs.

| band | open machines | known relatives of the neighbour | what the calibration says |
|---|---|---|---|
| up to 0.42 | 3 | 2, and one more at one transition | relatives |
| 0.42 to 0.61 | 13 | 1 | about 3 in 10 |
| 0.61 to 0.70 | 19 | 0 | about 1 in 24 |
| above 0.70 | 431 | 1 | nothing |

### The 16 closest, read by hand

"Reading" compares the open machine's page summary with the neighbour's proof note. It is a judgement, not a test:
no proof was run on any of these machines.

| d | open machine | nearest December machine and proof | reading |
|---|---|---|---|
| 0.02 | `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`, Return436 (halts) | Known: its mirrored twin, one step later. Has its own thread. |
| 0.20 | `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`, Collatz-type halt here | Known: same table, other start. A halt of one start says nothing about the other. |
| 0.27 | `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`, Collatz-type halt here | Known: one transition apart, already a halt hunt (3/2 map with a memory word). |
| 0.44 | `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`, Sk1Class1 (PR 151) | **New.** Both sweep over segments of one periodic word (seven cells here, six there) whose boundaries shift each sweep. Plausible. |
| 0.46 | `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`, Collatz-type halt here | Known: same table, other start. |
| 0.52 | `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB`, PR136Radix (halts) | **New.** A clock whose ticks come at doubling times applies one word map 2^k times per tick. PR 136 iterates exactly such a map by lifting residue tables. Plausible. |
| 0.54 | `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | same as 0.44, Sk1Class1 | **New.** Blocks of `0111110` between three kinds of separator, rewritten by seven-cell sweeps. Plausible, same kind as the 0.44 machine. |
| 0.57 | `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`, Long56 (PR 153) | **New.** Two binary counters on one tick, one with a doubling period. Long56 needs seven visit rules and a linear balance; the tick and overflow step are already in Lean here. Possible. |
| 0.57 | `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`, SOC93 (PR 156) | **New.** A list of blocks `1^(3m+2)` under a binary clock, halting only at the left end. SOC93 is a descent on gaps of a counter of `1^4` blocks. Possible. PR 157's machine also counts in blocks `1^(3d+2)`. |
| 0.57 | `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`, Sk1Class1 (PR 150) | Doubtful. This one is a Collatz-like 3n/2 map whose branch depends on parity; the proof handles countdowns with towers, not parity walks. |
| 0.58 | `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | PR136Radix | **New.** A binary counter that applies one list operation per tick; its rebuild is a map on three numbers. Plausible. |
| 0.58 | `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | Sk1Class1 (PR 151) | **New.** A base-4 counter of walls in a sea of `110`. The 10 December note already named base-k wall counters as the place to try PR 146's symbolic engine. Plausible. |
| 0.58 | `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | PR136Radix | **New.** A binary counter with doublers and one travelling defect per round. Possible. It halts exactly when `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` does (`Eqv_Long45`). |
| 0.59 | `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | PR136Radix | **New.** Same table as the 0.52 machine, other start. Its exact run was stopped at 2.39·10^248 steps; it slows down where visits are done one at a time. Its nearest proof changes when features are dropped (PR 136 a third of the time, Long56 otherwise). |
| 0.60 | `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | PR136Radix | **New.** A counter of counters with exactly doubling overflows. Possible. Its nearest proof changes when features are dropped (PR 136 half the time). |
| 0.60 | `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | Long56 (PR 153) | **New.** Same table as the 0.52 and 0.59 machines, third start. |

### The two clusters

**PR 136 next to the clock-and-word-map machines.** Six of the twelve new matches point at PR 136, and three of them
are one table from three starts (`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`, `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`,
`1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---`). PR 136 proves a halt without ever computing the step count: a bounce map
that adds a constant depending on the low bits of a number is iterated up to 2^368 times through residue tables
lifted from K bits to 2K bits, and the counter that is eaten from its low end is kept only modulo a power of two
(`upstream-prs-132-137-dec08.md`, section 2). `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` already has a proved `halts_iff` on a phase
map, and its exact run does the 2^k trips of the word map P with a memo and slows down where visits come one at a time.
The 8 December note tried PR 132's `Word199` on these machines, not PR 136's lifting. The question to settle first:
is P local in the low digits of the word, with a carry? If it is, the lifting applies and the runs go much further.

**Sk1Class1 next to the wall counters.** Four machines (`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`,
`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`, `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`, and at 0.66
`1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`) sit next to the six machines of PRs 146 to 151, all in the tracker class
"Skelet 1-like Class 1". The maintainer's merged file handles all six with one replay checker that runs on plain
integers and on linear forms with symbolic gaps, with proposals from an untrusted search
(`outside-proofs-dec12b.md`, section 3). `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` already has its sweep, merger and top rules in Lean for
any carry chain. The first test: write one of them as the token machine of PR 146 (runs of a digit pair, a head flag
and a tail flag) and see whether its returns replay with symbolic gaps.

## 4. What this does not show

- A match is a resemblance of runs to 10^8 steps. Several December proofs live far beyond that (the entry run of
  PR 146 takes 207,463 symbolic steps), so a machine whose regime starts later is compared in the wrong regime.
- Table nearness and behaviour nearness are different things. Fourteen open machines are within three transitions of
  a machine decided since 1 December ([`near_tables.tsv`](../../tools/technique-match/near_tables.tsv)); nine of them
  are three transitions from a PR 157 machine or a 1 December halt and behave nothing like it (distance about 1.0).
  Item 20 of the same brainstorm (mutant neighbours) covers that side.
- Five December proofs have no open machine near them (nearest at 0.75 or more): the BEC fee proof of PRs 143 and
  145, FT7Pair (PR 158), Loop4Mono (PR 144), the accelerated halts of 1 December, and Return436 apart from its twin.
- The proof names are coarse for November: 23 non-halting and 18 halting proofs there have no merged file and are
  named by pull request only, which lowers the scores in Check 1 a little.

## Reproduce

```
cd tools/technique-match
gcc -O2 -o feat feat.c -lm
python3 -c "import json; [print(t['machine']) for t in json.load(open('../../holdouts/triage.json'))]" | xargs -P4 -n1 ./feat > feats.jsonl    # 80 s on 4 cores
python3 features.py feats.jsonl features.tsv grams.tsv
python3 match.py --lang          # validation.txt, ranking.tsv, near_tables.tsv (7 s, numpy only)
```
