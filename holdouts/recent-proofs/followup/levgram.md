# Nested counter levels by grammar compression of the run's history (4 December 2026)

Item 23 of `notes/next-30-20261204.md`: find nested counter levels automatically, by Sequitur or Re-Pair over the
history of a run, instead of decoding them by hand as was done for the odometer and nested-counter families.

Status: exploratory screen. It decides nothing and proves nothing. It says which open machines run a counter with
levels at an end of the tape, and how fast each level is used, from one direct run of about 10^9 to 10^14 steps.

Tools: `tools/c/levgram.c` (macro machine, three kinds of history, Re-Pair with run rules),
`tools/py/bbtools/levgram.py` (driver, level report, screen, sweep), `tools/tests/test_levgram.py`.
Data: `holdouts/levgram.json` (one entry per open holdout).

## 1. Method

**Macro machine.** The tape is cut into blocks of K cells and run-length coded; a run of one block that the head
crosses in the same state is crossed in one macro step (as `bbtools/macro.py`). Exact: BB(5) halts at 47,176,870
steps at every K from 1 to 6 (test).

**Grammar.** Re-Pair with run rules. Repeatedly: replace every maximal run `X X ... X` by one run symbol `X*` and
record the exponent; then replace the most frequent adjacent pairs (all pairs at least half as frequent as the best
one, with no symbol in common) by new symbols. Stop when no pair occurs three times. A run symbol forgets its
exponent in the sequence, so a counter whose counts keep growing still gives a finite grammar; the exponents are
kept per rule for the report. On a binary ruler sequence (0 1 0 2 0 1 0 3 ...) of 65,535 symbols this gives one
rule per level, lengths 1, 3, 7, ..., 2^15 - 1, 45 rules in all (test).

**Which history.** Three were tried:

| history | token | result on the three hand-decoded controls |
|---|---|---|
| macro steps | (state, direction, block, crossed a run / one block / turned) | grammar grows about 1.3x per decade of history, but no level chain: the carries of different levels are different words, and the block size that covers most steps misaligns the odometers |
| sweeps | (state and block at each turn, macro steps since the previous turn) | the same |
| **carries** | at each arrival of the head at an end of the tape: (end, depth), depth = number of run-length items, counted from that end, that differ from the tape at the previous arrival there | works: see below |

For a counter stored at an end of the tape, the depth of an arrival is the reach of the last carry. A base-b
counter carries through d digits about b^-d of the time, so the depths decay geometrically, the deepest depth grows
like the logarithm of the history, and the carry history is a ruler sequence, which the grammar compresses to one
rule per level. A bouncer (the whole tape changes every pass) gives depth equal to the whole tape every time; a
machine whose ends change only near the edge gives depths of 1 to 4 that never grow.

K is chosen per machine from 1 to 8 as the block size whose carry history compresses best; the comparison of the
grammar at 10^6, 10^7 and 4x10^7 macro steps shows whether it keeps compressing.

**The screen** (`levgram.passes`): at 4x10^7 macro steps the carry history compresses at least 30 to 1, the log of
the count of each depth falls with depth (fitted slope below -0.2), at least five depths are each reached three
times, the deepest carry went deeper between 10^6 and 4x10^7 macro steps, and it stays below 63 items.

## 2. Controls

Numbers from the sweep (`holdouts/levgram.json`, budgets 10^6, 10^7, 4x10^7 macro steps).

| machine | what is known (hand decoding) | carry screen |
|---|---|---|
| 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD | draining ternary odometer (R11) | pass at K = 4: arrivals compress 206 to 1, depths 1 to 16, log-slope -0.63 |
| 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF | nested counter, base-4 schedule (R04) | pass at K = 3: compression 65, depths to 16, slope -0.51; its level chain has a run rule with exponent 3 (four copies per carry) |
| 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA | odometer word | fails narrowly at K = 2: compression 23 (screen needs 30), depths 1 to 14 with a weak decay (slope -0.27); its digits are several items each |
| 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | Antihydra-like cryptid (negative control) | fails: depths at most 3, never growing (compression is huge only because the arrivals repeat) |

## 3. Sweep of the 493 open holdouts

`python3 -m bbtools.levgram --sweep LIST OUT` took 9 minutes on 4 cores (K = 1 to 8, up to 4x10^7 macro steps each,
that is 10^8 to 7x10^13 machine steps). **95 machines pass.** By family (`holdouts/families.json`):

| family | pass |
|---|---|
| R01 Base-5 marker counter on one five-state core (F05) | **45 / 45** |
| R11 Nested ternary counters (draining odometers) | **7 / 7** |
| R13 Shifted-run quartet (F09) | 2 / 3 |
| R08 Reservoir counters | 6 / 10 |
| R04 Base-4 counters with countdown timers (Skelet 1-like) | 8 / 15 |
| R15 Collatz-like maps and cryptids | 9 / 92 |
| no family | 18 / 234 |
| R02 clock and word, R03 blocks of 10s, R05 cellular-automaton sweeps, R06 PR 93 neighbours, R07 up/down counters, R09 word map, R10 visit laws, R12 two-word sweepers, R14 CA block lists | 0 / 97 |

So the screen recovers, without being told, every machine of the two families that were decoded by hand as
counters with levels at a tape end, and none of the families whose mechanism is a word map, a cellular automaton or
a clock. R12 (base-3 and binary counters side by side) and R07 (two binary counters with rebuilds) fail because
their counters are not at a tape end, or their two ends interleave; a history keyed on a fixed marker instead of the
tape end would be the next thing to try for them.

### The 27 passes outside the counter families

Sorted by the deepest carry. "ratio" is the median ratio of lengths of successive levels of the grammar (2 for a
binary counter); "-" where the level chain is too short to say.

| machine | family | K | deepest | compression | ratio | known description |
|---|---|---|---|---|---|---|
| 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD | - | 3 | 46 | 133 | - | block list (not analysed) |
| 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF | - | 1 | 45 | 547 | 2.0 | counter of blocks with a halving carry wave (Lean: halts iff ...) |
| 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE | - | 3 | 39 | 1255 | 2.0 | G01 |
| 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA--- | R15 | 4 | 34 | 54 | 2.07 | G05 |
| 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- | - | 4 | 24 | 44 | 2.03 | G06 |
| 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- | R15 | 4 | 23 | 54099 | - | G05 |
| 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- | R15 | 5 | 23 | 32 | - | G02 |
| 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- | R15 | 5 | 22 | 30 | - | Collatz-like (epochs on a stack of q-blocks) |
| 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- | - | 3 | 21 | 57 | 2.04 | G01 |
| 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- | - | 2 | 21 | 42 | 2.03 | G05 |
| 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF | - | 3 | 21 | 86 | 2.14 | G02 |
| 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC | - | 2 | 21 | 44 | - | G10 |
| 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD | - | 2 | 21 | 39 | - | binary counter with paying blocks |
| 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- | - | 2 | 21 | 43 | 2.03 | list of counters run as a binary odometer |
| 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- | - | 2 | 21 | 42 | 2.03 | G07 |
| 1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- | R15 | 5 | 20 | 33 | - | Collatz-like (x6, x4/3) + frozen stack |
| 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA | R15 | 6 | 19 | 112 | - | G02 |
| 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC | - | 2 | 19 | 42 | 2.14 | G10 |
| 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE | R15 | 6 | 19 | 201 | - | Collatz-like (4n/3) + counter list |
| 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD | - | 3 | 19 | 82 | - | G07 |
| 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA | - | 3 | 17 | 87 | - | G05 |
| 1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC | - | 6 | 12 | 56 | - | G05 |
| 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC | - | 4 | 11 | 38 | 1.5 | G02 |
| 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD--- | - | 6 | 10 | 80 | - | G05 |
| 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA | R15 | 4 | 10 | 50592 | - | G07 |
| 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA | - | 6 | 8 | 114 | - | 3/2 bouncer with a defect zone |
| 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA | R15 | 6 | 7 | 56 | - | G01 |

Most of these are already described by hand as counters (the folder READMEs say "binary counter", "list of
counters run as a binary odometer", "counter of blocks with a carry wave"); for them the screen only confirms the
description automatically and measures the level ratio (2.0: binary). Three groups are worth a look:

* **1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD** (README: "block list, not analysed"). Deepest carry of the sweep
  (46 items at 1.5x10^11 steps), depths decaying by about a factor 2 per two items. Its README already sees "a
  counter whose digits are blocks of growing, irregular sizes"; the screen says the carries form a clean level
  hierarchy, so the next step is the digit rule of one level, as was done for R11.
* **1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---, 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---,
  1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---**: nearly identical depth counts (3,655 / 3,648 / 3,647 at the first
  level, then 909 / 446 / 224 / 111 / 54 / 24 in all three, levels three items apart) over the same 1.2x10^8 steps.
  The second is the "list of counters run as a binary odometer" with a Lean proof of every ordinary visit; its
  README already notes that the third is the same table, mirrored and started in another state. The first is a
  different table with the same carry statistics, so the counter description and perhaps the Lean visit proof may
  transfer to it (a candidate for the reduced-system equivalence screen of item 1). EQUIVALENCES.md pairs the first
  with 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- (also in this list) by an item-list coupling that it expects to
  break before it matters.
* **The nine R15 machines** (Collatz-like, parked) that pass: their histories have a counter with levels at one
  end even though the family was parked for its Collatz-like part. For the H2 tower criterion and item 26 they are
  candidates where the level count is now measured rather than assumed.

## 4. Limits

* One run per machine, up to 4x10^7 macro steps. A counter whose levels appear only later is missed.
* The tape end is the only reference point. Counters that sit in the middle of the tape, or two counters at the two
  ends that interleave, are not seen (R07, R12).
* Depth counts run-length items, not digits: a digit of the counter can be one, two or three items, so the decay per
  item is not the base. The level-length ratio of the grammar is the better estimate of the base, but the Re-Pair
  chain is greedy and not canonical (a ternary odometer shows ratios between 1.5 and 2.1, not 3).
* Nothing here is a proof. Passing says "looks like a counter with levels"; the halting question of every such
  machine lies in what happens at the top level, which this screen does not look at.

## 5. Reproduce

```sh
cd tools/py
python3 -m bbtools.levgram 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD --budgets 1e6,1e7,5e7   # one machine
python3 -m bbtools.levgram --sweep open.txt out.jsonl                                       # a list, resumable
python3 ../tests/test_levgram.py                                                            # under a minute
```

## 6. Follow-up on the two leads (4 December 2026)

* **1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD** is decoded: two carry waves per cycle run right through the digits.
  A wave on an even value halves it and goes on, and a wave on an odd value stops. The machine halts exactly when
  a wave leaves the tape carrying 2^t - 2. This is the mirror image of the carry wave of
  1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF, whose reduction is proved in Lean. The map agrees with all 2,583 cycles
  of a direct run of 10^9 steps, and it runs 10^7 cycles with no halt (trusted; the machine's README and
  `py/model.py`).
* **1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---**: every sweep is one visit of
  1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- on the mirrored tape (1,200 of 1,200 checked cell by cell). That
  machine's exact counter rule and accelerator therefore apply. They run it to 10^703 sweeps with no halt (trusted;
  `py/via_twin.py`).

Both are now in Lean (kernel). For 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD, `lean/Wave.lean` proves `halts_iff`:
the machine halts from blank tape exactly when the digit iteration from step 544 reaches `none`, composed from 11
rules generated by `py/rules.py`. For 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---, `lean/Counter.lean` shows the table
is the twin's table in a mirror with A and D exchanged, and carries the twin's `ordinary_visit` over as
`ordinary_sweep` (the rebuild sweeps stay uncovered, as for the twin).
