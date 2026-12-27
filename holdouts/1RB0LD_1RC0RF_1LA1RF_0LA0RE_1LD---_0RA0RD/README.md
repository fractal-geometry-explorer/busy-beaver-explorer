# 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD

bbchallenge id 5788. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 0RF |
| C | 1LA | 1RF |
| D | 0LA | 0RE |
| E | 1LD | --- |
| F | 0RA | 0RD |

**Family:** Nested ternary counter (segments drained at rates 2*3^j, mirrored pair).

A nested ternary counter like a draining odometer: segments of 111-blocks near the growing end lose 2*3^j blocks per cycle while new segments are made at the far end; it survives the collapses seen so far and does not halt in 10^19 steps (accelerated simulation).

## Equivalence

`1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` (c2, id 5788) and `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` (c1, id 49413) are mirror images: swap left and right in c1 and relabel A->E, B->D,
C->A, D->B, E->C, and you get c2's table. So c1 from blank is c2 mirrored and started in state E. They follow the
same law with different numbers; the scripts are in `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/` and `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/`.

## What it does

At each step where the head writes a new cell at the growing end (the right end for c2, the left end for c1), the
tape read from the far end, as lengths of runs of 1s (single 0s left out), is

    6 3^x1 9 3^x2 9 ... 9 3^xm  TAIL

blocks `111` separated by single 0s, cut into segments by markers `1^9`. The head sweeps the whole tape (11 shift
rules in `lean/Rules.lean`). These moments come in cycles of three.

## The map (partial)

Between collapses, per cycle the segment j places from the growing end loses 2*3^j blocks (6, 18, 54, 162, ...),
like an odometer turned backwards, with occasional off-by-one irregularities next to the junk at the ends; new,
large segments of the form a*3^k - 2 are made at the far end. When a segment near the growing end runs out the last
segments merge (a collapse) and the drain starts again with fewer segments. The rule at the far end and at
collapses is not pinned down, so this is not yet a complete map. Segments next to the growing end of c2 in the macro
run (from the growing end):

| step | last four segments |
|---|---|
| 2.30e15 | 47 143 3833 5717 |
| 2.72e16 | 22 65 3599 5015 |
| 2.90e17 | 3 7 3425 4493 |
| 3.00e17 | 3399 4405 23281 180681 (after a collapse) |
| 9.06e18 | 3353 4271 22879 179475 |

c1 had its collapse near 2e12 steps and at 3.6e18 has `371 43406 155472 33394`.

## Halting condition

Not known. Halting needs the head in state D on a 1 with a 1 to its right (D1 -> 0RE, E1 halts); inside the draining regime this does not occur, and what a collapse does in general is not known.

## How far

The macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` (4-cell blocks, two-block window, whole runs crossed in steady state,
exact 128-bit step counts, checked against `tools/c/tmrun.c` by `py/check_msim.py`) runs both machines to 1e19 steps
without a halt: `data/c2_msim.txt` ends at 10,000,000,000,378,843,465 and `data/c1_msim.txt` at
10,000,000,002,400,213,340.

At the end, c2's next collapse is the 4,261-block segment (18 per cycle), about 240 cycles away; c1's is the
370-block one (6 per cycle), about 62 cycles away. Cycles have been getting longer by a factor of about 2 on
average, so these lie near 1e38 steps (c1) and far beyond (c2): heuristic estimates only.

## Reproduce

```sh
gcc -O2 -o msim holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c
./msim 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD 4 1e19 - 1          # c2, snapshot at each fresh block on the right
./msim 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB 4 1e19 - 1 l        # c1, on the left
python3 holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/cmap.py c2 4.5e9   # the draining law on the direct run
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/check_msim.py 2e9
```

## Further work

The far-end generator and the collapse rule, which would make the map complete and let it be iterated past the next
collapses; then a Lean proof of one cycle of the drain from the shift rules.

## Long accelerated run (16 November 2026)

This machine was part of a halt hunt on the nested ternary counters (with 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---
and 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---). The time went to those two machines, and this one got no new long
run. The only new check was a list of the right-end D events of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD up to
10^13 steps with the record-printing macro simulator
`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msimev.c`, which showed no halt; no law was derived from it.
The bound stays at 10^19 steps (above), and no halt was found. The general-law method used for the b machines
(event law, collapses run exactly on reduced tapes and spliced back in, in
`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/track.py`) is the natural next step here too.

## The bouncing end is one ternary counter (24 November 2026)

**Result.** The whole run is one ternary counter that drains, and it now has an exact model. Every bounce of the
head at the bouncing end (the left end of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD, the right end of its mirror
image 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB) adds one to the counter. This gives a closed rule for each bounce.
The rule is proved in Lean for any number of carry digits (`lean/Chain.lean` of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB).
An exact accelerator built on it follows both runs through the collapses the older sections forecast:
1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB at 1.1x10^32 steps and 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD at
6.0x10^65 steps. Neither halts there. Both runs went on to about 10^100 steps with no halt. The best bounds are still
the region-memo runs of 18 November (3.88x10^196 and 4.29x10^179 steps, `holdouts/regaccel.json`). Halting is still
open.

**The digit model** (`py/cdigits.py`, in the folder of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD). Read
1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD mirrored, so that the counter is on the right as it is in
1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB. A *sample* is the head on a new rightmost cell in state D (state B for
1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB), with `100` just left of it. The tape is then

    0^inf  [r_1]W_1 [r_2]W_2 ... [r_n]W_n  (1000)^L 100  head

A digit `[r]W` is a run of r blocks `1000` followed by a wall: Z = `101010` (digit 0), O = `10` (digit 1),
T = `100000` (digit 2). At the far end there is a small gadget of other walls (`b1_2`, `b1_4`, `b2_1`, `b2_3`).
Each sweep from one sample to the next is a symbolic run of the machine, cached by the window's shape. Check:
`CMACH=c2 python3 py/cdigits.py check 3e7` compares every sample of the direct run with the model: 3,851 sweeps for
1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD and 4,049 for its mirror, with no mismatch.

**The counter rule.** A sweep is one ternary increment, with the head's end least significant. The carry turns the
trailing T digits into Z digits and raises the first Z or O digit (the stop) by one. The runs then change as follows:

* stop on O: the stop digit's run loses 1 block;
* stop on Z: the run of the digit just below the stop gains 1 (the last run L if the stop is the bottom digit);
* the last run L always gains 1;
* steps = 10 x (sum of the runs of the carry digits) + 28 x (number of carry digits) + 10 L + 42.

`sweepZ` and `sweepO` in `lean/Chain.lean` of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB prove this on the machine
for every list of carry digits (at least one) and every run length. Each proof is put together from six pieces
proved by `bbtools.symtm` (`py/chain_lean.py`).

**Why the digits drain.** A digit loses one block each time the carry stops on it as an O, which is once every 3 of
its own increments. It gains one block when a carry passes out of it into a Z digit, which is once every 9. So each
digit loses 2 blocks for every 9 increments it receives. In the right-end view of the older sections, the digits are
the segments. The digit j places from the far end counts up 3^j times per far-end cycle, which is the drain of
2*3^j blocks per cycle. The last run L grows by about 4/3 per sweep. When the whole counter overflows into the far
gadget, L becomes a new digit at the bottom. A digit that runs out triggers a collapse. Two kinds were seen:
* At the far end, the empty digit merges into its neighbours: 1,931 + 0 + 10,064 became one digit of 11,995 blocks.
* In the middle, a gadget (`[y]b2_3`, `[y]O [0]b2_1`, `[y]O [0]b1_2`) takes the carries of the digits below it and
  eats y while the digits below go on counting.

**The accelerator** (`py/oacc.py`). It uses two exact ingredients:
* The counter rule in closed form. The increments that take the bottom p places from all Z to all T compose to a
  translation of the runs, with a step count affine in them. So any number of increments short of a carry out of
  the bottom block costs O(digits) work.
* Cycle jumps. When the sequence of shapes of the macro steps repeats twice, each step of the period is the same
  rule. M more periods are then done at once, for the largest M that keeps every big run at least 64 at every phase.

Everything else is a symbolic sweep. Checks:
* `OMAXM=300 python3 py/oacc.py test 1e6 6000000` (and with `c1`) compares every jump and cycle jump with plain
  sweeps, states and step counts: 11,513 and 4,945 of them over 6 million sweeps, all equal.
* `py/directcheck.py` builds the tape of an accelerated state and compares it cell for cell with a direct run of
  `c/at.c` to the same step. It matched at 1.13x10^11 steps (1,228,170 cells) for
  1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD, and at 3.2x10^10 and 9.7x10^9 steps for its mirror.

**The collapses that were forecast.** The older sections forecast the next collapses near 10^38 steps (the
370-block segment of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB) and "far beyond" 10^19 (the 4,261-block segment of
1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD). Both are the top digits of the counter.

| machine | event | steps | far end before | far end after |
|---|---|---|---|---|
| 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB | top digit runs out, absorbed by the gadget | 1.08x10^32 to 1.14x10^32 | `[0]b2_1 [0]Z [1]Z [42297]Z` | `[0]b2_1 [0]O [42291]Z [152123]Z` |
| 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD | the second digit drains 2 per far-end event from 1.78x10^65, reaches 0, and merges | 5.79x10^65 to 6.03x10^65 | `[0]b2_1 [1931]Z [0]Z [10064]Z` | `[0]b1_2 [11994]Z [141020]Z` |

Both far ends then return to the usual cycle of the gadget (`b1_2`, `b1_4`, `b2_1`, `b2_3`). The digit lists at each
new power of 10 are in `data/c2_oacc_decades.txt` and `data/c1_oacc_decades.txt`. The far end through each collapse
is in `data/c2_collapse_6e65.txt` and `data/c1_collapse_1e32.txt`, written by `py/events.py`. At about 10^100 steps
the counters have 103 to 104 digits. No sweep came near the halting transition. If a symbolic sweep halted, the run
would stop with `rule halt`.

**What comes next (fits, not proofs).** For 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB the third digit from the far
end has 10,607 blocks at 1.76x10^100 steps and loses 162 per power of 10. It runs out near 10^165, which is below the
region-memo bound of 4.29x10^179, so that run has probably already passed through it. For
1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD the top digit (11,054 blocks at 1.43x10^101, about 24 fewer per power of
10) runs out first, near 10^560.

**What a proof would need.** The rule and the collapses seen so far suggest a self-similar run, but a proof needs a
set of digit lists that is closed under every sweep, the gadget rules and the collapses included. That is the same
open step as for the b machines (1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, section of 21 November).

Reproduce (in the folder of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD):

    CMACH=c2 python3 py/cdigits.py check 3e7; CMACH=c1 python3 py/cdigits.py check 3e7
    OMAXM=300 python3 py/oacc.py test 1e6 6000000 [c1]
    OEVENTS=/tmp/c2ev.txt python3 py/oacc.py run 1e6 3600 /tmp/c2state.txt [c1]     # resumable from the state file
    python3 py/events.py decades /tmp/c2ev.txt
    gcc -O2 -o /tmp/at c/at.c && python3 py/directcheck.py /tmp/at c2 "$(awk '$2>6e10 && $2<1.2e11' /tmp/c2ev.txt | tail -1)"
    python3 py/chain_lean.py --check; . /etc/profile.d/lean.sh && ../1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/lean/check.sh

`py/tacc.py` and `py/caccel.py` are the b machines' counter-macro accelerator pointed at this digit model. It passes
its test (`python3 py/tacc.py test 1e6 300000`: 24,516 landing points equal) but is slower than `py/oacc.py` here,
because of the gadget in the middle.

## Four machines, one counter, to 10^640 steps (9 December 2026)

**Result.** Four holdouts run the same table and the same ternary counter:
`1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` (c1), its mirror `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` (c2),
`1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` (c3, mirrored) and `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` (c4,
renamed only). Lean proves that each of c2, c3 and c4 is the table of c1 started in another state. The exact digit
model of the section above covers all four with no mismatch. The accelerator now takes all four past 10^640 steps.
Each run passes its forecast top-digit collapses and more, with no halt. These are the new best bounds:

| machine | no halt in the first | digits at the end | top-digit collapses passed |
|---|---|---|---|
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | 2.2229x10^640 steps | 668 | 1.1x10^32; 1.1453x10^154 |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | 3.1037x10^640 steps | 669 | 6.0x10^65; between 10^552 and 10^553 |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | 2.2229x10^640 steps | 668 | between 10^41 and 10^42; between 10^210 and 10^211 |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | 1.0822x10^1900 steps (since 9 December, see below) | 1,990 | near 10^19; near 10^185; between 10^233 and 10^234; between 10^1817 and 10^1818 |

The older bounds were the region-memo runs of 18 November (between 4.29x10^179 and 3.7x10^216 steps,
`holdouts/regaccel.json`). Halting is still open for all four, and settling one does not settle another: the tie
relates each machine to the c1 table started in a different state, not to c1's own run.

**The tie, in Lean.** `py/tie_lean.py` writes `lean/Tie.lean` (with a copy of c1's `Machine.lean` and `Chain.lean`
under `lean/P49413/`) into the folders of c2, c3 and c4. The maps on states, from c1's states A to F:

* c2: mirror, A->E, B->D, C->A, D->B, E->C, F->F; c1 from blank is c2 mirrored and started in E.
* c3: mirror, A->E, B->D, C->C, D->A, E->B, F->F.
* c4: no mirror, A->F, B->E, C->B, D->C, E->A, F->D.

`is_tie` checks the tables transition by transition. `tie_steps` carries any number of steps across, and `halts_tie`
transfers halting. `halts_iff` states that the machine halts from blank tape exactly when c1's table halts from
blank tape started in state C (c2), D (c3) or E (c4). `tie_sample` maps c1's samples (state B) to the samples of
the other machine (D, D and E), and `sweepZ` and `sweepO` carry the counter rule over. All three folders print
ALL CHECKED with `lean/check.sh` (Lean 4.34).

**The digit model on c3 and c4.** `CMACH=c3` and `CMACH=c4` of `py/cdigits.py` read the samples in state D and E.
Every sample of the direct runs equals the model: 5,432 sweeps (c3) and 3,623 sweeps (c4), no mismatch.
`py/directcheck.py` matched accelerated states cell for cell at 6.5x10^9 and 4.9x10^10 steps (c3) and at
5.1x10^9 steps (c4). The four machines differ only in the far-end gadget they start with and in the first digits.
Their bottom digits fall into step: at 10^640 the bottom of c1 and c3 is the same (`[1795e319]b2_3 [66]T [1042e319]T
[6254e319]`), and their step counts agree to five digits.

**How the accelerator got there** (`py/oacc.py`, run by `py/lr_oacc.py`). The run of 24 November stalled near
10^59. Four bottlenecks were fixed, each checked against plain symbolic sweeps:

* Jumps stopped whenever any run fell below 64. The counter rule needs only the stop digit's run to be at least 1,
  so jumps now use a threshold of 3 (`OJTHR=3`).
* A carry out of the bottom chain into the far gadget was a full symbolic sweep of the whole tape, 3 s or more each.
  It is now spliced: the sweep is run on a reduced tape that keeps a few digits of the chain, at four cut sizes; the
  four step counts must be affine in the run lengths with one consistent shift, and the dropped digits are put back
  with that shift. All 2,189 spliced overflows of the test equal the full sweep; with the `b1_4` gadget, whose carry
  crosses the chain twice, 5,483 of 5,483.
* The partial-jump bisection recomputed the counter from scratch, O(D^3) in the number of digits. `fast_runs` gives
  the runs after K increments in O(D); 3,000 random cases equal the old code.
* Near 7.7x10^200 steps (c1), a carry past a middle gadget ran through about 200 T digits. Any T run of at least 10
  digits is now spliced the same way: 16,777 of 16,777 splices equal the full sweep.

`py/lr_oacc.py` runs `oacc.py` under the project's long-run tool: the exact state is checkpointed every 4 minutes,
and the first sample past each power of 10 is logged. These logs are `data/c1_oacc_decades_1e640.txt` to
`data/c4_oacc_decades_1e640.txt` (step to 12 digits, exact on the last line). The runs took 2.6 to 3.3 hours each.

**The collapses.** All collapses passed so far are of the two kinds above: a top digit that runs out merges into
its neighbours at the far gadget, or a gadget in the middle eats the digit next to it. In c1 at 1.1453x10^154, the
third digit ran out and the gadget `[0]b1_2` ate the second digit; the far end became `[0]b1_2 [0]O [88458]Z ...`.
In c2 the top digit drained (290 blocks at 10^539, 14 at 10^552), and the far end became `[0]b2_1 [0]O [105029]T
...`. No sweep came near the halting transition.

**What comes next (fits, not proofs).** The top digit now drains by 22 to 25 blocks per power of 10 in all four:

| machine | top digit at 10^640 | next top-digit collapse near |
|---|---|---|
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | 75,976 blocks | 10^4000 |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | 102,608 blocks | 10^5300 |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | 154,792 blocks | 10^6900 |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | 30,095 blocks | 10^1870 |

**`1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` through its collapse, to 10^1900 steps.** The run of c4 went on from
10^640 under the long-run tool (`py/lr_oacc.py c4 1900`, about 9 hours of chunks). The top digit drained as fitted
(19,983 blocks at 10^1009, 3,990 at 10^1651, 19 at 10^1817) and ran out between 10^1817 and 10^1818 steps; the far
end became `[0]b1_2 [18661853]T [16531682]T ...`, the old second digit now on top. No halt. The run reached
1.0822x10^1900 steps with 1,990 digits. The first sample past each power of 10 is in
`data/c4_oacc_decades_1e1900.txt`. Twice before (near 10^905 and 10^1301) a power of 10 took several minutes of
extra sweeps while the top digit lost a few hundred blocks at once; neither was a collapse. The new top digit holds
18,659,914 blocks at 10^1900 and loses about 24 per power of 10, so the next top-digit collapse of c4 is near
10^780000, out of reach.

To get there, `py/oacc.py` was made about 8 times faster at a thousand digits, each change checked for equality
with the code it replaces:

* The partial-jump search (the longest jump that keeps every run at least 3) evaluated every place of the block at
  every step of a bisection. `runs_ok` first drops the places whose run cannot fall below 3 within the jump (a
  place loses at most one block per three arrivals), then evaluates only the rest: equal to the old test on 29,610
  random cases and 3,912 cases of the real run.
* The splice compared lists in quadratic time to find where the extra digit went; `_insert_positions` uses the
  common prefix and suffix instead (20,000 random cases equal).
* A jump composed the counter rule place by place (`advance`, O(D^2) big-number products). `fast_try` sums the step
  count in closed form: the increments at which a place is in the carry chain, gains a block or loses one are
  arithmetic progressions in time, so each place costs O(1). It equals `_try` (runs, digits, steps and increment
  count) on 12,600 random cases and 656 cases of the real run, and `oacc.py test` still passes for c1 and c4.
* `inner(p)` is built bottom-up instead of recursively: a fresh process restarting at 10^1343 needed p near 1,000.

Reproduce (in this folder):

    for c in c3 c4; do CMACH=$c python3 py/cdigits.py check 3e7; done
    OJTHR=3 OMAXM=300 python3 py/oacc.py test 1e6 6000000 c3
    LR_CKPT=/tmp/c4run OJTHR=3 python3 py/lr_oacc.py c4 100     # resumable; state in $LR_CKPT/state.txt
    python3 py/tie_lean.py --check && . /etc/profile.d/lean.sh && lean/check.sh
    ../1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/lean/check.sh && ../1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/lean/check.sh

## Past the next collapse of the top digits, and every later one by arithmetic (14 December 2026)

**Result.** The 9 December forecast for `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` (c3) looked only at the top
digit. The second digit runs out much sooner. The exact run went on from 10^640 and **passed that collapse at
7.2081x10^1584 steps without a halt**. It reached 1.1076x10^2000 steps. A drain-law model of the top digits predicted
the collapse and its margin to within one block. Run on c3 and on `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`
(c4), the model gives every collapse ahead of today's top digits. None has a margin below 130,000 blocks.
Probes with margins of 0 to 6 blocks did not halt either. Halting stays open for both.

**The drain law** (`py/cmargins.py`). Read the tape at the start of a top-level period, when the far end's wall
pattern recurs. Plain digit j, counted from the top (j = 0), then loses exactly 6·3^j blocks per period. This holds for
every digit of both machines. It was checked by comparing two consecutive period starts on all 200 top digits. In
b1/b2 (`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/margins.py`, whose model this is) the top digit drains
differently; here it obeys the same law. So a_j / (6·3^j) is digit j's remaining lifetime in periods, and the smallest
lifetime runs out first. The top digit running out is a far-end collapse: every newer digit moves up one place. Any
other digit k running out is a middle collapse. Its margin is the run of digit k-1 at that moment, and digits k-1 and
k+1 merge.

**Checked against 1,260 decades of c4's own run.** `python3 py/cmargins.py check data/cmargins_c4_1e641.txt
data/cmargins_c4_1e1901.txt` starts the model from c4's state at 10^641.3. It passes a middle collapse at place 43
and the far-end collapse of 10^1817. After 5,345.1 periods it gives digits 1 to 41 of the run's state at
10^1901.8 exactly. The top digit agrees to within one block. Below place 41 every digit is off by
exactly 6·3^(j-42) blocks: the merge at place 43 took 6 blocks. Nothing else differs.

**c3's collapse, exactly as forecast.** From c3's state at 10^640.4, the model puts the first collapse among the top
digits at place 1 after 3,989.4 periods, with margin 130,843.3. The exact run (`py/lr_oacc.py c3 2000`, a new job of
the long-run tool seeded with the 10^640 checkpoint) got there at 7.2081x10^1584 steps. Its far end read
`[0]b1_2 [130844]O [0]O [18571253]T [16915082]T ...`, then `[0]b1_2 [18702098]Z [16915082]Z ...`: the top digit
(130,844 blocks) and the third (18,571,253) merged into one digit with one block more. The 9 December forecast,
near 10^6900, assumed only the top digit drains. The run then went on to 1.1076x10^2000 steps with 2,095 digits, no halt.
The first sample past each power of 10 is in `data/c3_oacc_decades_1e2000.txt`.
`python3 py/cmargins.py check data/cmargins_c3_1e640.txt data/cmargins_c3_1e2000.txt` runs the model on to the
run's state at 10^2001.1 (5,765.9 periods, through the collapses at places 52 and 1). It gives digits 1 to 49 exactly.
The top digit is 3 blocks off, because the merge at place 1 added a block. Below place 49 the shift is 6·3^(j-50) blocks:
the merge at place 52 took 6 blocks, as in c4.

**What comes next** (`python3 py/cmargins.py itinerary FILE 120`). A period is 0.237 decades of steps on average: c3 took 944 decades for
3,989 periods, and c4 1,260 decades for 5,346 periods.

| machine | next collapses among the top digits | smallest margin among the tracked digits |
|---|---|---|
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | from 10^2001.1: place 2 at period 417,396 (near 10^101000 steps; margin 9,369,981); place 21 at 463,506 (4.4x10^16); place 1 at 1,796,969 (7,909,623) | 7,909,623 (130,844 for the collapse passed) |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | from 10^1901.8: place 7 at period 23,637 (near 10^7500 steps; margin 1.3x10^10); place 3 at 349,010 (2,620,973); place 1 at 918,101 (13,151,292) | 2,620,973 |

The first far-end collapse comes after 2.5x10^9 periods (c3) and 1.3x10^10 periods (c4). The new top digit then has
at least 3.7x10^10 and 1.4x10^12 blocks. Each list covers the 120 top digits until the deepest of them runs out. Digits
born later never change the drains of older ones.

**Small margins do not halt here.** In b1/b2 a collapse can halt when the run beside it has 5 blocks or fewer. Here
`py/cprobe.py` took c3's state at 10^640, set the top digit to 1 to 8 blocks and the second to 8, 10, 14 or 17
blocks, and ran the exact model through the collapse. 29 of 30 probes ran out of the small digits with margins of
0 to 6 blocks. Each time the small digits merged into the 18,786,7xx-block third digit, and the usual far-end
cycle went on. No sweep halted. One probe (top 6, second 14) was stopped by a time limit inside a long sweep before
its collapse. The table is `data/c3_small_margin_probes.txt`. So this counter's top region absorbs a collapse even
at margin 0, at least next to a large digit. How the machine could halt is still not known (section "Halting
condition").

**Not covered.** c4's next collapse is thousands of decades past its 10^1900 checkpoint, too far for an exact run at
today's speed (c3's run took 2.2 hours for 1,360 decades, at 670 to 2,100 digits). The two T71 machines
`1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` and `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` run a different
counter. Their own accelerator (`py/lean.py` of that folder) gains about one decade per 60 hours, and their next
collapses are near 10^350 and 10^1318. They are covered by their arithmetic itinerary of 5 December and by both
parity probes of the far-end collapse (4 and 7 December), not by an exact run. Porting `py/oacc.py`'s closed-form
jumps to their counter rule would be the way to reach them.

    python3 py/cmargins.py check data/cmargins_c4_1e641.txt data/cmargins_c4_1e1901.txt
    python3 py/cmargins.py check data/cmargins_c3_1e640.txt data/cmargins_c3_1e2000.txt
    python3 py/cmargins.py itinerary data/cmargins_c3_1e2000.txt 120
    python3 py/cmargins.py itinerary data/cmargins_c4_1e1901.txt 120
    python3 py/cmargins.py snap c3 STATE.txt OUT.txt        # from any lr_oacc.py checkpoint
    python3 py/cprobe.py py c3 STATE.txt 4 8 350 50         # one small-margin probe

## What is proved, and how firmly

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (E1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 99,142 cells have been visited and 42,433 of them hold a 1. | `holdouts/triage.json` |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a bouncer-like shape) (fitted exponent 0.489). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a counter or of a Collatz-like map whose values are written on the tape (fitted exponent 0.062). | `tools/py/bbtools/triage.py` |
| kernel | **11 shift rules.** For every n, the head crosses n copies of a short word in a fixed number of steps per copy and leaves another word behind (for example the head going left over `0111` and leaving `0100`, 18 steps a copy; these cross the 111-blocks of the counter). Generated and proved by `bbtools.symtm`, checked by Lean's kernel. | `lean/Rules.lean`, generated by `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rules.py` |
| trusted | **No halt in the first 10^19 steps.** A macro simulator (blocks of 4 cells, crossing long runs of equal blocks in one go; it agrees with the direct simulator at 2x10^9 steps) runs 10,000,000,000,378,843,465 steps without a halt, through the collapses at about 3x10^17. | `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c`; output in `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/c2_msim.txt` |
| heuristic | **The draining law.** Between collapses, the segment j places from the growing end loses 2*3^j blocks per cycle (6, 18, 54, 162, ... per sampled cycle of the macro run), with occasional off-by-one irregularities at the junk near the ends. It is checked on the cycles of the direct run to 4.5x10^9 steps (failing exactly at the collapses) and on the macro run to 10^19; the far-end rule that makes new segments is not pinned down. | `python3 holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/cmap.py c2` |
| heuristic | **The next collapse.** At 10^19 steps the three segments next to the growing end hold 22,849, 4,261 and 3,351 blocks; the 4,261 runs out first, after about 240 more cycles; cycles have been getting longer by a factor of about 2 on average, so that is far beyond reach. | `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/c2_msim.txt` |
| trusted | **Right-end events to 10^13 steps (16 November 2026).** Listed with the record-printing macro simulator, no halt; no new law. | `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msimev.c` |
| kernel | **The counter sweep, for every number of carry digits.** `sweepZ` and `sweepO`: from a sample, any list of T digits and a Z or O stop digit, the machine reaches the next sample with the T digits turned into Z digits (same runs), the stop raised by one, the run changes of the counter rule, in 10 per block of the chain and of the last run, 28 per chain digit, plus 42 steps. Six pieces proved by `bbtools.symtm`, joined by induction over the list (24 November 2026). | `lean/Chain.lean` of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB, generated by `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/chain_lean.py` |
| trusted | **The digit model is exact on the direct run.** Every sample (a new cell at the bouncing end in state D, or B in the mirror) of the direct run to 3x10^7 steps equals the model: 3,851 sweeps (1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD) and 4,049 (1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB), no mismatch. | `CMACH=c2 python3 holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/cdigits.py check 3e7` |
| trusted | **The accelerator is exact.** Every closed-form counter jump and cycle jump of `py/oacc.py` equals plain sweeps (11,513 and 4,945 over 6x10^6 sweeps); accelerated states equal the direct run cell for cell at 1.13x10^11 steps (1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD) and at 9.7x10^9 and 3.2x10^10 steps (1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB). | `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/oacc.py test`, `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/directcheck.py` |
| trusted | **Through the forecast collapses, to about 10^100 steps.** The run of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB passes its top digit running out at 1.1x10^32 steps; the run of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD passes the merge of its top digits at 6.0x10^65 steps; both go on to about 10^100 steps (103 to 104 digits) without a halt (24 November 2026). | `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/c?_oacc_decades.txt`, `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/c?_collapse_*.txt` |
| kernel | **The same table as 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB, started in state C.** Mapping the states of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB (mirror, A→E, B→D, C→A, D→B, E→C, F→F) turns its table into this one, transition by transition (`is_tie`). Any number of steps carries across (`tie_steps`), and `halts_iff` proves that this machine halts from blank tape exactly when that table halts from blank tape started in state C. The four holdouts of this counter are one table started in states A, C, D and E: different runs, so this settles no second halting question. `tie_sample`, `sweepZ` and `sweepO` carry the counter rule over to this machine's samples (state D) for any number of carry digits (9 December 2026). | `lean/Tie.lean`, generated by `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/tie_lean.py` |
| trusted | **No halt in the first 3.1037×10^640 steps (exact digit-model accelerator).** The exact accelerator of the digit model (closed-form counter jumps, cycle jumps and measured affine splices of long sweeps, each checked against plain symbolic sweeps) follows the run past 10^640 steps, 669 digits at the end, through the top-digit collapses at 6.0×10^65 and between 10^552 and 10^553, without a halt (9 December 2026). | `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/lr_oacc.py c2 640`; log in `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/c2_oacc_decades_1e640.txt` |
| heuristic | **The next collapses (9 December).** At 10^640 steps the top digit holds 102,608 blocks and loses about 24 per power of 10, so it runs out near 10^5300 steps. A fit of the drain, not a proof. | `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/c2_oacc_decades_1e640.txt` |
| open | **Does it halt from blank tape?** Not known. Halting needs the head in state D on a 1 with a 1 to its right (D1 -> 0RE, E1 halts); inside the draining regime this does not occur, and what a collapse does in general is not known. |  |

## Lean

`lean/Rules.lean` is generated by `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rules.py` (one script for all eight machines of this worker;
`--check` compares the files instead of writing them) and is listed in `lean/check.sh` after `Blank.lean`:

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/lean/check.sh
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rules.py --check
```

## Many passes at once: 10^2500 steps in Lean (27 December 2026)

This machine is the table of `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` started in state C (`halts_iff`, `lean/Tie.lean`). For that table Lean now proves a fast map of the whole run, far end and
collapses included, and `long_run_C` in `lean/LongBound.lean` of [its folder](../1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/README.md) proves with compiled code: **no halt in the first 10^2500 steps**
(before: 3.1×10^640 steps, by a program). A halt needs several neighbouring digits of the counter to run out together. Among the collapses that can be computed ahead, the
smallest digit next to one that runs out has 1,792,750 gaps, so the odds of a halt are below about 10^-9 (heuristic). Details are in the section with the same title there.

## Pages

- [`pages/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/explainer.html`](../../pages/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/explainer.html)
- [`pages/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/proof-status.html`](../../pages/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`](../1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/README.md): rename A→B, B→C, C→A, D→E, E→F, F→D and exchange left and right; it is this table started in state C, in a mirror
- [`1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB`](../1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/README.md): rename A→C, B→D, C→E, D→B, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror
- [`1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`](../1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
