# 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC

bbchallenge id 148028. One of the six-state holdouts whose halting from blank tape is open. Family: **Fibonacci counter feeding a word**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1LA | 1RD |
| C | 1LA | 0LA |
| D | 1LD | 0RE |
| E | 0RF | 1RB |
| F | --- | 0RC |

## What it does

Each time the head, in state C, is at the left end reading `0 1 0`, the tape from the head on is
`C>0 (1 0)^z W`, where W is a word of odd blocks of 1s separated by single 0s. Read in pairs of cells the whole tape
is a string of binary digits (the second cell of each pair) and `(1 0)^z` is a run of z zero digits.

From one such moment to the next z grows by one, and the step counts grow by a factor tending to the golden ratio
(1.534, 1.583, 1.604, 1.609 at z = 37, 39, 41, 42): a counter of the Fibonacci kind, whose overflows rewrite W near the
counter. Eleven times in 10^11 steps z falls back to 1 and W is rebuilt longer (a restructure): at steps 105, 184,
529, 660, 3,423, 13,944, 149,177, 370,694, 1,993,257, 442,705,820 and 75,515,153,373 (W grows from 5 to 178 digits).
A halt needs F to read a 0 on blank tape at the right end, so it could only come out of a restructure.

**The word changes by a carry that depends on z.** Run one event again with only z changed
(`py/overflows.py slots`): the next event has W changed in a few digits that sit at fixed places for each z, the
places moving right as z grows, and the number of steps to it grows by the golden ratio (1,760, 2,648, 4,374, 7,384,
..., 2,381,024, 3,852,470 for z = 5..21 from the event at step 2,554,963; ratio 1.6180 at the end). This is the same
mechanism as in the binary sibling `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`, with Fibonacci counting in place of
binary: a counter of z digits on the left and a number held in fixed slots of W are advanced by the same ticks, and an
overflow of the left counter adds to W what it counted (a Fibonacci-sized amount, whose normalisation flips several
slot digits at once). Unlike the binary sibling, the change of one overflow is rarely a single carry (26 of the 132
regular pairs of events to 3·10^9 steps; the rest flip digits in both directions, as Zeckendorf normalisation does),
and the numeration of the slots has not been pinned down.

**The shuttle, first look.** Between events the head turns, in state A on a 0, at a fixed base cell (cell 48
relative to the left end at the event of step 451,388,940). Left of it the digit pairs (both cells `00` or `11`)
change at frequencies in ratios near the golden ratio, and the sequence of L values looks like a binary increment in
which the cleared carry region is rewritten as an alternating `1010` pattern, the Zeckendorf way of writing a
Fibonacci counter. Right of it single cells (53, 59, 67, 79, 85, 91, 97, 131, ... from the left end) change at roughly
halving rates, but not as a clean binary counter: R gains on about 1/φ of the ticks. So the two-counter picture of the
binary sibling carries over with a third level of counting in the right counter, and the binary sibling's
accelerated simulator (`py/accel.py` there) does not apply as it is.

**The numeration, decoded (7 December 2026).** At a tick start the head is in A on a 0 at the pivot cell b (every
such visit is one tick; b moves left at each restructure). Read the cells left of b in pairs
going left (`11` = 1, `00` = 0, least significant digit next to b):

* the first 6 pairs are a **lazy Fibonacci counter**: digits with weights 1, 2, 3, 5, 8, 13 and never two 0 digits in a
  row. It gains 1 per tick and runs through its 13 states 010101 (value 20) to 111111 (32), then carries out and
  resets to 010101. An increment whose lowest 0 digit is digit i sets digit i and rewrites digits below it as the
  alternating pattern ..0101 (`py/` scratch scripts in the project files, rows2.py);
* after a separator pair (1, 0) comes an upper counter in pairs, also read as lazy Fibonacci digits; it gains 3 or 4
  (in a Sturmian pattern, mean about 3.23) per overflow of the 6-digit counter, so its weights are not the low
  counter's continued; how its weights relate to ticks is not pinned down;
* right of b, cells b+5, b+11, b+17, ... (every 6th cell) are the bits of a **binary counter** R ('1' = 1). R gains 1
  exactly on the ticks where the low Fibonacci digit was 0 before the tick, so per 13-tick cycle of the low counter R
  gains 8, and over a whole overflow of the left counter R gains a Fibonacci number: the "W + F(z)" of the slot
  experiment.
* The left side does not depend on the right: replacing the whole right part by the right part from another time
  leaves 2000 ticks of the left part unchanged. The state the head comes back in from the right side depends only on
  the state it left in (checked at every use by the engine below); the left side's answers depend on its contents
  (entered in C a block returns D or F, the carry signal), which is why blockjump stalls at 10^7.8 steps here.

**Deep run (7 December 2026).** `tools/py/chain2/chain2.py` is an exact simulator built on that split: the left side
memoised by region (hashlife style), the right side a chain of finite transducers fed with the word of states the
left side sends, every assumed response checked and every failure replayed exactly by plain simulation. Its tapes
equal plain C simulation (`tools/c/tapeat.c`) at all 40 events to 3·10^9 steps and at step 75,515,201,517, just after
the 11th restructure. With words interned by content and a cache per pivot (7 December, later the same day) it ran without a halt to
**2.7·10^39 steps** (about 40 minutes), and after a faster search for the failing symbol (7 December, evening) to **2.7·10^88 steps**, by the night of 7 December to **2.8·10^114 steps** (tape 4382 cells at 1.96·10^114), by the morning of 8 December to **1.2·10^131 steps** (tape 5682 cells), and to **5.4·10^152 steps**, where one event needed more than the machine's memory in Python. From that checkpoint the C++ port `tools/py/chain2/chain2x.cpp` (same algorithm, checked to give the same events as the Python engine from a cold start to 1.47·10^25 steps, and the same events with and without guessed right-side answers from 5.4·10^152) continued to **3.2·10^163 steps** by 9 December, where the run stalled: after the restructure at 3.258·10^163 the engine kept choosing its pivot from 20,000-step samples and picked the old zone at -5346, while a direct simulation of 4·10^9 steps from that state shows the head spending about 95% of its time near -5940; with the new active zone buried about 300 blocks deep in the left side nothing could be reused. With the pivot chosen from 2·10^6-step samples (and node cleanup, a cap on the work per event that sends a wrong pivot back to the chooser) the run continued on 9 and 10 December to **1.1·10^204 steps**, through a further restructure at **2.467·10^201** steps, and on 11 December (right-chain cap raised, stale right-side answers relearned by plain simulation of the right blocks, `--rhofix`) through restructures at **1.874·10^295** and **4.196·10^377** to **2.1848·10^525 steps** (9,339 events, tape cells -19269..58), where it is parked: see *The phase at 2.18·10^525* below.
The restructures (the right side rebuilt, z back to 1, the pivot moved left) it found after 10^11: at about
**2,119,016,897,522**, **2,948,226,508,301,309**, **5.354·10^23**, **7.508·10^31** and **5.912·10^38**, **3.983·10^47**, **6.717·10^67**, **2.796·10^88**, **5.539·10^122**, **3.258·10^163** **2.467·10^201**, **1.874·10^295** and **4.196·10^377** steps (the epochs from 5.9·10^38, from
3.98·10^47 and from 3.258·10^163 alternate between two pivots). The tape at the restructures from step 40,000 on is 112, 144, 180, 222, 288, 364, 464,
590, 804, 1094, 1428, 1868, 2498, 3332, 4470, 6018 and about 7900 cells long, growing by a factor of about 1.3 per epoch, while the epochs themselves grow
irregularly (log10 of the restructure steps: 4.6, 5.2, 5.6, 6.3, 8.6, 10.9, 12.3, 15.5, 23.7, 31.9, 38.8, 47.6, 67.8, 88.4, 122.7, 163.5, 201.4). The pivot moves left by 1.2 to 1.5 times as much each epoch
(-745, -1014, -1229, -1650, -2427, -3258, -4233, then -5942 (the engine first alternated with -5346), then -7853, cells from the start).

## What is established

**Proved in Lean, kernel only** (`lean/Blank.lean`): the halting configurations (`step_none_iff`); no halt in 10,000
steps (`blank_runs_kernel`).

**Proved in Lean, kernel only** (`lean/Edge.lean`, `lean/EdgeCert.lean`): a closed tape language from windows of four
cells covers the run from blank tape; every halt happens in state F with blank tape from the head on, so the machine
halts exactly when F reaches the blank region at the right (`halt_at_edge`, `halts_iff_edge`).

**Proved in Lean with `native_decide`**: no halt in 10^7 steps (`blank_runs_native`).

**Computed** (Python, `tools/py/chain2`, exact, checked against C as above; C++ port from 5.4·10^152): no halt in 2.1848·10^525 steps; restructures at about 2.119·10^12, 2.948·10^15, 5.354·10^23, 7.508·10^31, 5.912·10^38, 3.983·10^47, 6.717·10^67, 2.796·10^88, 5.539·10^122, 3.258·10^163, 2.467·10^201, 1.874·10^295 and 4.196·10^377 steps.

**Computed** (trusted C): no halt in 10^11 steps (`tools/c/tmrun.c`; 423 cells, 339 ones). All 179 overflow moments
of the run (C at the left end on `0 1 0`) have the shape `(1 0)^z W` with W of odd blocks.

**Computed** (Python, `py/overflows.py`): the per-overflow changes of W in the run to 3·10^9 steps (26 single
carries, 106 other local changes, 28 restructure pairs); the re-runs of one event with z = 0..21 (fixed change places
for each z, step counts growing by 1.618).

**Heuristic**: the counter is of the Fibonacci kind (ratio of successive overflow gaps tends to 1.618: between
1.6179 and 1.6181 at every overflow from z = 23 on in the epoch from step 442,705,820); the two counters on one clock.

**Open**: the rule from one epoch to the next, whether a restructure can produce the halting configuration, and the
question.

## Status

Open. Lean proves (kernel) the halting configurations, no halt in 10,000 steps and that a halt can only happen at the
right edge; `native_decide` gives no halt in 10^7 steps. The macro structure is observed, not proved: no counter law
is a theorem yet.

## The phase at 2.18·10^525 (12 December 2026)

After the event at 2.1848·10^525 steps the carry ran through every right block down to the pivot (-14259) and the
right side stopped being passive: the state an excursion into it returns in now depends on its contents, which is
the assumption chain2x is built on, so the engine stalls (about 10^96 steps per 6 minutes). Plain simulation of
10^10 steps from that state shows the shape of the new phase. The head stays within -14341..-13966; counting how
often each cell is changed, the counts grow by about the golden ratio every 2 cells towards the pivot on the left
(1, 1, 2, 2, 3, 3, 4, 4, 6, 6, 10, 10, 17, 17, 27, 27, 45, 45, 71, ...; even runs of 1s separated by 00) and halve
every ~6 cells going right (odd runs separated by single 0s). So there are two counters, a Fibonacci-rate one on the
left and a binary-rate one on the right, both driven from the pivot. The left end of the tape is about 5,010 cells
from the pivot, so the next frontier event needs roughly phi^2505 ~ 10^523 more steps.

A two-sided nested-region simulator (`tools/py/chain2/spiral.cpp`: region R_n is R_(n-1) plus one cell on a fixed
pattern of sides, run-until-exit memoised) is exact (same tape and step count as plain simulation up to 1.37·10^9
steps) but gives no speed-up: 200 to 650 steps per memo entry for every side pattern tried (LR, LRR, LLR, LRRR,
LRRRR). The low parts of the two counters do not recur together, so memoisation cannot compress this phase; going on
needs a rule for this phase derived by hand. No halt.

## How far it was run

Exact accelerated run (`tools/py/chain2/chain2.py`, from 5.4·10^152 its C++ port `chain2x.cpp`): 2.1848·10^525 steps, no halt.

Direct C simulation to 10^11 steps (the 11th restructure at 75,515,153,373). No accelerated run: the per-overflow
change of W is known only by simulation, which costs as many steps as the overflow itself.

## Open questions

* The left counter is lazy Fibonacci and the right one binary (above); still open: the weights of the upper left counter and the rule of a restructure.
* (older) Find the numeration of the slots of W (positions 2, 19, 22, 25, ... at the event of step 2,554,963) so that one
  overflow is W -> W + F(z) for a Fibonacci-type F; the re-runs with every z give the data for it.
* Decode one tick as shift rules and prove the counter laws in Lean.
* Then the restructure, which decides the epochs.
* Build an accelerated simulator on (z, W) once the per-overflow rule is known, to follow many more epochs.

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine, the halting configurations and bounded runs (generated) |
| `lean/EdgeCert.lean`, `lean/Edge.lean` | the closed tape language (from `bbtools.ctl`, K = 4) and the right-edge theorem |
| `py/overflows.py` | the overflow events as (z, W), the changes of W between them, the re-runs with other z |
| `py/tmsim.py` | a plain simulator started from a given tape, run to the next event |

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC 100000000000 records 100000
./tmrun 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC 3000000000 at C L 1000 > ev.txt
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/overflows.py check ev.txt
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/overflows.py slots ev.txt 2554963 0 22
```

## Pages

- [`pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/explainer.html`](../../pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/explainer.html)
- [`pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/proof-status.html`](../../pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/proof-status.html)
