# 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---

bbchallenge id 104920. Group G01. **A list of frozen blocks with one growing block**, analysis only begun. Open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 0RC | 0RF |
| C | 1RD | 0LE |
| D | 1LA | 1RA |
| E | 1LC | 1RB |
| F | 0RB | --- |

## What it does

Sample the run when the head is in state E at the left end of the tape. Since step 9.1·10⁶ the tape has been

    E> (10)^2 (0100)^189 (10)^3 (0010)^633 (01)^2 (0001)^n  tail

with a short tail (`0^5 1^2`, `(001)^2 1`, `0^2 1^2`, empty, …). Only n changes:

    n = 13, 159, 363, 649, 1050, 1612, 2398, 3499, 5039, 7197, 10215, 14443, 20361, 28645, 40230   (step 1.93·10¹⁰)

which is a factor of 1.44 falling to 1.40 per event. The frozen blocks are what is left of earlier levels: the block
of `0100` grew 2, 4, 7, 11, …, 135, 189 and froze at step 432,110; the block of `0010` grew 27, 66, …, 452, 633
and froze at step 9.1·10⁶. At the last event the tail is `0^2 (10)^2 (0010)^7 0^2 1^2`, which may be the start of
the next level.

During one E-to-E pass the head sweeps the whole tape, and blocks are moved 14 copies at a time. For example,
sampled at the right end, the middle block (written `(1110)^j` during the sweep) loses 14 copies per B-event while
the block to its left gains 14.

The ratio is not constant and the tail changes from event to event, so the event map has more structure than a
single number. Neither the map nor the halting condition is known yet.


## Decode (14 December 2026)

See [decode/NOTES.md](decode/NOTES.md). Its first part (the growth law) is observed, not proved. Its second part (24 December 2026) gives one round trip as a rule on blocks, proved in Lean for every block length (`lean/Rounds.lean`, from `py/rounds.py`): in a round the bar `(1110)^a 0 (0111)^b` moves two words and a seven-form tail counts; when the bar is used up, a reset rebuilds the block next to it with seven new words for five old ones. That is where the growth factor 7/5 comes from.
## What is proved

| level | result | where |
|---|---|---|
| kernel | the halting configurations (F1); no halt in 10⁴ steps | `lean/Blank.lean` (generated) |
| native | **no halt in the first 10^6825 steps**: 40,000 cycles, worked out gate by gate (8 minutes; see "Gate by gate") | `no_halt_far`, `lean/NestFar.lean`; the program is proved by the kernel in `lean/NestVisits.lean` and `lean/NestRun.lean` |
| native | no halt in 10⁷ steps | `lean/Blank.lean` |
| kernel | 15 sweep rules, each for every n and every tape around (see below) | `lean/Rules.lean` (from `py/rules.py`) |
| kernel | 7 round rules and 3 reset rules on blocks, for every block length | `lean/Rounds.lean` (from `py/rounds.py`) |
| kernel | the right part of the tape as a nest of one-bit gates around a counter: every such nest answers the head's visit with another nest of the same depth (`nest_ticker`), and with such a right part a bar of b + 2j words is carried 2j words in j rounds (`bar_run`) | `lean/Nest.lean` (by hand), on the 13 rules of `lean/Tick.lean` (from `py/tick.py`) |
| kernel | the bar at the left end used up, with a gate behind it: the old bar is rebuilt and parked and the gate's block becomes the new bar, for every length (`used_up_in`, `used_up_out`) | `lean/Tick.lean` |
| trusted | F is entered only in the step that adds a word at the left edge of a bar, always on a 0 that step wrote (3·10⁹ steps, 61,224 entries) | `c/fcen.c` |
| trusted | no halt in the first 7.72·10^469 steps: 200,000 moves of the run by rounds with the frontier rules (5 minutes) | `py/nestsim.py` (see "The frontier") |
| trusted | no halt in the first 2.49·10⁸⁹ steps: 30,000,022 moves of the run by rounds from blank tape (14 minutes) |  `py/nestsim.py` on `py/blocksim.py` (see "Running it by rounds") |
| kernel | 22 turns (and 5 of the partner's run), each for every tape around | `lean/Turns.lean` (from `py/turns.py`, `c/turns.c`) |
| trusted | the first 2·10¹¹ steps are copies of the 15 rules and these 22 turns, nothing else | `c/turns.c` |
| kernel | this table is the table of 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC in a mirror; this machine halts if and only if that table halts when started in its state B | `is_mirror`, `halts_iff`, `lean/Mirror.lean` (from `py/mirror.py`) |
| trusted | the shape of the E-events up to 1.93·10¹⁰ steps | `py/events.py 2e10` |

## The sweeps, carried over from the same-table partner (23 December 2026)

This machine and 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC are one table: read the partner's table in a mirror and
rename its states A, B, C, D, E, F to D, A, B, F, C, E. `lean/Mirror.lean` proves it (`is_mirror`, 12 cases by `rfl`)
and concludes that this machine halts from blank tape if and only if the partner's table halts from blank tape when
started in its state B (`halts_iff`). The partner's folder has the same file the other way round (its question is this
table started in D). The two runs are different, so this does not say that the two machines halt together.

The partner had twelve shift rules in Lean. `py/rules.py` turns each around (left and right exchanged, words reversed,
states renamed) and proves it again for this machine: `lean/Rules.lean`, kernel only, every n and every tape around.
`py/coverage.py` then counts how much of this machine's run consists of copies of those rules:

| rules | share of the first 10⁸ steps |
|---|---|
| the partner's twelve, mirrored | 62% (only three of them are ever used) |
| with three more, found here | 99.75% |

The three new rules are `shift_C_1110_l` (C, standing on a 1, goes left over `(1110)^n` and leaves `(1000)^n`, 12
steps a word), `shift_C_110_l` (the same over `(110)^n`, leaving `(100)^n`) and `shift_A_0_l` (A, on a 1, goes left
over `0^n` and leaves `1^n`). Two rules make up almost all of the run:

    L (1110)^n C> 1 R   ->   L C> 1 (1000)^n R      74.75% of the steps   (shift_C_1110_l)
    L B> 0 (0100)^n R   ->   L (0111)^n B> 0 R      24.90% of the steps   (shift_B_0_0100_r, the partner's shift_C_0010_l)

So a round trip is B going right, turning `0010` words into `0111`, and C coming back, turning `1110` into `1000`.
What is left, a quarter of a percent of the steps, is the turns at the block borders and the two ends, which are not
proved. The same count on the partner's run (`py/coverage.py 3e7 D`, the table started in D) gives 99.64% with the
same two rules in front, so the three new rules went back to the partner's folder too. Its old list covered only
the leftward one of its two long sweeps.

## The turns: the whole run as 15 sweeps and 22 turns (24 December 2026)

Cut the run wherever a copy of a rule of `lean/Rules.lean` starts at the head. The stretches in between are the
turns. `c/turns.c` collects them, each as the cells it visits before and after:

| turn | before | after | steps | first at step | times |
|---|---|---|---|---|---|
| 0 | ` A> 0000` | `10 A> 11` | 4 | 0 | 1 |
| 1 | `001 A> 11` | `1110 C> 1` | 7 | 7 | 10 |
| 2 | `00 C> 1100` | `11100 B> 0` | 7 | 26 | 634,196 |
| 3 | ` B> 000` | `0 A> 11` | 3 | 37 | 405,450 |
| 4 | `11 A> 1110` | `1010 A> 11` | 12 | 43 | 114,380 |
| 5 | `1 A> 1` | ` C> 10` | 1 | 58 | 285,974 |
| 6 | `00 C> 11000110` | `11100010 A> 11` | 16 | 66 | 9 |
| 7 | ` B> 00110` | `010 A> 11` | 9 | 215 | 57,181 |
| 8 | `11 A> 111110` | `101010 A> 11` | 18 | 269 | 57,208 |
| 9 | `00 C> 1` | `11 A> 0` | 4 | 300 | 19 |
| 10 | ` A> 000110` | `1010 A> 11` | 10 | 312 | 11 |
| 11 | ` B> 01` | `0 C> 1` | 1 | 501 | 348,318 |
| 12 | ` B> 0011110` | `01010 A> 11` | 15 | 605 | 57,176 |
| 13 | `00 C> 1100011110` | `1110001010 A> 11` | 22 | 14,222 | 8 |
| 14 | ` A> 010000` | `1000 A> 11` | 6 | 14,262 | 14 |
| 15 | `00 C> 110000` | `111000 A> 11` | 10 | 56,726 | 70 |
| 16 | ` B> 001111110` | `0101010 A> 11` | 21 | 60,007 | 6 |
| 17 | ` B> 0010` | `011 A> 0` | 3 | 61,079 | 6 |
| 18 | `11 A> 11111110` | `10101010 A> 11` | 24 | 429,807 | 4 |
| 19 | `11 A> 111` | `101 B> 00` | 9 | 435,911 | 233,822 |
| 20 | `11 A> 11111` | `10101 B> 00` | 15 | 744,729 | 60 |
| 21 | `11 A> 11110100` | `101011100 B> 0` | 15 | 751,293 | 60 |

**Observed:** these 22 are all the turns in the first 2·10¹¹ steps from blank tape, and no new kind appears after step
751,293. In those steps 99.9939% are rule copies and the rest are these turns, so on that stretch the run is nothing but
the 15 rules and the 22 turns. **Proved** (`lean/Turns.lean`, kernel, by running each): every turn is a rule for every
tape around it, because a turn reads only the cells shown.

None of the 37 moves contains the halting transition (F reading 1). So a halt needs a configuration where no rule copy
starts and no listed turn fits. Whether the run can reach one is the open question, now stated over 37 moves instead of
single steps. It is not proved that the list stays complete.

The partner's run (this table started in D) was cut the same way, to 2·10¹⁰ steps: 26 kinds of turns, 21 of them from
the list above (all but turn 0, the start), and five more, four of which happen once at the start:

| turn | before | after | steps | first at step | times |
|---|---|---|---|---|---|
| 0 | `0 D> 00000` | `1000 A> 11` | 7 | 0 | 1 |
| 2 | `00 C> 1100011` | `1110001 B> 00` | 13 | 35 | 1 |
| 6 | `00 C> 11` | `111 B> 1` | 5 | 83 | 1 |
| 7 | ` B> 1000110` | `00010 A> 11` | 11 | 90 | 1 |
| 23 | ` A> 001` | `10 C> 1` | 2 | 106,311 | 30 |

These five are in `lean/Turns.lean` too (`turnD_n`).

## A closed set of tapes: tried, not found (24 December 2026)

`py/closedset.py` looks for a set of tapes that the machine maps into itself and that holds no halting tape. Tapes
are written as cells and blocks `(w)^n` of repeated words, and a block's count is kept exactly up to a bound M and
modulo P beyond it. From blank tape:

| counts kept | result |
|---|---|
| none beyond 6 copies (M = 6, P = 1) | reaches a halting tape after 187,335 abstract tapes |
| mod 2 (M = 4) or mod 4 (M = 8) | no halting tape and no closed set within 300,000 abstract tapes |

The halt in the first row is `(1110)^n 1 1 A> 0 1 1 ...`: A on a single 0 in front of `11`. The real run has more
zeros there, so the number of zeros in front of the right end matters, and a set that forgets block counts cannot
work. With counts mod 2 or 4 the search finds no halt, but it does not close either: its tapes keep getting longer
as the search goes on (more blocks side by side), as the real tape does when a new level starts. A closed set would
have to repeat whole groups of blocks, which needs the level structure of the Decode section first. Nothing here is a
proof either way.

## Running it by rounds (24 December 2026)

`py/blocksim.py` is a simulator on words with exact repeat counts (Python integers): a move is a sweep over a whole
entry `(X)^n` by one of the 15 rules of `lean/Rules.lean`, or a single step. It also finds sweeps of its own when a
stretch is being walked word by word, and uses one only after running a single copy on its own cells (`verify`:
the head must stay inside the word and its context, which proves the sweep for every n). `python3 py/blocksim.py
--check 5e6` compares the tape with a direct run after every move.

`py/nestsim.py` adds two jumps, both applications of theorems of this folder:

* all the rounds of a bar at once (`bar_run`, `nest_ticker` in `lean/Nest.lean`): the right part is read as gates
  around a counter, each gate's flag is a binary digit, and the counter takes its ticks seven at a time. If the
  innermost part is not a counter, the jump stops before the first visit that would reach it;
* the 7/5 loop (`reset_0` to `reset_2` in `lean/Rounds.lean`), all its turns at once.

Checks: `--check SECONDS` runs with and without jumps and compares tape and step count after every jump (88 jumps,
to 8.8·10^10 steps, in 200 s); `--selftest 6000` compares 4,400 jumps on random small tapes with a direct run. The
code is Python and is not checked in Lean; the trust level of a run is "trusted computation, tested".

**Result.** `python3 py/nestsim.py 30000000` runs 30,000,022 moves from blank tape in 14 minutes and stands at step
249,566,722,582,655,036,837,341,563,832,980,171,601,298,863,323,699,345,790,092,774,326,656,902,889,877,871,904,964,488
(2.49·10^89) without a halt; its last lines are in `py/nestsim_3e7.txt`. The tape then has 76 blocks of more than
100 words, the largest with 40 digits in its length. The earlier records here were 6.93·10^22 steps
(`tools/c/rleaccel.cpp`) and, on the community tracker, 2·10^32.

What it does not jump yet is a bar that sits inside the nest: it moves one phase per visit that reaches it, and
each such visit is walked move by move. See [decode/NOTES.md](decode/NOTES.md), "One picture".

## The frontier (24 December 2026, afternoon)

The parts the run by rounds could not read turned out to be one thing: a **frontier** that moves through the nest of
gates from left to right. As a marker `001010` in front of a gate, one visit lets it turn the gate's block into a
bar, run all that bar's rounds against everything behind the gate, and put the block back as a gate one or two
words longer, with the marker (or the frontier in a waiting phase) behind it. In front of the counter it runs the
counter's block against the end of the tape, which is the 7/5 loop, and two of the five residues of the block
length mod 5 leave a new gate with a new counter behind it. `decode/NOTES.md`, section "The frontier", has every
rule with its step count.

With these rules in `py/nestsim.py`, the run from blank tape is a single cycle, again and again: the bar of 189
words at the left end gives the nest 94 visits (one jump), a fixed stretch of 10,218 steps puts the bar and the
first gate (633 words) back, and the next 94 visits follow. Everything that changes is inside the nest, and it
changes by the rules. Only two kinds of stretches are still walked step by step: that fixed stretch, and the marker
arriving at a counter in one of its two short-lived end forms (22 times in 200,000 moves).

**Result.** `python3 py/nestsim.py 200000` stands at a step count of 470 digits, 7.72·10^469, without a
halt, after under 5 minutes (`py/nestsim_frontier_2e5.txt`). The same table started in D, which is the run of the
partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC, stands at 6.76·10^489 after 200,000 moves, also without a halt
(`python3 py/nestsim.py 200000 D`, `py/nestsim_frontier_2e5_D.txt`).

Continued on 24 December as long runs, the two stand at about 10^1194 steps (449,728 moves) and 10^1228 steps
(584,832 moves, start state D), no halt; they were stopped there.

**How far this is trusted.** The frontier rules were first read off direct runs on small tapes; the main ones are Lean theorems now
(below), but the simulator's step counts and its handling of short-lived end forms are only tested. Tests: `--selftest` compared 46,000 jumps on random small tapes containing every form with direct runs, tape
and step count; `--check-frontier 60` compares the real run with and without the frontier rules at every jump
(205 jumps, to 10^43 steps); against the first version of the simulator the run agrees at every one of 364 jumps
up to 10^72 steps, and the partner's run up to 10^57. Beyond 10^89 steps nothing but the rules themselves vouches
for the figure.

**Why this matters more than the figure.** The machine halts only if the nest, under these rules, ever shows the
bar something the rules do not cover. An earlier version of this page called the next step "show that the set of
nests is closed under the rules". It is not, as the next section shows: the rules need blocks of at least three
words, and gates do run down to nothing.

### Gates run out, and small nests can halt

- **Gates drift.** Over the cycles a gate gains or loses words at a steady rate. The fourth gains 2 words every 3
  cycles; the sixth (1,188,876 words) loses 1 word every 6 cycles. The first gates do not depend on what is behind
  them, so they can be followed alone (`python3 py/cyclerun.py --front 9 CYCLES`): the sixth is down to 2 words
  after 7,133,218 cycles.
- **What happens there.** Played with a stand-in for everything behind the seventh gate, the sixth gate shrinks to
  one word and is gone at cycle 7,133,230. There is no halt, and the cycle goes on with the gates in front of it.
- **But small nests can halt.** Direct runs (`c/smallnests.c`, no fitted rule) put 3 to 6 random gates of 1 to 8
  words behind the machine's real front. Of 255 such tapes 4 halted, each of them starting with one-word gates
  close to others; in the rest gates ran out and merged without a halt. The end of the tape is not needed for
  this: a used-up gate next to the wrong neighbour is enough, however long the rest is.
- **One small gate between two long ones.** A random sample (191 tapes, gate of 1 to 4 words) had no halt, but a
  systematic check found some: of 800 starts each (all flags, all five things that can stand in front of and behind
  the gate, both parities of the neighbours), 52 halt with a gate of one word, 16 with two words, and none with
  three or four (`c/shortgate.c`, 5·10⁷ steps each). In every halting start the frontier waits right behind
  the short gate, and there is something in front of it too.

So a proof cannot say "every nest of this shape runs for ever". It needs a statement about what stands around a short
gate: never a waiting frontier on both sides of a gate of one or two words, and never several short gates together.
The first is settled by a finite graph, by computation (`c/shortgraph.cpp`; notes, "Short gates as a finite
graph"): a gate running down from three or more words between two long ones is used up without a halt, whenever the
markers arrive. With two short neighbours the same graph does reach the halt, from nearly every start, if the markers
arrive at the worst moments; with random arrival times 38 of 13,800 trials halted. The second depends on how the lengths of far gates come out.

**The chain of used-up gates** (`py/chain.py`; notes, section of that name; computation). As long as no front gate is
short, each one repeats exactly: gate 4 every 3 cycles, gates 5 and 6 every 6, and from there the period doubles from gate to
gate. So whole stretches can be skipped, and the front followed from one used-up gate to the next. A used-up gate
is not just gone: its two neighbours join into one long gate, and a new repeating pattern starts. The first five
end at cycles 7,133,237, then 84,359,044, then 196,970,858, then 130,111,058,235, and 2,254,345,572,614. None halts, and
in each the other gates followed have at least 8,120 words (the third gate, which does not change), so no two short
gates met. This covers only the front gates that were followed, not those far behind, and it is not yet a reason for all time.

**The doubling is proved** (`lean/Doubling.lean`; notes, last section). As long as no gate is short, the numbers of one gate follow
from those of the gate in front by a short recurrence. For that recurrence it is a theorem that a gate repeats with at most
twice the period of the gate in front (three times, at the first step), so the j-th with period 3·2ʲ, its length up
to a constant change. This is true from any starting lengths, so in every new pattern too. That the machine follows the recurrence is
checked against the simulator's rules (`py/doubling_check.py`, 22 gates, 6,000 cycles) and not yet derived from the tape in
Lean.

**Which gates shrink** (`c/drifts.cpp`; notes, last section; counted, not proved, except the limits on the speed). There are two kinds
of pattern, and the first few gates decide which one it is. In the *still* kind all far gates have speed exactly 0. In the
*drifting* kind they keep drifting, with typical speed 1/√period, so 1.4 times slower from gate to gate, and 34 to 50% of them
shrink. The first pattern of the real run is still, the next four are drifting. In all 6,400 random starts tested some
gate shrinks, so the front never comes to rest and gates keep running out. Two neighbours short together would then be a
coincidence: roughly one chance in 10¹¹ for the whole future, if the lengths behave like unrelated numbers. That is an estimate, not a proof.

### In Lean: the frontier rules and the cycle

The rules of the frontier are now theorems, for every length and every tape around them (no `sorry`, no
`native_decide`):

- `lean/FrontierGate.lean`: the three waiting phases behind a gate (`wait0_tick`, `wait1_tick`, `wait2_tick`) and the
  marker over a gate of at least two words in its four cases (`marker_wait_0/1`, `marker_pass_0/1`).
- `lean/CounterMarker.lean`: the marker at the counter for each of the seven tails (`marker_counter`), with the 7/5
  loop as `loop_run`.
- `lean/Clears.lean`: a frontier waiting behind a gate, short or long, has moved on after three visits (four if the
  gate's flag is 1), and a marker crossing a gate of at least 10 words leaves time for that (`long_gate_clears`).
- `lean/Cycle.lean`: `cycle`, the whole cycle from the start form
  `0^inf (1110)^189 1101 B> 001110 (0010)^633 0 0 R` back to the start form, given that the part behind the first gate
  answers its visits (one, then 317, then 46); and `cycle_forever`, that a set of parts closed under this cycle never
  halts. What is missing for the machine is such a set. That the run from blank tape reaches the start form is
  `start_at` in `lean/NestFar.lean` (`native_decide`).

## No halt in 10<sup>24</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>24</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/lean/check_big.sh      # about 3 minutes
```

## Gate by gate: no halt in 10^6825 steps, in Lean (28 December 2026)

`py/nestsim.py` and `py/cyclerun.py` take one cycle after the other, and each cycle goes through all the gates. That
gets slow, because the tape gains about one gate every five cycles. `lean/NestRun.lean` turns this around. It takes
all the cycles at once and goes through the tape one time, from the left to the right.

**Operations.** What a part of the tape gets from the gate in front of it is a list. Its items are blocks "a visits,
k words off, t visits, u words on" and marker visits. One cycle gives the part behind the first gate the list
"one word off, 318 visits, marker, 45 visits". The lists of many cycles are simply joined.

- **A gate** turns its list into the list for the part behind it (`gateRun`). Every second visit is handed on. A marker
  gives the part behind about n/2 visits, n the words of the gate, and then stands or waits behind the gate.
- **The end of the tape** works its list off (`endRun`): the counter with its seven tails, the marker's 7/5 loop, and the
  short-lived end forms. When the marker leaves a new gate, the rest of the list goes to that gate.
- **Blocks in a row become one block** (`emit`), because a word in front of a part changes nothing in what the
  part does (`Vis.frame`). So a gate gets one block and one marker for each cycle, whatever its depth.

If the program gets through, every visit in the lists was answered as the rules say (`cycles_sound`). It stops if a rule
does not fit, for example if a gate has too few words left to give one off. This did not happen. The steps are bounded
from below: a marker that makes q laps at the end of the tape takes at least 200 q² steps, and the other steps are not
counted. `py/gatewise.py` is the same program in Python.

**Result.** After 9,106,450 steps the run from blank tape is at the start form, with the counter `(0010)^14 010011` behind
the first gate (`start_at`). 40,000 cycles from there take more than 10^6825 steps (`no_halt_far`,
`native_decide`, about 8 minutes). `py/gatewise.py --check 600` compares the lengths, flags and waiting phases of all
gates and the counter with `py/cyclerun.py`, every 50 cycles up to 600 (then 111 gates): they are the same.
The proved bound was 10^48 before, and the longest computed run stood at 10^1194.

```sh
holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/lean/check_far.sh      # about 8 minutes
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/gatewise.py --check 600
```

The cycle changes only when one of the front gates runs out, for the first time after 7,133,237 cycles ("Gates run out").

**The run from state D** is the run of the partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC. It uses the same gates with
another front: `0^inf (1110)^k 1101 B> 001110 W`, k even. One round leads from k to k + 2 (`round`, `lean/RoundD.lean`,
for every even k from 8 on and every W; the seven rules of the front are `lean/FrontD.lean`, from `py/front_d.py`). In each
round W gets three visits, three markers and about 3k/2 more visits. When the first gate is used up, the front
takes the next gate in, and the start form is back with a longer front (`change_lead`, `lean/FrontChange.lean`, for every even
front of 40 or more words, 16 cases, from `py/front_change.py`). 1,944 rounds, one such change and
12,000 more rounds give no halt in 10^7237 steps from state D (`no_halt_farD`, `lean/NestFarD.lean`), and the same for the
partner (`H149506.no_halt_far`). See its README.

**A front of odd length stays as it is** (`round_odd`, `lean/RoundD.lean`): one round leads from k words back to k words, for every odd k
from 9 on and every W. The cycle of this machine is the case k = 189 (`startOf_eq`). `c/fronts.cpp` follows the first gates of the
partner's run alone, for 100 million rounds.

**A used-up gate between two long ones vanishes** (`vanish_sound`, `lean/Vanish.lean`, for all lengths): when the marker comes in and a gate of one
word is asked for two, its two neighbours are one gate after 4 or 8 visits, and no case halts. `vanish` gives the length of the new gate and all
visits to the gates behind. The data are from `py/vanish.py`; the partner's README has the details. A gate that has just as many words as it is asked for
stays and gets words again (`last_one`, `last_two`, `lean/UsedUp.lean`). This proves, for one marker and long neighbours, what the finite graph above
shows by computation.

```sh
holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/lean/check_far_d.sh    # about 9 minutes
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/gatewise.py --check 60 D
```

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/lean/check.sh
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/events.py 2e10      # about 3 min
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/rules.py --check    # every rule against the machine, n = 0..6
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/coverage.py 1e8     # share of the run made of rule copies, 25 s
python3 holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/py/coverage.py 3e7 D   # the same for the partner's run
cd holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- && python3 py/turns.py --inc c && gcc -O2 -o /tmp/turns c/turns.c
/tmp/turns 100000000 A      # the 22 turns, 1 s; 200000000000 takes 20 min.  D instead of A: the partner's run
python3 py/tick.py > lean/Tick.lean     # the 13 tick, gate and bar rules (then lean/check.sh)
python3 py/blocksim.py --check 5e6      # block simulator against a direct run after every move, 12 s
python3 py/nestsim.py --selftest 6000   # the two jumps on random small tapes against a direct run, 9 s
python3 py/nestsim.py --check 200       # with and without jumps: same tape and step count after each jump
python3 py/nestsim.py 3000000           # 3 million moves from blank tape: about 10^45 steps, 80 s
cc -O2 -o /tmp/fcen c/fcen.c && /tmp/fcen 3000000000 | sort   # every visit to state F, 15 s
```

## Further work

More than a day. The next steps:

- The 15 rules and 22 turns replay the run to 2·10¹¹ steps. A closed set of tapes in words and counted blocks was
  tried and does not close (section above). Next: compose one round trip as a map on the block list, and find what
  starts a new level; a closed set needs both.
- Find a finer sampling (the right-end B-events look regular) and the exact rule for one sweep, with the tail.
- Understand when a level freezes and a new word starts (0100, then 0010, then 0001, and now perhaps a fourth level),
  and how halting (F1 read) could happen.

## Third pass

The macro simulator `c/msim.c` (a copy of the one in holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, in
`../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/`; blocks of 4 cells; checked against the direct simulator at 10⁹ steps by `check_msim.py check`) runs
10¹⁸ steps from blank tape without a halt: `python3 ../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/py/check_msim.py run 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- 1e18` (2 to 5 minutes).
The frozen prefix is still there at 10¹⁵ steps (`… (0100)^633-type block, then a block of 40,231 copies`): the block
that was growing in the first analysis (n = 40,230 at 1.9·10¹⁰ steps) froze at 40,231 and a new level grows behind
it, as the tail `(10)^2 (0010)^7` suggested. So the levels so far froze at 189, 633 and 40,231 copies. The community
tracker describes the machine as "a recursive counter: the last block grows 7/5 per sweep; a halt needs a small
cluster of blocks fed a wrong carry" (rules simulated there to 2·10³² steps); 7/5 is the 1.40 measured here.

No pushdown certificate with a small DFA exists: the reduction of `bb6-1RB0LF_1RC0LB/c/pds.c` (one side of the tape
exact, the other a DFA, post* saturation) reaches a halt for every DFA with at most 6 states, on either side
(`TM=1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- ./pds 6 L`, then `R`; 1.5 minutes each).

## Family screen (F09, 13 November 2026)

The 22 machines of family F09 were screened in one way, to decide which family each belongs to. `screen/screen.py`
runs the machine from blank tape for 2·10^10 steps and, at the first new leftmost and rightmost cell after each
threshold 10^6·4^k, compresses the tape twice: repeats of a word of at most 40 cells (level 1), then repeats of
groups of such tokens (level 2). A bounded description keeps the number of level-2 tokens bounded while the tape
grows. The long runs use the macro simulator `holdouts/1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/msim.c`, sampled at one record per leading digit of the step count.
Everything in this section is observed in one run; none of it is proved.

| record | step | visited cells | cells in no repeat | repeats | level-2 tokens | largest repeat / tape |
|---|---|---|---|---|---|---|
| right | 256,019,877 | 18,250 | 11 | 6 | 14 | 0.71 |
| left | 377,565,301 | 23,466 | 5 | 5 | 10 | 0.86 |
| right | 1,024,198,203 | 35,580 | 7 | 7 | 14 | 0.60 |
| left | 1,351,970,933 | 44,170 | 8 | 4 | 12 | 0.93 |
| right | 4,096,317,183 | 69,916 | 7 | 7 | 14 | 0.53 |
| left | 5,068,405,965 | 84,747 | 5 | 4 | 9 | 0.96 |
| right | 16,384,192,613 | 138,502 | 11 | 6 | 14 | 0.51 |
| left | 19,312,182,341 | 164,261 | 7 | 5 | 12 | 0.98 |

**Proposed family: F01, periodic blocks driven by a bounded engine** (frozen blocks, one growing block and a short tail).

The description is the smallest of the family: 9 to 14 level-2 tokens at every record from 3.8·10^8 to 1.9·10^10 steps. At the left-end records the tape is `(0010)^190 (01)^3 (0001)^633 001 (0100)^n` and a tail of at most 40 cells (n = 5,040, 10,216, 20,361, 40,231).

The macro simulator (blocks of 4 cells) at its last left-end record before 1.45·10^18 steps shows eleven blocks: 189, 633, 40,231, 8,119, 92,808, 5,890,878, 1,188,870, 19,851,057, 48,010,873, 11,795,335 and 284,041,139 copies. So a level ends with its block frozen and a new block started.

Within a level this is the F01 shape: one growing periodic block, a short tail, and frozen blocks that the sweeps cross. The list of frozen blocks is not bounded, so a closed set has to treat the frozen part as an arbitrary list; whether the sweeps allow that is the first thing to check.

Next step: The cheap test of F01: run the growing block symbolically, n = r + m·x with the tail from the finite set seen, and ask whether a class halts or freezes; the levels would then be a map on (tail, n mod m).

## The list of blocks up to 1.45·10^18 steps (F09, 13 November 2026)

The list of blocks, followed further with `c/msim_turns.c` and `py/phases.py` of `holdouts/1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA---`
(left turns grouped by the long runs on the tape; `py/laps_1e16.txt` has the 144 groups up to 1.3·10^16 steps in which the
head turns at the left end with every long run on its right) and with two samples of the macro simulator at 5.8·10^17 and
1.45·10^18 steps. Everything here is observed in one run; none of it is proved.

Blocks in the order in which they stopped growing (copies of a four-cell word; the word of a block rotates as the head passes):

| copies when it stopped growing | about step | later |
|---|---|---|
| 189 | 432,110 | exact so far |
| 633 | 9.1·10^6 | exact so far |
| 40,231 | 1.9·10^10 | exact so far |
| 8,119 | 3.4·10^10 | exact so far |
| 92,784 | 2.5·10^11 | 92,784 at 3.7·10^11, 92,799 at 9.3·10^15, 92,808 at 1.45·10^18 |
| 5,890,876 | 4.2·10^14 | 5,890,876 to 5,890,878, back and forth |
| 1,188,875 | 1.1·10^15 | 1,188,875 at 1.1·10^15, 1,188,870 at 1.45·10^18 |
| 19,851,057 | 8.5·10^15 | 19,851,057 or 19,851,058 |
| 48,010,873 | before 5.8·10^17 | same at both samples |
| 11,795,336 | before 5.8·10^17 | 11,795,335 at 1.45·10^18 |

Two things are new compared with the sections above. First, the blocks that stopped growing are not all frozen: the fifth one
gains one copy every second lap, and the seventh loses copies slowly. So the earlier blocks are not constants of the run, and a
proof cannot treat them as fixed parameters. Second, the sizes at which blocks stop growing have no visible order (40,231, then
8,119, then 92,784, then 5,890,876, then 1,188,875): a block grows by a factor of at least 7/5 per lap for 1 to about 15 laps
and then stops. What makes it stop is not known; if it is a remainder of the block length, as the factor 7/5 suggests, the
machine is a Collatz-like counter with one more digit per level.

Reproduce the lap table (stopped by hand at 1.3·10^16 steps after 30 minutes):

    D=holdouts/1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA---; gcc -O2 -o msim_turns $D/c/msim_turns.c
    ./msim_turns 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- 4 1.3e16 - 1 t | grep "[A-F]> " | python3 $D/py/phases.py /dev/stdin 200 20 | grep -E "^[0-9]+ x[0-9]+ [A-F]> \|"

## Pages

- [`pages/holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/explainer.html`](../../pages/holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/explainer.html)
- [`pages/holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/proof-status.html`](../../pages/holdouts/1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`](../1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/README.md): rename A→B, B→C, C→E, D→A, E→F, F→D and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
