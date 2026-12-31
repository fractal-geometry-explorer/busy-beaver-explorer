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
**2.7·10^39 steps** (about 40 minutes), and after a faster search for the failing symbol (7 December, evening) to **2.7·10^88 steps**, by the night of 7 December to **2.8·10^114 steps** (tape 4382 cells at 1.96·10^114), by the morning of 8 December to **1.2·10^131 steps** (tape 5682 cells), and to **5.4·10^152 steps**, where one event needed more than the machine's memory in Python. From that checkpoint the C++ port `tools/py/chain2/chain2x.cpp` (same algorithm, checked to give the same events as the Python engine from a cold start to 1.47·10^25 steps, and the same events with and without guessed right-side answers from 5.4·10^152) continued to **3.2·10^163 steps** by 9 December, where the run stalled: after the restructure at 3.258·10^163 the engine kept choosing its pivot from 20,000-step samples and picked the old zone at -5346, while a direct simulation of 4·10^9 steps from that state shows the head spending about 95% of its time near -5940; with the new active zone buried about 300 blocks deep in the left side nothing could be reused. With the pivot chosen from 2·10^6-step samples (and node cleanup, a cap on the work per event that sends a wrong pivot back to the chooser) the run continued on 9 and 10 December to **1.1·10^204 steps**, through a further restructure at **2.467·10^201** steps, and on 11 December (right-chain cap raised, stale right-side answers relearned by plain simulation of the right blocks, `--rhofix`) through restructures at **1.874·10^295** and **4.196·10^377** to **2.1848·10^525 steps** (9,339 events, tape cells -19269..58). There the engine stalled because of a hash collision (see *The stall at 2.18·10^525 was an engine bug* below). With that fixed, it went on to a right-end visit and restructure at **3.27966·10^525** steps.
The restructures (the right side rebuilt, z back to 1, the pivot moved left) it found after 10^11: at about
**2,119,016,897,522**, **2,948,226,508,301,309**, **5.354·10^23**, **7.508·10^31** and **5.912·10^38**, **3.983·10^47**, **6.717·10^67**, **2.796·10^88**, **5.539·10^122**, **3.258·10^163** **2.467·10^201**, **1.874·10^295**, **4.196·10^377** and **3.280·10^525** steps (the epochs from 5.9·10^38, from
3.98·10^47 and from 3.258·10^163 alternate between two pivots). The tape at the restructures from step 40,000 on is 112, 144, 180, 222, 288, 364, 464,
590, 804, 1094, 1428, 1868, 2498, 3332, 4470, 6018 and about 7900 cells long, growing by a factor of about 1.3 per epoch, while the epochs themselves grow
irregularly (log10 of the restructure steps: 4.6, 5.2, 5.6, 6.3, 8.6, 10.9, 12.3, 15.5, 23.7, 31.9, 38.8, 47.6, 67.8, 88.4, 122.7, 163.5, 201.4). The pivot moves left by 1.2 to 1.5 times as much each epoch
(-745, -1014, -1229, -1650, -2427, -3258, -4233, then -5942 (the engine first alternated with -5346), then -7853, cells from the start).

## The right end: what a halt would need (24 December 2026)

Lean proves that a halt can only happen at the right edge. `py/rightend.py` and `c/visits.c` say what happens there.

**The sweep rule.** Right of the shuttle the tape is a list of runs of 1s separated by single 0s. The head enters
in state B and walks right in the cycle B, D, E (writing 1, 0, 1), so what happens at the 0 after a run depends only
on the run's effective length e modulo 3:

| e mod 3 | at the 0 after the run | next run starts with |
|---|---|---|
| 0 | B reads it: the sweep turns back (this run absorbs the carry) | |
| 1 | D reads it: the sweep goes on (a "d crossing") | its full length |
| 2 | E reads it, F the next cell (an "e crossing"): goes on if that cell is 1, **halts if it is 0** | its length minus 2; for `1 0 1^k` the effective length is k + 1 |

At the last run the next cell is blank. So a sweep that gets that far ends with B on the blank (e = 0, the tape grows
by one cell), with D on the blank (e = 1, the tape grows by two cells), or with a halt (e = 2). **The machine halts
exactly when a sweep reaches the last run with effective length 2 modulo 3.** `python3 py/rightend.py rule` checks
the table by simulation for all run lengths up to 40 (5,148 sweeps, no mismatch).

**The visits.** In the first 8*10^10 steps the head reaches a new cell at the right 27 times, in 20 sweeps
(`c/visits.c`, 4 minutes): at steps 1, 8, 25, 61, 132, 225, 405, 584, 1,729, 3,281, 7,480, 13,774, 50,265, 148,981,
370,426, 899,127, 1,992,605, 442,705,410, 24,314,756,257 and 75,515,152,629. Thirteen end in B and seven in D (the
tape then grows by two cells). The visit at 24,314,756,257 is not among the restructures listed above
(that list counts falls of z at the left end), so right-end visits and falls of z are not the same events.

The last runs before the final sweep and the crossings, for the nine visits from step 13,774:

| step | tape end before the sweep | last crossing | effective last run | ends in | tape end after the return sweep |
|---|---|---|---|---|---|
| 13,774 | `1 0 1^14` | e | 12 | B | `1^5 0 1^6` |
| 50,265 | `1^10 0 1^6` | e | 4 | D | `1 0 1^8` |
| 148,981 | `1^10 0 1^8` | e | 6 | B | `1^3 0 1^3 0 1^6` |
| 370,426 | `1^3 0 1 0 1^14` | e, over `1 0` | 15 | B | `1^9 0 1^5 0 1^6` |
| 899,127 | `1^8 0 1^5 0 1^6` | d then e | 4 | D | `1^7 0 1 0 1^8` |
| 1,992,605 | `1^12 0 1 0 1^8` | e, over `1 0` | 9 | B | `1^9 0 1^5 0 1^6` |
| 442,705,410 | `1^17 0 1^6` | d | 6 | B | `1^7 0 1^6` |
| 24,314,756,257 | `1^18 0 1^6` | e | 4 | D | `1 0 1^8` |
| 75,515,152,629 | `1^18 0 1^8` | e | 6 | B | `1^3 0 1^3 0 1^6` |

The last run is 6 cells long except after a visit that ended in D, when it is 8. A last run of 6 is safe whatever
the crossing (6 or 4). A last run of 8 is safe only after an e crossing: after a d crossing its effective length
is 8 and the machine halts. In the run it has always been reached by an e crossing.

**That safety is not local.** Feed a right side alone (B entering at its left edge again and again, which is all the
left side ever does to it) until its first visit to the blank end. The real resting right sides, cut down to their
last 13 to 16 runs, give the visit the machine really makes next (D, B, B, B, D for the tapes at steps 20,000,
100,000, 1,500,000, 3,000,000 and 10^9). But put the top `1 0 1^8` of one moment on the lower runs of another and
the result can be a halt: `1 0 1 0 1^5 0 1^5 0 1^13 0 1^5 0 1^5 0 1^5 0 1^15 0 1^5 0 1^3 0 1^3 0 1 0 1^8` halts at
its 152nd entry (`python3 py/rightend.py graft`). In random lower contexts under that top, about a tenth of those
that contain a run of length 3 or 9 halt, and none of those built only from runs of 1, 5 and 7. So the right end
is not protected by its last few runs. What keeps a d crossing away from a last run of 8 is a relation between that
top and the runs below it, which the return sweep of a D visit creates together. In the real tapes the run in front
of `1 0 1^8` has length 5, 7, 11 or 13, never a multiple of 3.

**Where this leaves the question.** A proof that the machine never halts needs a grammar of the right-side words
that is closed under the sweeps and under the rebuild at a visit, and that excludes a d crossing into a last run
of 8. A halt needs one visit where that relation fails. Neither is found. The timing of the visits follows no
Fibonacci law: a visit comes when the right counter overflows, and its length is set by what the left counter held at
the previous rebuild.

## The right end is a conveyor: the next 9,172 visits are decided, and none halts (24 December 2026)

**Resting words.** After a visit to the right end the return sweep leaves the right side, read as run lengths of
1s, in a resting form: runs of 5, runs of 9 and pairs `3 3`, never two of the last two kinds next to each other,
then a short top ending in a run of 6. (The runs that the left counter adds at each rebuild arrive at the far left
of the right side in raw form, with runs of 1, 7, 11, 13, 17, ...; the next return sweep brings them to resting
form.) At the rebuild at 3.622*10^4095 steps the last 5,746 runs are in resting form
(`data/right_word_3.6e4095.txt`): 4,290 runs of 5, 567 pairs, 286 runs of 9, and seven markers (six `3 3 3 1 3`,
one `3 1 3 3 1 3`).

**The top eats the word.** The left side only ever enters the right side at its left edge in state B, so the right
side can be run alone (`c/stepb.c`). Run that way, a visit that ends in B leaves the resting word below the top
unchanged and removes 0, 1 or 2 runs at its upper end. The commonest steps, from a top of 6:

| runs just below the top | visits | runs eaten | new top |
|---|---|---|---|
| `5` | D, then B | 1 | `6` |
| `3 3` | B | 2 | `6` |
| `9` (with the 5 below it) | B | 2 | `7 6` |
| top `7 6` on `5` | D, then B | 1 | `3 3 6` |
| top `7 6` on `3 3` | B | 2 | `7 6` |
| top `3 3 6` | B | 0 | `6` |

So the word already on the tape decides the visits to come, one token per visit or pair of visits, until it is used
up. `py/conveyor.py` walks down a word this way: at each step it runs the window of the 14 runs below the top (more
when the match fails) alone until the next visit that ends in B.

**Checked against the deep run** (`python3 py/conveyor.py validate`). From the resting right end after the visit
near 2.119*10^12 steps the walk reproduces the top of the real tape at all eight later cuts up to 5.539*10^122
(after 2, 4, 6, 7, 9, 11, 13 and 14 visits). From the tape at 5.43*10^152 it reaches the real top at 3.622*10^4095
after 19 visits, 12 of them ending in B: the 12 rebuilds the deep run lists between those times are the visits that
end in B, and the 7 visits that end in D were not listed. The model also gives the first eight sweeps after step
20,000 (D B B D B B D B).

**The pass** (`python3 py/conveyor.py pass`, 5 seconds). Walking down the 5,746 resting runs on the tape at
3.622*10^4095 steps gives **9,172 more visits, 5,153 ending in B and 4,019 in D, and no halt**. The same visits
come out with a window of 17 runs. The top takes 19 different forms on the way (`6` 4,377 times, `7 6` 344,
`3 3 6` 289, the rest 35 times or fewer). The next visit, the eleventh of the current engine run and expected near
10^5500 steps, ends in D. The deep run's visits that end in B came at exponents growing by a factor of about 1.34
each (163, 201, 295, 377, 525, 694, 946, 1235, 1699, 2286, 3033, 4095); if that goes on, 5,153 of them carry the
run beyond 10^(10^600) steps. That figure is an extrapolation; the visit count is not.

**All short words** (`python3 py/conveyor.py words 16`, about a minute). For every word of 16 tokens over runs of
5, runs of 9 and pairs `3 3`, with no two tokens other than 5 adjacent and no `9 5 9` (26,105 words, on top of
sixteen 5s), the walk gives 660,224 visits and no halt, and the top takes only 19 forms. So within that language
the top is a small finite machine that never reaches the halting shape.

**What this rests on, and what is still missing.** The pass rests on plain simulation of windows of the right
side and on the conveyor picture (a visit changes the resting word only at its top), which is checked against the
deep run above and by the agreement of two window sizes, but is not proved. A proof that the machine never halts
would need three things: the conveyor lemma, the finite top machine closed over a language of resting words (the
scan above is the evidence for it), and a proof that the return sweep always turns the left counter's raw runs into
words of that language. The third is the open part: it is where the left Fibonacci counter enters. The markers
`3 3 3 1 3` in the real word are outside the scanned language; the pass handles the seven that are there.

## Why the conveyor works: the tape is a chain of small machines (24 December 2026, later)

Between two rebuilds, cut the tape at the start of every run of 1s. In the real run (`py/blocks.py protocol`: the 9
whole epochs in the first 2.1·10^6 steps) the head never crosses such a cut leftward in any state but C, until the
visit to the blank end that ends in B. So the part of the tape left of a cut does only one thing to the part right
of it: it sends the head across, again and again, in some state. Call the sequence of those states the **stream** at
the cut. A block (a run and the 0 after it) turns the stream on its left into the stream on its right, and how it
does that is a finite computation on the cells of the block alone, exact, with no model in it.

**A run of 5 is a binary digit** (`lean/Conveyor.lean`, kernel only, for every tape on the left and right).
`1 1 1 1 1 0` is the digit 0 and `1 1 1 1 1 1` the digit 1. An arrival in D sets a clear digit and goes back in C; it
runs through a set digit and goes on in D; coming back in C it clears the digits it ran through. So k runs of 5 hold a
number in binary and each arrival adds 1 (`tick`, for every k and every value). This is the binary counter of the
decoding of 7 December, now a theorem.

**One turn of the conveyor, proved for a word of fives of any length** (`first_visit`, `second_visit`). With the top
run of 6 and blank tape after k digits: when all digits are set the head visits the blank end, the visit ends in D,
the top becomes a run of 8 and all digits are cleared; when they are all set again the visit ends in B, the head
comes back in A and leaves `1 1 0`, the same k clear digits and a top run of 6. That is the word it started from,
three cells further right. No step halts. This is the rule "top 6 on a 5" of the section above, for every k and with
nothing assumed about the tape on the left.

**Why the resting word is closed: only five streams** (`py/blocks.py streams`, exact). Feed a block of odd run
length 3 or more with one of the streams D D D .., B B B .., B E E E .., F D F D .., F D D F D D ..: what it sends on
is again one of these five. The table (stream on the left, run length, stream on the right) is a five-state
automaton; it was computed for every odd run from 3 to 43 and repeats with period 6 from run 7 on:

| run | D.. | B.. | BE.. | FD.. | FDD.. |
|---|---|---|---|---|---|
| 3 | BE.. | D.. | B.. | BE.. | BE.. |
| 5 | D.. | FD.. | FDD.. | D.. | D.. |
| 7, 13, 19, ... | FD.. | BE.. | BE.. | FD.. | FD.. |
| 9, 15, 21, ... | BE.. | D.. | D.. | BE.. | BE.. |
| 11, 17, 23, ... | D.. | FD.. | FD.. | D.. | D.. |

In the real run all 46 blocks that had one of the five streams on their left had the stream on their right that the
table gives. So what reaches the top of a word of odd runs of 3 or more is decided by a five-state automaton reading the
word, however long the word is: this is why running a window of the last runs alone gave the right answer.

**Runs of 1 are the left counter.** A run of 1 turns D.. into FD.. and B.. into BE.., but under the other three
streams it leaves the five: fed from D.., a row of runs of 1 gives FD.., DFD.., FDDFD.., DFDFDDFD..: the periods are
Fibonacci words (lengths 2, 3, 5, 8, 13, 21, 34). The `(1 0)^z` at the left end is z such blocks, and each overflow
adds one. A block that counts only the D arrivals (a run of 5, 11, 17, ...) turns such a word back into D D D ...

**The real resting word** (`py/blocks.py word`). Along the 5,746 runs below the top at 3.6·10^4095 steps (they
include eight runs of 1, in the seven markers) the stream is one of the five at all but 3 run starts, whichever of
the five is put on the left of the word; the three are inside one marker (`3 1 3 3 1 3`) and the five are back two
runs later. The stream that reaches the top is D D D .. in every case.

**What a rebuild does to the material the counter adds** (observed in the real run to 4.4·10^8 steps, not decoded).
The cells the left counter occupied become runs that include runs of 1 and 7 (for instance `5 7 1 1 1 1 15` at step
149,177). Later rebuilds rewrite them keeping the number of cells (`3 5 1 3 5 5 9` one rebuild later, 38 cells both
times), and after two or three rebuilds they are runs of 5 and 9 only. The seven markers with a run of 1 in the deep
resting word (`3 3 3 1 3` six times, `3 1 3 3 1 3` once) show that not every run of 1 goes away.

**What is still missing for a proof that it never halts.**
1. The Lean theorem covers fives. The same for the other blocks (runs of 3 and 9 under each of their streams, 15
   cases) and for the 19 forms of the top is the same kind of proof, not yet written.
2. The rewriting at a rebuild for blocks other than a set digit: it must be shown that what the left counter
   leaves becomes, within a bounded number of rebuilds, a word of runs of 5 and 9, pairs `3 3` and the two markers,
   and that the top (which eats at most 2 runs per rebuild) never reaches material that is not yet of that kind.
3. The left end: that each overflow adds one `1 0` block and nothing else.

## The rebuild computed exactly, and what it shows (24 December 2026, evening)

**A last run of 6 is safe under all five streams** (exact, five cases; the table is in `py/rebuild.py`'s top
loop). Under D.. the last run of 6 gives a visit ending in D, then one ending in B; under B.. and BE.. one visit
ending in B; under FD.. and FDD.. the F arrivals do nothing and the D arrivals act as under D... No case halts. A
last run of 4, 7 or 10 under D.., or of 2, 5 or 8 under B.., would halt. So the 19 forms of the top are not needed:
a top such as `7 6` is the block 7 and the last run 6. **Between two rebuilds no word of odd runs of 3 or more that
ends in a run of 6 can halt**, whichever of the five streams enters it and however long it is (this follows from the
five-stream table and these five cases; both are exact computations, neither is in Lean yet).

**The rebuild itself, computed without running the epoch** (`py/rebuild.py`). Each block's behaviour is
eventually periodic, so the cells of every block at the moment of the visit that ends in B follow from big-integer
arithmetic, right to left; the return of the head in A is then run on those cells directly. This gives the word
after the rebuild exactly, in time linear in the word instead of 2^(its length). Checks: on 300 random words of up to
10 runs it equals the plain simulation `c/stepb.c` in all 291 comparable cases (in the other 9 two visits fall
within one arrival, which stepb.c does not separate). Started from the right part of the real tape at step 370,694
it gives the right parts of the real tapes at steps 1,993,257 and 442,705,820
(`python3 py/rebuild.py iterate 13,7,1,1,7,5,3,5,1,3,5,5,9,5,5,5,3,3,5,5,5,5,5,9,5,6`).

**What it shows.**
* The resting word is not fixed: with fives on its left a word drains. `5 5 9 5 5 3 3 5 6` becomes
  `5 5 5 5 9 5 5 3 3 6`, then `5 5 5 5 5 5 9 5 5 6`, and after two more rebuilds only fives. The top eats, fives come
  in on the left, and the tokens between stay as they are: that is the conveyor.
* Random words of odd runs from 3 to 17 ending in 6 (2,000 words of up to 30 runs, 26,844 rebuilds,
  `py/rebuild.py closure`): no halt, the last run is 6 after every rebuild, and all drain to fives (at most 57
  rebuilds).
* A rebuild of such a word can make runs of 1, but in 3,000 more words (every rebuild until drained) a run of 1
  only ever appeared between two runs of 3 (`3 1 3`, as in the two markers of the deep word).
* Runs of 1 elsewhere are where a halt can come from: of 2,000 random words with runs of 1 allowed anywhere, 55
  halted at some rebuild, and `5 5 5 3 1 3 6` halts at its first visit. So `3 1 3` is not safe in every place: what
  matters is the stream that reaches it.

**What is left**, sharper than before: (1) describe the set of words reached from words without runs of 1, and
prove it closed under the rebuild with no halt (the rebuild is now a finite computation per block, so this is a
finite check once the set is guessed); (2) show that the left counter's material enters that set: the calculator
does not yet contain the left end, where the `1 0` blocks are made; (3) the Lean proofs for runs of 3 and 9.

## The whole machine, epoch by epoch, computed exactly: 39 rebuilds and no halt (24 December 2026, night)

**The left end is a counter of strings.** Run alone (everything left of the first run of W, with the head handed
back in C each time) its cells after the n-th time it sends the head on are the n-th string of 1s and 0s that
starts with 1 and has no two 0s in a row (10, 11, 101, 110, 111, 1010, ...: shortest first, then dictionary order),
written with `1 1` for 1 and `0 0` for 0. It sends F if the string ends in 0 and D if it ends in 1 (checked for
the first 60; this is the lazy Fibonacci counter of 7 December seen whole). Every run of odd length 3 or more does
nothing on an arrival in F (computed from the block cells for runs 3 to 25, in every state reachable under D and F arrivals), so W behaves as under D D D .. and only the number
of D arrivals matters: if W used m of them, the left end stands at the m-th string (counting from "1") followed
by 1.

**So one epoch is a direct computation** (`py/rebuild.py`, function `epoch`): the right side as before, the left
end from m, then the return of the head run on the cells. It takes the tape `0 1 0 W` to the next such tape in time
about linear in the tape.

* `rebuild.py real`: from the tape of step 40 it gives the W of the plain run at all the rebuilds compared (steps
  105 to 370,694, eight in a row), and the next two equal the tapes of steps 1,993,257 and 442,705,820.
* `rebuild.py deep 32`: at epoch 32 the word (29,557 runs, 153,113 cells) ends in exactly the 5,747 runs of the tape
  of the deep run at 3.6·10^4095 steps (`data/right_word_3.6e4095.txt`). The deep run needed days for this; the
  calculator 6 seconds.
* `rebuild.py deep 39` (nine minutes): **39 epochs, no halt**, the last run is 6 after every rebuild from the fourth
  on. Epoch 39 has 235,136 runs in 1,221,129 cells. That is 7 rebuilds past 3.6·10^4095; by the growth of the
  exponents (about 1.34 per rebuild) it is near 10^30000 steps. The step counts themselves are not computed.

**The runs of 1.** The material the left end leaves is full of runs of 1 (and 7, 11, 13, ... up to 49 seen). Later
rebuilds turn it into runs of 3, 5 and 9 with a few `3 1 3` left in it (9 in the 1,916 clean runs at the top of
epoch 26, in more shapes than the two markers named above). The top passes over them: at epochs 21 and 25 the last
run of 1 is 4 runs below the top, and from epoch 26 to 39 it is 375 to 390 runs below and coming closer by one or
two runs per rebuild. The clean part grows by about 1.3 per rebuild (1,916 of 5,023 runs at epoch 26), the top eats
at most two runs per rebuild.

**What a proof still needs**: a description of the words this produces (which `3 1 3` survive, under which stream)
closed under the epoch map, which is now a finite computation per block plus the string counter; and the pieces of
it in Lean.

## Toward a closed description of the words (24 December 2026, late)

**The word in generations.** Compare the tape after one rebuild with the tape after the next, cell by cell from
the right end: about a third of the old word (its right part) is carried over unchanged, 6 or 8 cells further from
the end; the rest is rewritten. Sorted by age (the rebuild at which the cells were added), the word after epoch 28
(9,040 runs) is:

| age in rebuilds | runs | run lengths | streams at the run starts |
|---|---|---|---|
| 0 (just left by the counter) | 2,630 | 1 (1,636 of them), 5, 9, 13, 17, 21, ...: almost all of the form 4k+1 | 101 different, Fibonacci words of many orders |
| 1 | 1,869 | 1, 3, 5, 7, 9 and a few longer | 30 |
| 2 | 1,185 | 3, 5, 9, with 28 runs of 1 and 7 of 7 | 12 |
| 3 and more | 2,310 | 3, 5, 9 and seven runs of 1, each as `3 1 3` | the five, and twice B(D), (E) at a `3 1 3` |

So the counter's material is clean after three rebuilds, and the top, which eats at most two runs per rebuild,
works in material that is dozens of rebuilds old.

**In the old part the rebuild is a finite-state rule.** For 13,541 words without raw material (random odd runs
and everything they turn into, with fives on the left) the state of a block at the visit that ends in B (which of
its waiting shapes it is in) was decided by its run, its stream, the next run and the next block's state in 309 of
313 cases met, with only seven streams occurring. In the four others (a run of 5 or 11 under BE.. before a run of 7 or 13) there are two
possibilities. In the material of age 0 this fails: there the state depends on remainders of the huge counts.

**Random strings in the left counter give no halt** (`py/rebuild.py randleft`; first headed "a halt does not depend on
what the left counter holds", which is false in general, see "New material, and why the counter's value matters"). From the real tape after
epoch 10, put at every rebuild a random string with no two 0s in a row into the left end in place of the true count
(of the true length in 450 trials, of a random length up to twice that in 400): in 850 trials and 9,450 epochs no halt, and the last run was 6 after every rebuild. This was
read as a reason to look for a set of words closed under the rebuild for every string the left end may hold. From an
early tape there is none: some strings do halt.

## The clean part of the word is closed, and 52 epochs without a halt (24 December 2026, evening)

**Further, in C++** (`c/epoch.cpp`, GMP). The same epoch map as `py/rebuild.py`, with the same word at epoch 42 as the
Python calculator (571,299 runs; 5 seconds instead of 32 minutes). It went on to **epoch 52: 11,080,151 runs, 57,604,265 cells, no
halt**, last run 6 after every rebuild from the fourth on.

**A closed description of the clean part** (`py/clean_closure.py`). Take a set of windows of three consecutive runs,
and all words of any length whose windows are all in it, ending in the last run and blank tape, entered on the left
by any of the five streams. Starting from the windows of the real clean word (5,747 runs at 3.6·10^4095 steps) and
adding every window a rebuild can produce, the set stops growing at **69 windows** (265 windows of five runs). So:

* no word of this language halts before or at its rebuild, whatever its length;
* its rebuilt word is again in the language, apart from the runs at its left end;
* the last run is 6 and the stream that reaches it is one of the five, every time.

All large counts are covered at once: how often a block has sent the head on is kept exactly up to 6 and beyond that
only as a place in the period of its stream. Forgetting the small counts too makes words halt, so the first few
arrivals at the top matter. This is an exact Python computation, not a kernel proof. Separate check: 2,000 random
words of the language rebuilt by `py/rebuild.py` (which keeps every count) all stayed in it
(`clean_closure.py check`).

**What it does not cover: the raw material.** The length of the clean part is not a worry: a rebuild never removes
cells, so if everything older than g rebuilds is clean, the clean part is at least as long as the whole word was g
rebuilds ago. The missing statement is that material does become clean
(not true for every counter string, see the next section). Measured with five-run windows: of the
12,380 runs of age 4 at epoch 38 none is outside the set, and at epoch 35 two of 5,002; nothing of age 5 or more was
outside at epochs 35, 37 and 38. With random strings in the left counter at every rebuild (three-run windows, two
samples of 2,574 and 1,143 epochs), the share outside is 95%, 24%, 3%, 0.2%, 0.01% at ages 0 to 4, and none of
about 144,000 windows of age 5 to 8. The share falls by a growing factor with age, which does not show that a fixed number of rebuilds is always enough.

**Larger closed sets.** The set need not start from perfectly clean words. Started from everything 3 or more rebuilds
old in the real words of epochs 20 to 30, with windows of four runs, it closes at 167 windows, again without a halt
(`clean_closure.py age 4 3 30`). At epoch 31 it leaves out 6 of 8,129 windows of age 3 or more, at epoch 32 one of
10,928, and none of age 4 or more. Starts from ages 1 and 2 ran out of time or memory, so nothing
is known there.

**A simpler place to cut an epoch** (`py/new_cut.py`). Cut at the moment the head, coming back after the rebuild, first
reaches the blank tape on the left (in state A, the tape is `0 V`), instead of at the later tape `0 1 0 W`. From there
the left end sends the head on in state B every time, and its cells are the strings of the counter that end in 1
(first 3,000 sendings simulated). The epoch map on V under the stream B B B .. gave the next V exactly for V1 to V8,
and the first nine V are on the machine's own tape in a plain simulation.

## New material, and why the counter's value matters (24 December 2026, night)

All of this is in `py/raw_material.py` (commands `rule`, `classes`, `halts`), exact Python computation.

**What the counter leaves.** At the cut `0 V` of `py/new_cut.py` the left end holds a string of digits with no two 0s
in a row. Cut it between adjacent 1s: a piece with z zeros becomes a run of **4z + 1**, so `1 1 0 1 0 1 1` leaves 1 9 1.
Every string of up to 20 digits (17,710) follows this. So new material can be any sequence of runs 1, 5, 9, 13, ..

**Streams over arbitrary odd runs.** Let X be all streams made of D and F with infinitely many D, periodic or not.

* A run of 1 sends D on as FD and F as D, so it turns X into X. This is where the endless family of Fibonacci streams
  comes from.
* A run of 3 or more does nothing on F, in every cell state it can reach (runs 3 to 43). To it all of X is D D D ..,
  so one such run ends the whole family.
* The three classes B.., BE.. and X go into each other under every odd run up to 43, with **one exception**: BE.. into
  a run of 1 gives BD.. . Then a run of 3 or 5 gives E.. or FDB(D), and streams outside the three classes can go on
  from there. A last run of 6 halts under those two.

**A halt can depend on the counter.** From the machine's own V4 = `1 3 3 3 9 5 6`, two of the 6,764 strings of up to 18
digits lead to a halt, for example `11101111111111011`. The tape it leaves,
`0 V` with V = `1 1 5 1 1 1 1 1 1 1 1 5 3 5 5 3 3 5 5 6`, halts at step 3,441 in a plain simulation. The machine itself had
another string there and went on. So a proof that allows every string at every rebuild cannot start at V4.

**From later tapes these searches found none** (a better one did from V6, see "New material is no shield for every
counter string"). Random strings of 6 to 25 digits, four epochs in a row (the last tape
is not run on): 49 halts in 312,990 epochs from V4, none in 1,140,412 from V6, V8, .., V16. A directed search over up to 14 epochs, which
keeps the strings whose streams outside the three classes come closest to the right end, found none in 1,333,000 epochs from V6, V8
and V11. This is evidence, not a proof. A row of 1s on its own, with the count chosen freely, can also come back
as a row of 1s at every rebuild. That was seen on the row alone, not on a whole tape, where the count comes from the
right side; on whole tapes a directed search kept material outside the closed set for at most 4 rebuilds (next section).

**What a proof would need instead.** Not that all new material becomes clean, but that its bad streams never cross the
clean part. That part gets longer (a rebuild never removes cells), but a row of 5s
passes DFDB(D) on unchanged, so its length alone is not an argument.

## Can a dangerous stream cross the old part? (24 December 2026, late night)

`py/crossing.py` (commands `real`, `attack`, `strings`). A stream outside the three classes of `py/raw_material.py` is
called odd here. The two short-lived ones inside a clean `1 3 3` are not counted. All of this is measured, not proved.

**On the machine's own tapes odd streams stay in new material.** Runs reached by one, by age in rebuilds:

| epoch | age 0 | 1 | 2 | 3 | 4 | 5 and more |
|---|---|---|---|---|---|---|
| 28 | 352 of 2,630 | 114 of 1,869 | 20 of 1,185 | 0 of 864 | 1 of 616 | 0 |
| 34 | 2,542 of 16,058 | 729 of 10,677 | 117 of 7,041 | 12 of 5,050 | 0 of 3,772 | 0 |
| 38 | 7,916 of 52,529 | 2,292 of 34,923 | 362 of 23,283 | 26 of 16,597 | 4 of 12,380 | 0 |

None of the nine epochs 30 to 38 has one at age 5 or more.

**The old part lets nothing through in one rebuild.** Take the part of age 5 or more and let each of 75 odd streams
(those met behind 6,000 random words of odd runs) enter at every place. The longest-lived lasts 37 runs at epoch 28 (old
part 1,876 runs), 39 at epoch 34 (10,891) and 43 at epoch 38 (35,602). The longest ways run along rows of 5s, which
pass DFDB(D) on unchanged; the longest such row at epoch 38 has 41 runs.

**Over many rebuilds the length alone does not protect.** Give an attacker the last 120 runs of the word after epoch
25 and let it send any odd stream at every rebuild. The damage then moves right by about 1.6 runs per rebuild, more
than the part gains on the right, and one such game ended in a halt after 53 rebuilds. So "the old part is closed
under every stream" is false.

**An attacker who only chooses the counter's strings, one rebuild at a time, gets nowhere** (choosing several rebuilds
together does work, see the next section). With every string of up to 7 digits allowed at
each rebuild, from V6, V8 and V10, the damage stayed near the left end and the undamaged part grew by about two runs
per rebuild (454,509 epochs, no halt). In a separate search for strings that keep material outside the closed set as long as possible
(513,180 epochs, strings of up to 40 digits), 4 rebuilds was the longest. The reason visible in the
epoch map: how a block is rewritten depends on counts that come from its right, and a new string on its left acts on
it only through the class of stream it sends.

## New material is no shield for every counter string (24 December 2026, late night)

`py/shield.py` (commands `family`, `v6`, `search`) and `c/plain.cpp`.

**From V6 eight strings lead to a halt.** Choosing the strings of eight rebuilds together (simulated annealing) finds
what choosing them one by one missed: from the machine's own V6 the strings 1111, 101, 11, 11101, 111, 11, 111111,
1010101110110101 give V = `13 1 5 11 5^22 3 3 5 6`, and that tape halts after **50,912,981,177 steps** in a plain
simulation. The machine itself had other strings there.

**How it works.** Over the first seven rebuilds a long row of 5s forms next to the end. Then one
dangerous stream runs through the whole row in a single rebuild.

**An endless family of halting tapes.** For every k the tapes `0 V` with

    V = 1 1 5 11 5^k 7 6     and     V = 1 1 5 11 5^k 3 3 5 6

halt. The runs 1 1 5 11 turn B.. into DFDB(D), a run of 5 passes DFDB(D) on unchanged, and both ends halt under it: three finite
exact computations, so this holds for all k (not a kernel proof). Plain simulation agrees for k = 0 to 9. The rows and
both ends are clean word (all their windows are among the 69). So one dangerous stream can cross a clean part of any length.

**What this rules out.** No proof can allow every counter string at every rebuild when it starts at V6 or before, and the length of
the clean part cannot be the argument. A proof has to use which strings the counter really has, that is, the values of
the counts, or a property of the real words that keeps such streams and such rows apart.

**Later tapes.** The same search from V8 (30 runs; two runs of 15 minutes, 883,012 sequences of 12 or 16 strings) brings the
damage from 16 to 6 runs from the right end, from V10 (53 runs; 173,551 sequences of 20) to 46 after 20 rebuilds.
No halt was found from either, also not in 1.5 million further strings tried at the end of the best sequences from V8 (closest: 5 runs).
(Answered for V4 to V19 on 31 December: all can be led to a halt, see "Three short strings lead later tapes to a halt".)

**Why the machine still looks safe.** In the real old part after epoch 38 the share of places a dangerous stream passes
after more than n runs falls by a factor of about 0.79 per run (0.35 at n = 10, 0.0029 at n = 30). The old part at
epoch 52 has about 2.5 million runs. If the real words go on behaving like this, a crossing in one rebuild has a chance of the order
of 10^-262,000. This is an estimate, not a proof.

## Three short strings lead later tapes to a halt (31 December 2026)

`py/lead.py` (commands `tapes`, `random`, `length`). Exact computation with the epoch map, not a kernel proof.

**The recipe.** Give the counter the string 1 at every rebuild. The old word drains at the right end and only runs of 5
are left before the last run 6. Then give 11 once, then 1 again until the string 1110110101 gives a halt. It leaves
`1 1 5 11 5 5 .. 5`, whose stream DFDB(D) crosses the row of 5s, and what the 11 left has by then reached the end as `3 3 5 6`.

**Where it works.** From each of the machine's own V4 to V19 (7 to 629 runs; from V19 after 512 + 1 + 1,020 rebuilds), and also V2 and V3.
The last tapes from V2, V3 and V4 halt in a plain simulation (`c/plain.cpp`) after 1,719, 388,939 and 24,860,597 steps. Of 150 random words
139 halt this way, 10 halt earlier, and in one the mark was lost. So waiting for a later tape does not help: a proof that allows every string at every
rebuild fails from each of these tapes, whatever the length of the old part. The machine itself has other strings.

**What this does not cover.** The strings of the recipe are far shorter than the real ones. With strings of exactly the length the
count asks for, random choices from V3 to V6 gave no halt (about 200,000 last strings), though from V3 and V4 the damage came within one run of the end.
That is weak evidence, since the choices were random patterns. Fills such as 101 or 1011 of the true length still leave rows of more than 100 runs of 5,
so the length alone may not protect either.

## The round rule is a theorem, and no halt in 10^144000 steps (27 December 2026)

**Lean** (`lean/LeftEnd.lean`, `lean/Blocks.lean`): the calculator of the sections above, at the cut `0 0 V` of
`py/new_cut.py`, is proved. `epoch` takes the word V of one cut to the word of the next; `epoch_sound` says that whenever
it gives an answer, the machine goes from the one to the other, in at least the number of steps it reports. Nothing is
assumed about V. The parts:

* `left_step`: one step of the left end, for every string and every tape on the right. `dig_eq`: the string after e
  steps is the one whose value is e with the Fibonacci weights 1, 1, 2, 3, 5, .. from the last digit on, so it can be
  written down for an e with 100,000 digits.
* `send_block`: whatever sends the head on in an eventually periodic word of states, a run and its 0 behind it do the same,
  with another such word. The list of what the block goes through until it repeats is found by untrusted code and checked;
  the cells and the number of arrivals at the e-th sending follow for every e.
* `topRun_sound`, `back_sound`: the last run until the head comes back in A, and the way back, run directly.

**No halt in the first 10^18000 steps** (`no_halt_far`, 36 rounds, 6 seconds) **and in the first 10^144000 steps**
(`no_halt_farther`, 43 rounds, about four minutes, `lean/check_far.sh`), both by compiled evaluation. The step count is a
lower bound: how often the left end sent the head on in the last round. Its size in bits:

| rounds | cells | bits of the count |
|---|---|---|
| 30 | 113,928 | 10,070 |
| 36 | 675,374 | 60,156 |
| 40 | 2,210,014 | 197,095 |
| 43 | 5,379,220 | 479,260 |

The words are those of the Python calculator (compared through their lengths and counts to round 32). The Lean rule needs
no first run of 3 or more, and a run of 1 is a block like any other. What it does not do is say anything about all rounds
at once: that still needs a property of the counts (see *New material, and why the counter's value matters*).

## What is established

**Proved in Lean, kernel only** (`lean/Blank.lean`): the halting configurations (`step_none_iff`); no halt in 10,000
steps (`blank_runs_kernel`).

**Proved in Lean, kernel only** (`lean/Edge.lean`, `lean/EdgeCert.lean`): a closed tape language from windows of four
cells covers the run from blank tape; every halt happens in state F with blank tape from the head on, so the machine
halts exactly when F reaches the blank region at the right (`halt_at_edge`, `halts_iff_edge`).

**Proved in Lean, kernel only** (`lean/Conveyor.lean`): k runs of 5 are a binary counter under arrivals in D (`tick`,
`overflow`); with the top run of 6 after them, the first overflow is a visit ending in D that makes the top 8
(`first_visit`) and the second a visit ending in B after which the tape is the same word of fives and top 6, three
cells to the right (`second_visit`). For every k and every tape on the left.

**Proved in Lean, kernel only** (`lean/LeftEnd.lean`, `lean/Blocks.lean`): the rule from one cut `0 0 V` to the next, for
every word V (`epoch_sound`).

**Proved in Lean with `native_decide`**: no halt in 10^7 steps (`blank_runs_native`), in 10^18000 steps (`no_halt_far`,
`lean/Rounds.lean`) and in 10^144000 steps (`no_halt_farther`, `lean/RoundsFar.lean`).

**Computed** (Python, `tools/py/chain2`, exact, checked against C as above; C++ port from 5.4·10^152): no halt in 1.63·10^4920 steps; restructures at about 2.119·10^12, 2.948·10^15, 5.354·10^23, 7.508·10^31, 5.912·10^38, 3.983·10^47, 6.717·10^67, 2.796·10^88, 5.539·10^122, 3.258·10^163, 2.467·10^201, 1.874·10^295, 4.196·10^377, 3.280·10^525, 4.355·10^694, 1.230·10^946, 6.708·10^1235, 1.982·10^1699, 2.026·10^2286, 1.758·10^3033 and 3.622·10^4095 steps.

**Computed** (trusted C): no halt in 10^11 steps (`tools/c/tmrun.c`; 423 cells, 339 ones). All 179 overflow moments
of the run (C at the left end on `0 1 0`) have the shape `(1 0)^z W` with W of odd blocks.

**Computed** (Python, `py/overflows.py`): the per-overflow changes of W in the run to 3·10^9 steps (26 single
carries, 106 other local changes, 28 restructure pairs); the re-runs of one event with z = 0..21 (fixed change places
for each z, step counts growing by 1.618).

**Heuristic**: the counter is of the Fibonacci kind (ratio of successive overflow gaps tends to 1.618: between
1.6179 and 1.6181 at every overflow from z = 23 on in the epoch from step 442,705,820); the two counters on one clock.

**Open**: whether a restructure can produce the halting configuration, and the
question.

## Status

Open. Lean proves (kernel) the halting configurations, no halt in 10,000 steps and that a halt can only happen at the
right edge; `native_decide` gives no halt in 10^144000 steps, from the rule for one round, which is a theorem for every
word (`lean/Blocks.lean`). One counter law is a theorem: runs of 5 count in binary, and a
word of fives of any length under the top 6 goes through its two visits without a halt and comes back three cells to
the right (`lean/Conveyor.lean`). The rest of the macro structure is observed or computed, not proved.

## The stall at 2.18·10^525 was an engine bug (12 December 2026)

An earlier version of this section said that after 2.1848·10^525 steps the right side stopped being passive and
two counters ran at once. **That was wrong.** Plain simulation from the engine's own exact tapes (3·10^9 and
2·10^10 steps from several of them) shows every excursion into the right side still entering in state B and
returning in A, as before. The cell-change counts quoted there (a Fibonacci-rate pattern left of the pivot,
halving every ~6 cells to the right) are just the usual left Fibonacci counter and right binary counter.

The engine stalled because of a hash collision. chain2x interns ropes by two polynomial hashes, modulo 2^61-1 and
2^89-1. For both primes p-1 has only small factors, and here the rope lengths come from counters and have many
small factors. At a length of about 4.6·10^397 both p-1 divide the length, so B^n = 1 and every pure power x^n
of that length got the same hash, whatever the base. In particular `DD`^N and `EB`^N were taken as the same rope.
The engine then believed in a deep excursion every 4.23·10^399 steps that plain simulation never shows. The fix
is a safe prime P1 = 2305843009213691579 = 2q+1 (q prime) with base 1000003^2, which has prime order q, so
B^n = 1 only when q (about 1.15·10^18) divides n.

The fixed engine reproduces a cold run to 10^40 (all 694 events found again) and all 50 events below 3·10^9 agree
with direct simulation. From the 2.1848·10^525 checkpoint, with fresh tables, it runs to the next visit to the
right end of the tape at **3.27966·10^525** steps. The tape grows from cell 58 to 59 and a restructure follows,
with the left end growing in a sweep. There is no halt. The restructure took about 2,500 events (9,339 to about
11,810), all at nearly the same step count: each event failed one right-side response check further out and needed
a search, so the engine slowed to about 20 events an hour. Most of that time went into hashing large powers (see
`tools/py/chain2/README.md`, *Faster rope hashing*). With faster hashing the restructure finished on 13 December,
and the run went on to **4.66·10^602 steps** (no halt).

On 14 December a direct failure search (`--fastsearch`) and a small cap on the left-side work per event
(`--evcap`) carried the run through the right-end visits at 4.355·10^694, 1.230·10^946 and **6.708·10^1235** steps,
with no halt (see `tools/py/chain2/README.md`). The exponents of successive visits grow by factors of 1.28 to 1.39.
From 14 to 16 December the same engine passed three more visits, at 1.982·10^1699, 2.026·10^2286 and
**1.758·10^3033** steps, again with no halt. Each visit starts a restructure sweep at nearly one step count, and
the sweeps grow by about 35% each (about 3,300, 4,400, 6,000, 8,300 and 10,900 events). In the ninth sweep most
time went to engine attempts at one pivot that always hit the event cap; `--capskip` lets plain simulation carry
those stretches (see `tools/py/chain2/README.md`).

From 17 to 21 December the run passed the tenth visit, at **3.622·10^4095** steps (event 76,077), and its sweep
(about 19,540 events, 35% longer than the ninth, as forecast), again with no halt. It was stopped at
**1.63·10^4920** steps (event 227,023). Since about event 99,570 (t ≈ 10^4916) the head has stayed at one cell,
the left block of 1100 has grown by one copy every 2 events, and the right side has kept the same statistics.
The step count now grows about linearly, about 10^4914 steps per event, with five stretches in which the cost per
event rose by a fixed 1.33·10^4912 per event and then settled back. At that pace the eleventh visit, expected near
10^5500, is out of reach for this engine. The engine now also archives old events so that checkpoints stay
under the storage file limit (`--evarchive`, see `tools/py/chain2/README.md`).

The events below 2.1848·10^525 were computed with the old hash. They agree with plain simulation wherever that
was checked, and the stall at 2.18·10^525 is the first sign of a collision, but they have not been recomputed
with the fixed hash.

`tools/py/chain2/spiral.cpp`, a two-sided nested-region simulator written for the phantom phase, is exact but
gives no speed-up. It is kept for reference.

## How far it was run

Exact accelerated run (`tools/py/chain2/chain2.py`, from 5.4·10^152 its C++ port `chain2x.cpp`): 1.63·10^4920 steps, no halt.

Direct C simulation to 10^11 steps (the 11th restructure at 75,515,153,373). No accelerated run: the per-overflow
change of W is known only by simulation, which costs as many steps as the overflow itself.

## Open questions

* The left counter is lazy Fibonacci and the right one binary (above); still open: the weights of the upper left counter and the rule of a restructure.
* (older) Find the numeration of the slots of W (positions 2, 19, 22, 25, ... at the event of step 2,554,963) so that one
  overflow is W -> W + F(z) for a Fibonacci-type F; the re-runs with every z give the data for it.
* Find a property of the counter's real strings (not of all strings, `py/shield.py`) that keeps dangerous streams (`py/crossing.py`) out of the old part: streams outside the classes B.., BE.., X (`py/raw_material.py classes`) never cross the clean part of the word; with the closed set of `py/clean_closure.py` that would prove the machine never halts. It cannot hold for every counter string from V4.
* Decode one tick as shift rules and prove the counter laws in Lean (done for runs of 5, `lean/Conveyor.lean`; the
  three points at the end of *Why the conveyor works* are what is left).
* Then the restructure, which decides the epochs.
* Build an accelerated simulator on (z, W) once the per-overflow rule is known, to follow many more epochs.

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine, the halting configurations and bounded runs (generated) |
| `lean/EdgeCert.lean`, `lean/Edge.lean` | the closed tape language (from `bbtools.ctl`, K = 4) and the right-edge theorem |
| `lean/Conveyor.lean` | runs of 5 as a binary counter, and one turn of the conveyor for a word of fives of any length |
| `lean/LeftEnd.lean` | the left end as a counter of strings with no two 0s in a row |
| `lean/Blocks.lean` | blocks as finite machines, and the rule for one round with its proof |
| `lean/Rounds.lean`, `lean/RoundsFar.lean` | 36 rounds (10^18000 steps, `check.sh`) and 43 rounds (10^144000 steps, `check_far.sh`) |
| `py/blocks.py` | the tape as a chain of blocks: the five streams and their table (`streams`), the digit (`digit`), the check on the real run (`protocol`) |
| `py/rebuild.py` | one whole epoch computed exactly, right side alone (`check`, `iterate`, `closure`) or the whole machine with its left end (`real`, `deep`) |
| `py/clean_closure.py` | the closed set of windows for the clean part of the word (`closed`, `age`, `check`) |
| `py/raw_material.py` | what the counter leaves (`rule`), the stream classes (`classes`), counter strings that halt (`halts`) |
| `py/crossing.py` | how far dangerous streams get: on the real words (`real`), sent by an attacker (`attack`), made by counter strings (`strings`) |
| `py/shield.py` | counter strings that lead from V6 to a halt (`v6`), an endless family of halting tapes (`family`), the search (`search`) |
| `c/plain.cpp` | plain simulation from a tape `0 V` |
| `py/lead.py` | three short counter strings that lead V2 to V19 to a halt (`tapes`, `random`), and the search with strings of the true length (`length`) |
| `py/new_cut.py` | the cut `0 V` of an epoch, checked against plain simulation |
| `c/epoch.cpp` | the epoch map in C++ with GMP, resumable (the calculator behind the longest run) |
| `py/overflows.py` | the overflow events as (z, W), the changes of W between them, the re-runs with other z |
| `py/tmsim.py` | a plain simulator started from a given tape, run to the next event |
| `py/rightend.py` | the sweep rule at the right end (which sweeps halt), checked by simulation; right sides fed alone |
| `py/conveyor.py` | the right end as a conveyor: walks down a resting word by running windows of the right side alone (`pass`, `validate`, `words`) |
| `c/stepb.c` | the right side run alone from a given word until the next visit that ends in B |
| `data/right_word_3.6e4095.txt` | the 5,747 resting runs at the right end of the tape at 3.622*10^4095 steps |
| `c/visits.c` | every visit to a new cell at the right: the crossings of the final sweep, the tape end before and after |

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC 100000000000 records 100000
./tmrun 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC 3000000000 at C L 1000 > ev.txt
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/overflows.py check ev.txt
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/overflows.py slots ev.txt 2554963 0 22
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/blocks.py streams
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/blocks.py protocol
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/blocks.py word
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/rebuild.py check
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/rebuild.py closure
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/rebuild.py real
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/rebuild.py deep 32
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/clean_closure.py closed 3
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/clean_closure.py check 2000
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/new_cut.py
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/raw_material.py rule
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/raw_material.py classes
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/raw_material.py halts
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/crossing.py real
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/crossing.py strings
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/crossing.py attack
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/shield.py family
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/shield.py v6
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/lead.py tapes 2 14
g++ -O2 -o epoch holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/c/epoch.cpp -lgmp && mkdir -p ck && ./epoch 42 ck
python3 holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/py/rebuild.py randleft 100 10
```

## Pages

- [`pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/explainer.html`](../../pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/explainer.html)
- [`pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/proof-status.html`](../../pages/holdouts/1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/proof-status.html)
