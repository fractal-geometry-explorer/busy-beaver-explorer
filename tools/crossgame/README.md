# crossgame: visit sequences at a cut of the tape

Written on 24 December 2026 for the twin defect sweepers `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` and
`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`, which have one transition table up to mirror image and start state. All runs
use the table and the start of the first one. Neither machine is decided.

## The setting

The slow edge is the left one. A *round* runs from one edge visit (state E on the never visited cell left of the
tape) to the next. Cut the tape Z cells from the edge. The part right of the cut is visited in a state from
A, B, E, F and answers by letting the head leave to the left in a state from A to E. `FeAbAb` means: visited in F it
answers E, then in A it answers B, then in A it answers B. The near part of the tape is played exactly; the far part
is only known through the set of visit words it can produce.

## Files

| file | purpose |
|---|---|
| `exactgame_any.cpp` | visit words of all right sides with n real cells, as an exact minimal automaton for each n, and the game at the edge with Z known cells. The rest behind the n cells may answer anything, or is blank with `LEAST=1` |
| `exactgame.cpp` | the same when the tape at the start of the round lies in a class: every piece of m+1 cells is in a list closed under all visits |
| `evis.c` | the starting list for that class from the real run |
| `joint.cpp` | questions and answers derived together as a least set, from the blank end and from the known cells, with the last K visits or with repeated blocks shortened (`RR`) as memory |
| `windows.cpp` | tape pieces that occur at edge visits |
| `snap.cpp`, `rle.py` | tape at chosen edge visits, written as runs of periodic words |
| `rules.cpp`, `rules28.txt` | lists of forbidden visit words that justify each other one cell deeper, and the 28 rules found with it |
| `memory.cpp` | the least set of `joint.cpp` with such a list as memory, repaired automatically after each false losing play |
| `backward.cpp` | works back from a visit word to a tape that answers it, for free tapes or inside a class |
| `play.cpp`, `wordhash.h` | guided play of whole rounds on tapes built from such pieces; keeps the visit words that occurred |
| `demand.cpp` | questions and answers derived together with a rule list as memory; breaks of a rule give new rules, judged by the words from `play` |
| `check_broken.py`, `broken28.txt` | two tapes that break seven of the 28 rules, and a plain simulator that shows it |
| `pieces.cpp` | completes the list of pieces of w cells: random tapes made of the pieces run for some rounds and new pieces are added until none appears |
| `lattice.cpp` | change of the lattice length in one round, from random tapes made of the pieces, and the losing-cycle test for several look-ahead lengths |
| `latreal.cpp` | the same length on the two real runs, written separately |
| `oneround.cpp`, `losing_cycle.py` | proof search for one round with long runs as single symbols, and the losing-cycle test on the table it writes |
| `weights.py` | linear program for one bounded running total of visit weights |
| `visits.cpp` | visit words at each depth during one round of the real run |
| `front.cpp` | length of the 23-cell lattice at each edge visit, and the check of the 87-round schedule |

```sh
M=1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA
for f in *.cpp; do g++ -O2 -std=c++17 -o ${f%.cpp} $f; done; gcc -O2 -o evis evis.c
./exactgame_any $M 9 40 1e6                    # free rest: 18 states from n = 6, no halt inside
LEAST=1 ./exactgame_any $M 35 40 3e7           # blank rest, every content of up to n cells
./evis $M 1e8 1e6 13 40 > ez12.txt && LEAST=1 ./exactgame $M 49 40 12 ez12.txt 3e6
./windows $M 1e8 && LIM=6e6 ./joint $M 40 12 0 400 S_12.txt
./front $M 5e10                                # 3,943 rounds, a few minutes
./snap $M 289 290 > s.txt && python3 rle.py s.txt 400
```

## Findings

**Proved by finite computation (no independent checker yet).**

* No halt can happen inside the tape. With any answers at all from the rest behind one real cell, no cell in front of
  it is ever left into a halt (`exactgame_any`, "inner halts dropped: 0" from n = 1). A halt needs state C on the
  never visited cell at the slow edge.
* If the 40 cells next to the edge are `1101110110101110111011001011101101011101`, then for every content of up to 35
  cells behind them and blank after that, no later round halts, even if those cells are replaced by any other content
  of up to 35 cells at each edge visit. Only 48 beginnings of 40 cells ever occur.
* With the class of tapes (list of 139 pieces of 13 cells, closed under all visits) the same holds up to 49 cells, and
  those 40 cells come back to themselves every round.

**Observed in the real run.**

* The edge moves out exactly 3 cells per round. Behind it grows a lattice `1 (10111011010111011101100)^a`, and at each
  depth inside the lattice the head's visits are the same word in every round, with period 23 in the depth.
* The length F(r) of the lattice at round r satisfies F(r+87) = F(r) + 23 for every r from 160 to 3,856 (all rounds of the
  first 5*10^10 steps), whatever happens deeper in the tape.
* At edge visits the tape is a chain of at most a few dozen runs of `1011`, `0101110110` and the lattice, with a fixed
  list of joints. The number of different 60-cell pieces is 2,194 after 3*10^7 steps and still 2,194 after 2*10^10.
* Next to the lattice a short series of 5 or 3 rounds repeats, each series fed by the run behind it. When that run is
  used up, a longer series one level deeper refills it. The machine works like a counter with several levels.

**What does not close.**

* From above (free rest) the automaton stops at 18 states, but the game keeps two false losing plays in which the
  rest answers `EbFe` again and again.
* A finite list of impossible visit words (up to 28 visits, inside the class) makes the edge safe, but the list has to
  grow without end to justify itself; stopped at 35,000 entries.
* `joint` with short memory (K up to 8, or repeats shortened to 2) finds a halt. For 26 such plays the tape was
  written out and run from the known beginnings: 25 return to a known beginning, one had not returned after 3*10^6
  steps. None halts, so these look like false alarms. With long memory (K = 12 and more) it finds no
  halt, but it does not finish: stopped at 35 million cases, with pieces of 6 to 60 cells.
* Likely reason: in a run of `1011` the head leaves blocks behind on `Ab` visits and takes the same number back on
  `EbFe` visits. A cut inside a long run sees two unbounded counts that have to be compared, which a memory of
  fixed size cannot do. A proof along these lines needs counts in the invariant, for example as in `../symsim/`.

## Second round: rules and memory (24 December 2026)

```sh
sed 's/^J/W/' S_30.txt > W30.txt
NOCLOSE=1 JOUT=J30.txt OUT=up30.txt ./exactgame $M 24 40 30 W30.txt 1e6
LEAST=1 NOCLOSE=1 OUT=low30.txt ./exactgame $M 73 40 30 W30.txt 1.5e6
INIT=rules28.txt ML=40 MA=40 PREF=99 ./rules $M 40 30 J30.txt low30.txt up30.txt 150 out.txt
CAP=60 TL=55 ./memory $M 40 30 J30.txt low30.txt up30.txt 3000 /dev/null out.txt
```

* **Free tapes are the wrong setting.** The false losing plays rest on answers such as `EbFeFeAd`, which do not occur on tapes
  of up to 38 cells. `backward` finds tapes of about 50 cells that do answer it, with pieces like `11110000` that the
  real tape never has. No tape that halts was found.
* **One running total is not enough.** `weights.py` has no solution for free tapes, also with a memory of one or two visits.
* **28 rules make the edge safe.** With only the pieces that occur at edge visits of the real run (632 pieces of 31 cells) the
  words in `rules28.txt`, forbidden at any time in a round, leave no losing play. 24 of them follow from the list one cell
  deeper. Of the other four, `BcAb`, `EaEbFeAd` and `FdBc` follow with 283, 74 and 368 more rules tied to the pattern
  at the cut. `FcFbFcEaEbFcEaEbFe` does not: its chain runs into the 23-cell lattice and grows without end. It is false, see the third round.
* **Least set with repaired memory.** Each pass is finite (seconds), but the repair did not end: after 9 minutes with pieces of
  13, 21, 31 and 41 cells there were about 2,400 to 3,100 rules, 2 to 3.5 million cases, and still at least 2,000 false plays per
  pass. The repeat counts in the rules stay small (almost all at most 3), so the growth comes from combinations of
  patterns and not only from two unbounded counts as guessed above.
* **Not shown.** That the pieces seen at edge visits are closed from one round to the next. A proof on this basis needs that too.

## Third round: seven of the 28 rules are false (24 December 2026)

```sh
python3 check_broken.py S_40.txt               # list of 41-cell pieces from ./windows
./play $M 40 S_40.txt words.bin 50 1 400 27    # guided play, 50 seconds
REF=words.bin CAP=20000 TL=80 VERB=1 ./demand $M 40 40 J40.txt low40.txt up40.txt 60 rules28.txt out.txt
```

* **The last rule is false.** `broken28.txt` holds a tape of 409 cells on which `FcFbFcEaEbFcEaEbFe` occurs during an ordinary
  round, 255 cells from the edge. The tape starts with the 40 known cells and every piece of 41 cells in it occurs at edge
  visits of the real run. So no longer search could have justified it for this class of tapes.
* **Six more fall with it:** `BdBdAdAb`, `FcAdAb`, `AbBbFcEaEbFe`, `FeFeAbAd`, `AdAdEbFeEbFc`, `AdAdEaEbFeEbFc` (tape of 458 cells). The
  statement above that the other rules follow was relative to the whole list, so it does not save them. The other 21
  rules were not broken in any play. Pieces of 61 cells do not help: random tapes made from them break the same seven.
* **The edge itself held.** In about 350,000 random tapes made from pieces of 41 and 61 cells no round ended in a halt, and every
  round ended with the same 40 cells at the edge. This is a test, not a proof.
* **Repairing the list does not close it.** Starting from the 21 rules, with new rules allowed only if guided play never showed
  the word, the list grew from 1,790 entries (rules tied to patterns included) to 47,084 in 80 seconds, and 5,102 were
  dropped again. The new rules get longer each pass. So lists of forbidden visit words look unsuitable here; what the head
  asks at a depth depends on the whole tape in front of it. No impossibility is proved.

## Fourth round: the lattice at the edge as a counter (25 December 2026)

```sh
./pieces $M 28 CL_28.txt 48                      # completed list of 28-cell pieces
./lattice $M CL_28.txt 60 12 14 24 32            # one-round changes and losing cycles
./latreal $M A 1000; ./latreal $M D 1000         # both real runs
CLASS=CL_28.txt G23=5 TEF=t.te VERB=1 ./oneround $M 3 40 40 12 3 1 1 1 30; python3 losing_cycle.py t.te
```

At an edge visit the tape is `1`, then the 23-cell word `10111011010111011101100` repeated, then something else. Let F be the
number of cells that match. The edge can only be in danger when fewer than two periods are left: with two periods no
random rest failed, with one period 1,514 of 3,449 did.

* **Observed law.** On tapes made of the listed pieces, F mod 23 takes the values 4, 6, 8, 9, 13, 17, 21, 22 (also 19 on the
  lists of 13 and 20 cells). One round can take cells away, but no sequence of rounds takes away more than 28 in total. This was tested by
  recording, for each F mod 23 and the next q cells, the smallest change in one round, and finding no cycle with
  negative sum for q = 14, 16, 18, 20, 24, 32 (68 million single rounds). If this table were proved complete, neither twin would halt,
  once each run is shown to be inside the class with F large enough.
* **q = 12 is too short.** On the lists of 13 and 20 cells it gives a cycle that loses 23 cells.
* **The real runs.** In rounds 30 to 1,000 the largest total loss is 9 cells in both runs (starts A and D of this table).
* **The piece list has to be completed.** The 82 pieces of 13 cells seen at edge visits are not closed from round to round. Random
  tapes add 16 (98 in total). For 20, 28 and 41 cells the lists settle at 321, 1,152 and 7,708. Settling is a test, not a proof.
* **No proof of the table.** `oneround` derives all questions and answers of one round behind the exact lattice. Tried with 12
  memory settings on the 82 pieces and a few on the completed lists. On the 82 pieces, with 40 cells of memory the number of tape contexts almost levels off (361,000 after 9
  minutes) but the queue was still growing, and in 11 of 12 settings the
  table already contains cycles that lose exactly one period and were never seen in the random rounds. With 60 cells
  such a cycle appears later. With 120 cells none appeared, but memory (7 GB) ran out after 40 seconds with linear growth.
  The completed lists of 13, 20, 28 and 41 cells
  give such cycles too, also with lattice periods counted exactly up to 5 (not tried for 41). So the law stands as an
  observation, and what is missing is a finite description of the rest of the tape that keeps the lattice phase.

## Do the twins share a run? (25 December 2026)

```sh
g++ -O2 -o twinrun twinrun.cpp; gcc -O2 -o edgedepth edgedepth.c
./twinrun A 50 rA; ./twinrun D 50 rD; python3 twin_compare.py merge rA rD      # same tape behind the lattice at some edge turn?
./edgedepth A 2e9 dA; ./edgedepth D 2e9 dD; python3 twin_compare.py depth dA dD 320    # visits that agree
python3 twin_compare.py tape t0 4 700 40; ./edgedepth C 1e9 d0 t0; python3 twin_compare.py depth d0 dA    # control: a made-up tape
AT=1500000000 ./twinrun A 60 tape              # whole tape at a turn, to check against a plain simulator
```

`twinrun` makes about 4*10^15 steps in 50 seconds. The answer is no: the visits agree because the lattice at the edge has the same
schedule for every tape tried, and behind the lattice the two runs never had the same tape. The comparison uses the number of cells and
ones, so a common value would only be a candidate; there was none.
