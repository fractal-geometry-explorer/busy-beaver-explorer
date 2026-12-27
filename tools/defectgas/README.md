# Defect gases on a `10` background (G10 bouncers)

Tools for the four G10 machines whose tape is a `10` background swept by a bouncing head, with a gas of defects
(doubled cells) on the slow side: 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA, 1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF,
1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB and 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---. See each machine's README,
section "Particle table and the halting collision".

A *defect* is a spot where two equal cells touch (`00`, `11`, `000`, `0000`, ...). Between defects the head
*travels*: it crosses the background in a fixed rhythm of 2 or 4 steps, writing the background shifted by one cell.
The rhythm's states are found by `ptable.travel_sets` (run the head on an infinite background and keep the
(state, read) pairs of the steady motion). A *collision* is what happens from the moment a travelling head steps onto
the last background cell before a defect (its state there is the *phase*) until it travels again: it passes, turns
back, or halts.

| file | what it does |
|---|---|
| `tm.py` | machine parser and a dictionary-tape simulator |
| `ptable.py` | the particle table: isolated defects in a `10` background, hit by a travelling head in every phase (`python3 ptable.py M`) |
| `allhalt.py` | every defect cluster up to a length that halts for some phase (`python3 allhalt.py M 7`) |
| `clhit.cpp` | census of the real run: (direction, phase, defect word) each time a travelling head reaches a defect |
| `census.py` | runs `clhit` and joins each observed collision with its synthetic outcome; lists the dangerous defects and how often each phase met them (`python3 census.py M 1e10`, about 3 minutes; build `clhit` first) |
| `nearmiss.c` | counts, whenever the machine is in a given state, the cells at given offsets (the halting pattern and its one-cell misses) |
| `around.c` | prints the tape near the head for a range of steps (to look at a near miss) |
| `genlean.py` | writes each machine's `lean/Particles.lean`: one window rule per (defect, direction, phase), proved by `rfl` |
| `viewer.py` | builds the explainer section with the clickable collision table (used when editing `status.json`) |
| `fate000.cpp` | follows every `1 000 1` block in the real run until it is destroyed or reached, and says which route it formed by (head on its slow side, or left behind a turn at a merging pair) and in which phase the next head arrived |
| `routes.py` | the synthetic route-B experiment: a merging pair with random defects beyond it, run until the head comes back to the `000`, counting returns in the halting phase |
| `genseed.py` | writes `lean/Seed.lean`: a 40-cell window made only of defects the run produces, proved by `rfl` to halt |
| `fatepat.cpp` | like `fate000.cpp` for any pattern: every occurrence in the real run, which side the head left it on, and the state of the next head that reached it (`./fatepat MACHINE 1e10 1100`) |
| `seedsearch.py` | halting seeds for 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB from random arrangements of the census words |
| `merges.cpp` | saves the real tape (300 cells each side) at every merge: a head arriving next to the pair `0011` moving left (`1100` moving right for the mirror) |
| `mergecf.py` | reruns each saved merge with the head in each phase of the travel rhythm and follows the `000` it leaves: halts, safe return, or unresolved |
| `mergesynth.py` | synthetic merges with random defects at a chosen distance beyond the pair; the head crosses them first, as in the run |
| `mergetable.py` | merges saved by `merges.cpp` (1,500 cells each side): reruns each in every phase of the travel rhythm, follows the `000`, records the turns and the return state (JSON lines) |
| `mergeclosure.py` | the merging-pair table from `mergetable.py`: outcome per phase, the runs of equal cells beside the pair, how many neighbourhoods are new per decade, and whether k cells fix the outcome |
| `retrace.cpp` | the retrace law: every turn of a travelling head, the state of the next head back at the same cell, split by reflections and by whether the excursion passed the head's origin (sum with `retrace_sum.py`) |
| `twovisit_real.py` | each real arrival at the primed pair, put in the turning phase: the state its excursion comes back in versus the incoming state |
| `twovisit_synth.py` | synthetic merges with a consistent history (the head crosses random defects first and arrives in the turning phase): which excursions come back shifted, which halt, and whether the excursion reached the head's origin |
| `genretrace.py` | the retrace law one word at a time: reflection and pass lemmas for every word in a list and every pair of phases (table), and their Lean window rules (`lean/Retrace.lean`, `rfl`) |
| `twodefect_traps.py` | every arrangement of one or two defects beside a primed pair: which halt, and whether the halt comes after the excursion reached the head's origin |
| `xchain.py` | the real chain at a pair: each off-rhythm turn at the pair with a 1 next to it, its head's origin, how far the next excursion went, and the state of the next head there |
| `doublereflect.py` | a second fast head meeting what a reflected fast head left behind: is it sent back once, and in the same state as the first? |
| `secondreflect.py` | pre-primed cluster `001111`, a gap, one middle word, a gap and a reflector word: which layouts halt before the head is back where it started |
| `gaschain.py` | random gas drawn with census hit counts beside a pre-primed cluster: the visits at the pair after the off-rhythm turn, and which halt |
| `crossword.py` | a lone head crossing one word in the background from each side, every state and phase: what the word becomes |
| `xpath.c` | every off-rhythm turn at a pre-primed cluster in the real run, and any `111` that lay in the turning head's path when it set out |
| `clustersnap.c` | tape snapshots: `001111` clusters, `1111` and `111` words, and `111`/`1111` words 4 to 20 cells after a cluster |

Words in `census.py` output are written left to right on the tape, whatever the direction of the head.

## Any periodic background: collision tables and halting windows (24 December 2026)

The tools above assume a `10` background. These work on any machine whose head sweeps periodic stretches, and were
written for 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA, 1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA,
1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- and 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---.

A *travel rule* is a one-cycle shift rule `s> w → w' s>` or its mirror, with `w` of at most 12 cells, found by running
the machine inside `w`. A *collision* is the stretch of steps between two travels, recorded with the cells the head
visited, so each collision is a window rule that holds on any tape.

| file | what it does |
|---|---|
| `gencol.cpp` | the census: cuts a run from blank tape into travel and collisions and counts each kind (`./gencol M STEPS K P maxwin T`; `1 12 400 1` is the fine table, where any applicable rule is travel; `2 12 400 8` only counts travel over at least 2 copies and 8 cells, which gives the table of the head against whole defects) |
| `coltree.py` | every way the head can leave travel: exhaustive case analysis on the cells read, ending in a collision, a halt (a *halting window*) or an unresolved case |
| `gencollean.py` | writes a machine's `lean/Collisions.lean` from its `collisions.txt`: shift rules for any number of copies, collisions and halting windows by `rfl`, and `halts_iff_window` |
| `colreport.py` | the tables as Markdown for a README |
| `cpsmark.py` | n-gram closed position set in which never-visited cells are a third symbol: shows when a halt can only happen at the edge of the visited tape |
| `edge.c` | every arrival of the head at the outermost visited cell on one side, with the cells next to it |
| `edgecps.cpp`, `edgecps.py` | a closed set that keeps the Z cells at one edge exact and uses n-grams elsewhere (the two programs agree; the Python one can print a path to a halting configuration with `--trace`) |
| `filt.py` | local test of the left edge: every 00-free filler after each real edge zone, entered by the leftward sweep |

Results (details in each machine's README): all four runs are finite tables (19 + 10, 18 + 10, 25 + 18 and 15 + 19
shift rules and collisions) with no new collision kind late in runs of 10^11 steps (2·10^10 for
1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---); the exit analysis has no unresolved case for any of them. For the twin pair
a halt can only happen at the slow edge of the tape. None of the four is decided.

## The slow edge of the twin pair: tools that did not close it (24 December 2026)

`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` and `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` are one transition table with two start states (see their READMEs); a halt
can only happen at the slow edge. These tools look at that edge. Programs that take a machine and no side work with the
edge on the left; give the mirrored table (L and R swapped) for a right edge.

| file | what it does |
|---|---|
| `epi.c`, `epicomp.py` | the tape at the first slow-edge extension of each episode, as block lengths, and the same compressed into repeated units (`./epi M STEPS GAP > f; python3 epicomp.py f`) |
| `cross.c` | every crossing of the cell at distance X from the edge, with state, direction and neighbourhood, and the sequence of kinds |
| `edgefuzz.c` | a given edge prefix followed by random blocks (optionally with `00`), head started at the right end or next to the prefix in a random state; counts halts at the edge and elsewhere |
| `wallfuzz.c` | the same with the first cells of the real tape at a given step as the prefix |
| `wallex.c` | every filler of a given length after the real prefix, from the turn state or from all six states |
| `zonegame.py` | the pure game on the edge zone: Z exact cells, the head re-enters in any state; reports SAFE (a closed set) or a winning play for the adversary |
| `cpsasym.cpp` | the marked-blank n-gram closed set with different window lengths on the two sides, optionally seeded with the real configuration at a step |
| `farpar.cpp` | FAR closure (`../far/farclosure.h`) with a hand-shaped automaton on the edge side: exact prefix, last cells, parity of zeros, parity class of the first block of two or more 1s |
| `farbeh.cpp` | FAR closure with an edge automaton learned from behaviour (answers to head entries to a given depth) and an L*-style loop that adds suffix experiments until merged words have equal successors |

Results: the edge after an extension survives every 20-cell filler and 600,000 random ones, the edge after a bounce
does not when the head is put next to it in a random state (about 1.2% of random fillers halt), and none of the closed sets closes: `zonegame.py` loses for every zone
size tried up to 64, `farbeh.cpp` fails at depths 1 to 9 and after 17 refinement rounds. The run is a counter system
on a few domain sizes behind a growing lattice; the per-machine READMEs have the layout.

## The slow edge of the twin pair, second round: more tools (24 December 2026)

These belong to the same follow-up; the symbolic simulator that came out of it is in `../symsim/`.

| file | purpose |
|---|---|
| `turnseqh.c` | grammar tokens of the turning points with a hysteresis (ignores reversals shorter than TH cells) |
| `autonomy.c` | cuts or changes the far part of the tape at an edge visit and compares the next edge visits: the near-edge program does not depend on the far side while the comb lasts |
| `nearprog.c` | runs the near-edge program alone, refilling the comb, and prints the tape in block notation at each big episode |
| `dom.py`, `rules.py` | parse those block strings into lattice, comb and stretch tokens, and tabulate the episode rules |
| `dumpat.c`, `macro.py` | find and check macro shift rules. Two were found and are repeatable: the staircase (65 steps, +23 cells, footprint 32 cells) and the return pass (23 steps, -23 cells, footprint 24 cells) of the lattice |
| `cpsann.cpp` | closed-set search with a kill-vector label per cell (which arriving states would halt before the head next moves right) |
| `cpslev.cpp`, `passlev.c` | the same with level vectors (level j: bounces where the arrivals have lowest level j-1), and a histogram of the levels of real passes |
| `zonelen.c` | length of the live zone at the edge over a real run (1 or 9 cells almost always, at most 16 in 3 billion steps) |

Findings. The cells from which an arrival at the slow edge can halt have the form `1 (0 1^a 0 1)^*` from the edge;
the labelled closed sets still do not close, because real passes near the edge have levels 1 to 14 and more, two
levels per lattice period, so the depth grows with the lattice. The simulator in `../symsim/` handles the lattice
as loops with an unknown length instead.
