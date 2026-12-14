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
