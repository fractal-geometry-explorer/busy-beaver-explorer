# Crossings deep in the tape (27 December 2026)

Trusted computation (C++), nothing here is proved, and the machine stays open. States are those of
`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`.

The left end against *any* right part does not close: a deep part can send finely tuned signals (state in which the head
leaves over a cut, state in which it comes back) that lead to a halt (`../../1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/attractor/`,
`../twin/`). Here the cut is put a fixed number of cells right of the leftmost cell, and the signals across it are
recorded in the real run between two left extensions.

**The run uses few of them, and they are enough.**

| cut | what is kept | list from the run | closure of the left shapes |
|---|---|---|---|
| 12 cells in | pairs of consecutive signals | 23 (the same in 10^9 and 10^10 steps) | 8 cells: 12 → 18 shapes, no halt |
| every cut 24 or more cells in, one list | triples | 320 in 10^9 steps, 323 in 10^10 | 16 cells: 54 → 125 shapes, no halt |
| 40 cells in | triples | 113 | 16 cells (cells 16 to 39 as 12-cell words of the run): 54 → 149, no halt |
| 12 cells in | single signals | 10 | halts |
| every cut 12 or more cells in, one list | pairs | 99 | halts |

The cells between the shape and the cut are free in the first two rows. So: **if every crossing of the cut 12 cells
in shows only these 23 pairs between two left extensions, the machine never halts**; the same with the one list of
triples for all cuts from 24 cells in.

**The list constrains both sides.** The closure drops an exit that the list has no answer for (3,107 times at the cut
24 cells in, 28 at 12). If the deep side may answer anything after such an exit (`fallback.py`), the halts come back
(971 shapes, as against any right part). So the condition is about the traffic, not about the deep side alone, and a
proof has to explain both: why the left end never sends an unusual signal after usual answers, and why the deep part
answers as it does.

**A closed form for the deep side is not near.** The exact signal language of deep parts whose cells follow the
8-cell words of the run (the step of `attractor/signals.py`, with the cells restricted) grows without bound:
3, 14, 51, 146, 402, 1,465, 5,218 states for depth 1 to 7. Restricting only the cells between the shape and the cut
(cut 40) and leaving the deep side free gives the same 971 shapes and halts as before.

```sh
cd holdouts/1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/traffic
A=../../1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/attractor
g++ -O2 -o shapes $A/shapes.cpp && ./shapes real A 3e9 > shapes24.txt                  # 218 shapes of 24 cells
python3 -c "import itertools;print('\n'.join(''.join(p) for p in itertools.product('01',repeat=12)))" > all12.txt
for f in sigreal sigall closure2; do g++ -O2 -o $f $f.cpp; done
./sigreal 1e10 12 2 > pairs12.aut                                                        # 1 minute
./sigall 1e10 24 400 3 > triples24.aut                                                   # 1 minute
./closure2 pairs12.aut 8 12 all12.txt shapes24.txt
./closure2 triples24.aut 16 24 all12.txt shapes24.txt
python3 $A/signals.py 4 2 > aut2; python3 fallback.py triples24.aut aut2 > fb.aut; ./closure2 fb.aut 16 24 all12.txt shapes24.txt   # halts
```

## Every cut at once (27 December 2026)

The lists above come from the run. Here the list is computed instead, for all cuts together, so that a closed result would be a proof. For a cut keep the last K signals; for a block of N cells keep its
cells, the last K signals at both of its ends, and the side the head is on. A block may be entered with any signal that the list allows after the last K, and what it sends out is added to the list. Every cut is the end of one
block and the start of another, so by induction on time a list that stops growing without a halt would prove that the machine never halts. `allcuts.cpp` does this for any machine, starting from blank tape.

It does not work here. For this table started as `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA`:

| what a signal tells | settings | result |
|---|---|---|
| state and direction | N = 3 to 12, K = 5 to 12 | a block halts in every run that finished; 648 to 1.6 million block states by then |
| also the number of visited cells left of the cut, up to 24 (`allcuts_dist.cpp`) | N = 4 to 16, K = 2 to 7 | the same, 18,514 to 5.5 million block states |

The rest of the settings up to K = 16 ran out of time or memory. A longer memory only makes the false halt come later, and the number of states grows by about a factor of 4 for each further signal. So traffic between neighbouring blocks, remembered for a few
crossings, does not carry the condition that keeps the machine from halting; it must come from further away or from longer ago.

The same program on the 444 machines that were open on this site, with N,K = 2,3 / 3,4 / 4,5 / 2,6 / 6,4 / 3,8 / 8,5 / 4,8 / 12,3: none closes. As a check, on 6,000 random six-state machines it closed 3,920 with a run of more than 3,000 steps
and none of the 2,080 that halt within 3,000 steps.

```sh
g++ -O2 -o allcuts allcuts.cpp && ./allcuts 1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA 8 5 6000000        # MACHINE N K MAXSTATES
g++ -O2 -o allcuts_dist allcuts_dist.cpp && ./allcuts_dist 1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA 8 4 24 9000000
```
