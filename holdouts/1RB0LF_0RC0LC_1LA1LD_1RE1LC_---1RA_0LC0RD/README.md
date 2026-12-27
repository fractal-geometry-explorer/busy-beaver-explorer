# 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD

bbchallenge id 66058. The tape is the seven-cell word 0101111 repeated, cut into long runs in different phases by short defects; the sweeps carry runs across in one go and slowly move and lengthen them, and the run lengths look irregular.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 0RC | 0LC |
| C | 1LA | 1LD |
| D | 1RE | 1LC |
| E | --- | 1RA |
| F | 0LC | 0RD |

## What it does

The tape is the seven-cell word `0101111` in its phases, long runs separated by short defects. At step 999,903,180:

    (11110)^2 (1011110)^302 1^5 (0101111)^191 (0111101)^1341 (1010111)^1001 10 1^5 (0101111)^731
    (01011)^2 (1101011)^753 11 (01)^4 (1110101)^3767 1^7 (0101111)^1382 01 01 11 0 C>0

B and C cross whole runs (`lean/Rules.lean`, kernel): `1 0 1 1 1 B> (0111110)^n -> 1 0 1 1 1 (1010111)^n B>` and
the same for C on `1111100`. Leftward, a zigzag of D, C, A, E converts a run two copies at a time. The run lengths
look irregular. The right side is the bouncer side (sqrt).

## Status

Open. Decoded on 9 December 2026 (below): the walls between runs are the digits of a counter (ten states, carry on
three), a carry out of the top creates a new wall at the right end, and walls merge as inner runs shrink. Kernel: the
wall rules and one pass of the model for any wall list (`pass_spec`), 183,604 steps from blank tape through 104
passes, the halting configurations, no halt in 10^4 steps (10^7 native), the two crossing rules. Halting needs E to
read a 0, which no table pass does. CTL (K = 2..5) and NGramCPS (widths 2-8, -H, -U) fail.

## For later

A bound that keeps four walls apart. Lean has the rest: a halt needs a crowd (`lean/LeftEnd.lean`).

## Decode (9 December 2026): a counter of ten-state walls

**Representation.** At a *record* (the head in state B at the right end, on blank tape) the tape is

    Λ  w^{n_K} W_{s_K}  w^{n_{K-1}} ... w^{n_1} W_{s_1}  w^{n_0}  010111 B> 0^∞ ,        w = 0101111

Runs of the word w are separated by *walls* `W_s`, one of ten short words, and the left end `Λ` is one of three words:

| digit s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| wall `W_s` | 01011 | 01111 | 0101101 | 11 | 01 | 1111 | 0101 | 011111 | 1 | 011 |
| head arriving from the right | passes | turns | turns | passes | turns | passes | turns | turns | turns | turns |

(The README's old run notation shows the same walls in other phases, e.g. `(0111101)^1341 (1010111)^1001`.)

**One pass** (record to record). The head bounces at the right end (the tape grows by one cell; `right_end`), runs
left over w-runs at 7 steps per block (converting each block w to c = 0111110; `lm_cross`), and at each wall it
reaches the digit advances `s -> s+1 mod 10`. Digits 0, 3, 5 let the head through (`wall_s0/3/5`); at any other digit
it turns (`wall_s1/2/4/6/7/8/9`) and runs back right at 13 steps per block (`rm_cross`), restoring the converted walls
on the way (`xcross_s0/3/5`). So the walls are the digits of a counter, lowest digit at the right: each wall carries
on 3 of its 10 states, and wall k is reached on a fraction (3/10)^(k-1) of the passes. Each event also moves blocks
between the two runs next to the wall (tables `NEED`, `DLEFT`, `DOUT` in `py/model.py`, `mpass` in `lean/Pass.lean`):
every round trip over a run shifts it right by 2 cells, a wall drifts left by 22 cells per 10 visits, the right end
moves right 2 cells per pass. Hence the last run grows and **every other run shrinks**.

**The top digit and births.** The left end `Λ` is a three-state digit: 111101111 -> 1101 -> 111111 (it turns the
head back, like a wall), and on the third carry into it (`Λ = 111111`) the head returns in a different phase
("C-mode"): three full passes leave every wall unchanged while `Λ` goes 111111 -> 1111 -> 11 -> (empty), a fourth
sets `Λ = 111101111` and advances all walls, and over about 20 short passes the right end lays down a **new wall**
(it settles at digit 1 with 12 blocks to its right). So a carry out of the top digit adds a new lowest digit.

**Merging.** Since inner runs shrink, adjacent walls eventually meet. Two walls with a run of 0 or 1 blocks between
them form a compound wall (for example `01111010111101111`); in the first 3.8x10^8 steps there are 80 different
compound words. They are resolved by later visits into ordinary walls (8 walls at 10^9 steps). Births and merges are the only places where the rule tables do not apply.

**The model is exact.** `py/model.py` runs passes with the tables, and every other pass (birth, merge) by an exact
symbolic run (`bbtools.symtm`). It agrees with direct simulation at all 252 checkpoints (every 50th record) up to
step 199,879,429 (`py/verify.py`, `c/dump.c`); `py/hybrid.py` does the table passes in C (`c/wallsim.c`). In the
first 2x10^8 steps 95% of the passes are table passes. The C-mode passes of a birth are crossed cell by cell, so the
hybrid run is not faster than the existing deep run (blocks of 7, 1.5x10^19 steps); it was used for statistics only.

**What Lean proves (kernel only, `lean/Walls.lean`, `lean/Pass.lean`, `lean/Reach.lean`).**
- every local rule above, for all counts and all surrounding tape (`right_end`, `lm_cross`, `rm_cross`,
  `wall_s0`..`wall_s9`, `xcross_s0/3/5`, `lam_1101`, `lam_111101111`; generated by `py/rules.py`);
- `pass_spec`: if `pass lam n0 ws = some (lam', n0', ws', S)` then `record lam n0 ws` reaches `record lam' n0' ws'`
  in exactly `S` steps, for any list of walls (proved by induction over the walls the head passes); `passN_spec` for
  k passes in a row;
- `reach_total`: from blank tape the machine reaches `record 1 74 [(5,7),(5,3),(0,10)]` after 183,604 steps (77,400
  steps by the kernel list simulator, then 104 passes of `mpass` evaluated by the kernel).

**Halting configuration.** The machine halts only when E reads 0, i.e. when D reads a 0 (`1RE`) whose right
neighbour is 0. None of the proved rules does this, so a halt can only come from an event outside the tables: a
merge of walls or a birth. A birth is a fixed finite sequence (the left end, the converted walls 0/3/5 in C-mode, the
right end), seen hundreds of times without a halt. Merges come in finitely many local kinds (two digits and a short
run), each resolved in a few visits. In the experiments a halt needs a crowd of walls (next section).

### Crowded walls (25 December 2026)

`c/crowds.c` starts the table from made-up records whose walls stand close together:

| start | lists tried | halt |
|---|---|---|
| birth (`Λ = 111111`), 3 walls, gaps 0 or 1 | all 4,000 | 0 (3·10^5 steps each) |
| birth, 4 touching walls | all 10,000 | 24 |
| `Λ` = 1101 or 111101111, 4 touching walls | all 10,000 each | 0 (10^5 steps each) |
| birth, 4 walls, gaps up to 8 | 700,000 random | 70 (gaps add up to 10 at most) |
| no left end in reach, 26 touching walls | 200,000 random | 16 |

`lean/Sibling.lean` proves one of each kind: `birth_crowd_halts` (walls 8, 2, 5, 0; 3,572 steps) and `crowd_halts` (ten
touching walls; 6,851 steps). So no argument that treats all wall lists alike can prove non-halting. The run from blank
tape stays far from this: at its 24 births up to 1.4·10^10 steps four neighbouring walls span at least 75 blocks, and
the runs keep growing. The same file carries the map over to `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`, the same table in a mirror (28 births, at least 104 blocks).

### Do the walls stay apart? A run by jumps to 10^100 visits (25 December 2026)

In sweeps of the proved map each visit to a wall changes the runs beside it by a constant that depends on its digit, so
any number of sweeps is a sum. `py/jumprun.py` jumps to the next merge or birth and runs that sweep cell by cell, with
long runs shortened. Not proved, but tested: it agrees with the direct runs of both machines at every stop up to
4·10^8 steps (2,318 stops here, 3,149 for the twin), and two different shortenings give the same state at every 100th birth.

| | this machine | `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` |
|---|---|---|
| visits to the growing end | 10^100 | 10^100 |
| steps, at least | 3.5·10^199 | 2.7·10^199 |
| births; walls at the end | 1,222; 189 | 1,222; 188 |
| closest four walls at a birth | 75 blocks (9th) | 81 blocks (7th) |
| the same after the 100th birth | 34,458 | 78,934 |
| merges; nearest other wall within 1/10, 1/100, 1/1000 of the longest run nearby | 1,587; 431, 65, 7 | 1,637; 480, 77, 8 |

No halt. The last row falls roughly in proportion to the fraction, so nothing seems to push walls apart: a crowd is
unlikely, not excluded, and no simple lower bound on the gaps shows up. The oldest runs, at the left end, are the
shortest (10^4 to 10^7 blocks) and lose about 113 blocks per birth; the next chance of a crowd is there.

### The first 10^100 steps in Lean (25 December 2026)

`lean/Jump.lean` and `lean/JumpRun.lean` prove a jumping run instead of testing one, for both machines.

- `jump_reach` (kernel): `P` sweeps at once, for every `P`, every wall list and any tape beyond it. `J P ws` is the wall
  list after them, computed as sums over visits. The condition `OkJ P ws` asks for 22 blocks per 100 visits plus 9 in
  every run, and that no visit gets past the last wall of `ws`.
- `jump_ok` (kernel): the moves given to the run-length simulator `tools/lean/TM/RLE.lean` are sound. They read the walls
  off the tape, jump, make one proved sweep when a run is short, and cross whole runs in merges and births. Nothing is
  shortened: all lengths are the true ones.
- `H66058.no_halt_far`, `H175040.no_halt_far` (`native_decide`, about 4 minutes each): 10^100 steps from blank tape
  without a halt, for this machine and for `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`. Each run is 17 million moves, about
  15,000 of them jumps over many sweeps.

The far run above goes further (10^199 steps) and records the gaps, but rests on shortened runs, which are only tested.

### A halt needs four walls close together (25 December 2026)

Call a word between two long runs a *group*: a wall, or several walls close together. Groups act one at a time.

- **Lean** (`lean/Groups.lean`, kernel). `cert` lists 191 words: the ten walls, all pairs with 0 or 1 block between them,
  and what they turn into. `sweep_groups`: with at least 2 blocks between groups, a sweep gives groups of `cert` again,
  for any number of groups, any run lengths and any tape beyond them. `halt_needs_crowd`: if the machine halts from such
  a record, it first reaches one where a single block separates two groups that together are not in `cert` (so at least
  three walls, `crowd_not_two`) or separates the last group from the rest of the tape, or the head gets past all groups.
- **Computed** (`c/crowdclosure.cpp`, not proved). The same with births, gaps below 12 blocks and up to three walls:
  139,200 groups, and 84,453 groups at the left end with up to two walls. None halts. The C-mode sweeps of a birth leave
  a far group alone until the last one, so a birth acts on it like one ordinary sweep. 100,000 random tapes with three
  far groups behave as computed one group at a time.
- **Four walls** (or the left end and three): a few groups halt.

| gaps adding up to at most 16 blocks, each below 12 | groups | can halt |
|---|---|---|
| 4 walls | 8,640,000 | 1,314 |
| left end and 3 walls | 5,184,000 | 386 |

### The same in Lean, from blank tape (26 December 2026)

`lean/Births.lean` and `lean/LeftEnd.lean` (kernel) add births, the left end and groups of three walls.

- **Closed lists.** `cert3`: 3,381 groups, among them every two or three walls with 0 or 1 block between neighbours.
  `certL`: 1,255 left ends, among them the three `Λ` with up to two such walls. Each is stored as a shared binary tree
  and evaluated by the kernel (about 100 s and 50 s).
- **Births.** At a birth the head comes back from the left end in state C, up to seven times. Such a pass restores every
  group that it got through (`thru_ret`) and turns at the right end (`endC`). Then the head comes back in state B, and
  the right end turns what has piled up there into a new group (`endN`, one for each number of passes). Four groups,
  0011, 010011, 001111 and 01001111, send the head back in state C themselves, once.
- **Result.** `halt_needs_crowd_from_blank`: if the machine halts from blank tape, it first reaches a record of listed
  groups with a *crowd*: neighbouring groups with exactly one block between them whose joined word is not listed. Up to
  three single walls are never a crowd (`three_walls_no_crowd`), nor is `Λ` with up to two (`left_two_no_crowd`).
  `H175040.halt_needs_crowd` is the same for the twin. A group can also be a word left over from an earlier merge.

### Every gap keeps its remainder mod 22 (27 December 2026)

Ten visits move a wall 22 cells to the left and bring its digit back. So for neighbouring walls with digits `t` (left) and
`s` (right) and `n` blocks between them, `|W_t| + 7n - off(s) + off(t) mod 22` does not change in a sweep, with
`off = 0, 2, -5, 2, -3, -3, -8, -8, -8, -15` for the digits 0 to 9. `lean/Classes.lean` proves it for any wall list and any
number of sweeps (`passN_classes`, kernel). It changes only when one of the two walls merges.

Computed with `py/gapclass.py`: the 1,314 halting groups of four walls (previous table) use 38 of the 22^3 = 10,648 triples
of remainders. The last new one appears at gaps adding up to 12 blocks; none is added at 13 to 16.

| run to 10^100 visits | this machine | `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` |
|---|---|---|
| new triples of neighbouring gaps | 3,031 | 3,088 |
| of these on the list of 38 | 4 | 9 |
| expected by chance | 10.8 | 11.0 |

So the remainders do not exclude a halt. A new wall gets an odd remainder five times in six, all
eleven odd ones about equally often; the even ones occur too. A halting crowd needs one of the 38 triples and, on
top of it, gaps that close at the same time.

### A closed set that fails (27 December 2026)

A search over finite automata looked for a set of tapes, at the visits where the head stands in state C on a 0 with blank
tape to its left, that no visit leaves and from which no halt comes. The best candidate has 7 states: read from the
far end, odd runs of ones separated by `00`, and near the head a short ending. The run from blank tape is in it as far as
tested. 942,008 other tapes of the set (all up to 45 cells, and random ones up to 8,000 cells) come back to it without a halt.

It is still wrong. Its odd runs other than 11111 become walls, and it allows them at any distance. So a halting group of
four walls can be traced back to a tape of the set: `py/closedset.py` starts from one with 2,489 cells, comes back to the set
three times, then visits the left end with a tape outside it, 8,812,242 steps after the start, and halts 36 steps later. In a search,
210 of 1,987 tapes built this way halt. Random tapes miss them, since three gaps must have exact lengths.

Any set of tapes that allows such walls at every distance fails in the same way. A finite automaton can only forbid short
gaps or remainders of gaps, so the distances need a separate argument.

**Open.** A proof of non-halting needs a lower bound on the gaps between walls along the run, strong enough to exclude
four close walls. Every wall list cannot be safe, since some crowds halt.

## Reproduce

```sh
./tmrun 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD 1000000000 records 100000000 | tail -2
. /etc/profile.d/lean.sh && holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/lean/check.sh
# the first 10^100 steps, with compiled code (about 10 minutes)
tools/lean/check_native.sh holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/lean "Machine.lean Blank.lean Rules.lean Walls.lean Pass.lean Reach.lean Sibling.lean Jump.lean" JumpRun.lean
# the wall model (run from the machine's folder)
gcc -O2 -o /tmp/m09dump c/dump.c && /tmp/m09dump 200000000 0 50 > /tmp/dump.txt
python3 py/verify.py /tmp/dump.txt 50            # model vs direct simulation, 252 checkpoints
gcc -O2 -o /tmp/crowds c/crowds.c && /tmp/crowds 1 4 0 20000 0 10 12     # crowded walls; usage in the file
/tmp/m09dump 400000000 0 1 0 > /tmp/d0.txt && python3 py/jumprun.py check /tmp/d0.txt 200    # start state 2, line 18 for the twin
python3 py/jumprun.py run /tmp/d0.txt 200 100 600                 # to 10^100 visits, about 90 s; add 29 17 for other cuts
g++ -O2 -o /tmp/cc c/crowdclosure.cpp && /tmp/cc 2 12 40000   # groups of walls, 20 s; 3 12 100000 for three walls, 4 minutes
python3 py/gapclass.py run /tmp/cc 16 /tmp/d0.txt 200 100    # remainders mod 22 of the gaps, about 4 minutes; dump line 18 for the twin
python3 py/closedset.py                          # a tape in the failed closed set that halts
python3 py/hybrid.py 199879429 60 /tmp/dump.txt  # C fast passes + symbolic births/merges, checked
python3 py/rules.py > lean/Walls.lean            # regenerate the rules; py/reach.py 178 104 > lean/Reach.lean
```

## Deep exact run

No halt in the first 1.53x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 7 cells ran
from blank tape to step 15,389,580,310,361,805,578. It is exact, and at this block size it agrees with the
direct simulator after 2,000,029,329 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/explainer.html`](../../pages/holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/explainer.html)
- [`pages/holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/proof-status.html`](../../pages/holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`](../1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
