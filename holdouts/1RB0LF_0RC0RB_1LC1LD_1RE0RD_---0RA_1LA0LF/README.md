# 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 147837, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The tape is a sea of
`1010...` carrying a dozen *particles* (short defects) that the head pushes around like a counter with carries;
halting needs a *D-run*, which in the first 10^9 steps happened only four times, all at the right end of the tape.
Its twin `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` (bbchallenge id 29825) has the same table mirrored and starts in another state: it
runs the same tape with one extra 1 at the far wall, a different run and a separate question (see
[its folder](../1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/README.md)).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 0RC | 0RB |
| C | 1LC | 1LD |
| D | 1RE | 0RD |
| E | --- | 0RA |
| F | 1LA | 0LF |


## Decided upstream (18 December 2026): halts

[busycoq pull request 159](https://github.com/ccz181078/busycoq/pull/159) (wildfire032), merged the same day and simplified by the maintainer as `verify/Return436.v` (BB6 ce302d9), proves `TM436.halt : halts tm c0`.
Compiled here on 19 December 2026 (Coq 8.20.1, 170 s, closed under the global context). The proof counts returns of the head to the blank left side, each ending just before it reads the next cell, and runs one checked evaluator recursively on a suffix until the halt.

## The same proof in Lean (27 December 2026)

`halts` (`lean/HaltLong.lean`): the machine halts from blank tape. The recursion is that of `Return436.v`; the pieces are in `tools/lean/TM/`:

- `ReturnSym.lean`: one return of the head to the blank left side as a map on right half tapes, and a symbolic simulator for one return, proved for all values of the unknown lengths, tails and middle parts.
- `ReturnRules.lean`: the fourteen rules behind the evaluator's plans, each checked by that simulator (`decide`).
- `ReturnWords.lean`: the evaluator `run` on run-length words with big numbers, and `run_ok`.
- `ReturnStart.lean`: from blank tape to the first word (625 steps). `ReturnParts.lean`: for longer runs, in parts.

The count of returns has 380 digits. The evaluation takes about 12 seconds with compiled code: `lean/check_halt.sh`.

## What it does

**The sea and its junctions.** Almost all of the tape alternates, `1010...`. Call a *junction* a place where two
equal cells touch (`00` or `11`). Moving left, F and A complement every cell they pass (`F1 -> 0`, `F0 -> 1` then
`A1 -> 0`, ...) until A finds a 0 next to a 0; moving right through the sea, the C/D zigzag (`C1 -> 1LD`,
`D0 -> 1RE`, `E1 -> 0RA`, `A0 -> 1RB`, `B1 -> 0RB`, `B0 -> 0RC`) complements it too. Complementing does not move
junctions, so **a pass of the head over the sea changes nothing that matters; only the junctions are information.**
Junctions come in small clusters, the *particles*; between them lie long stretches of sea.

**The particles** (names are the gaps between the junctions of the cluster, as `py/particles.py` prints them):

| particle | cells | moves per cycle when reached |
|---|---|---|
| left gadget `3.4.1.2` | `0 0 1 0 0 1 0 1 1 1 0` at the left end | 8 cells left (the tape grows by 8) |
| `o` | a single `00` | 4 left |
| P = `4.1` | `0 0 1 0 1 1` | 12 left (when it is the last particle reached) |
| Q = `4.T1` | `0 0 1 0 1 1 (1011)^k`: P followed by a *train* of the sea `1110` | 8 left, the train grows by 2 words |
| R = `3` / `1.4.1.1.1` | alternates between two forms | 4 left |
| trains `T...` | stretches of the second sea `(1110)^k` with defects | 8 left |

**The left gadget is a 2-bit counter.** The head comes back to the left end four times per *cycle*: three short
trips (22, 34, 22 steps) that only flip the gadget, and one deep trip that runs right through the sea until it is
turned back by a particle. Each left-end visit adds 2 cells, so the tape grows by 8 cells per cycle at the left.

**A cycle, exactly** (`cycleP`, kernel-checked for all x, y): with P the first particle,

    0^inf F> 0 0 1 0 0 1 0 1 1 1 0 0 1 (0101)^(x+4) 0 0 1 0 1 1 (1010)^y R
      --(40x + 330 steps)-->
    0^inf F> 0 0 1 0 0 1 0 1 1 1 0 0 1 (0101)^(x+3) 0 0 1 0 1 1 (1010)^(y+3) R

The deep trip stops at P, which jumps 12 cells left: the sea in front of it loses 4 cells, the sea behind it gains
12. After about x more cycles P reaches the gadget; the collision makes new particles and the next deep trips go
further. When the first particles are `o`, Q and R instead, a cycle moves `o` and R 4 cells and Q 8 cells left and
adds two `1011` words to Q's train (a six-parameter rule that `bbtools.symtm` also proves, but whose Lean proof takes
about six minutes to check, so it is not in `lean/`).

**The emergent behaviour: a counter of particles.** As in a counter, the first particle is hit every cycle, the
next ones only when the first is used up, and a deep trip that gets past every particle reaches the right end of
the tape (the *wall*, `... 1^6 0 1^4`), where it grows the wall. The number of particles stays small (11 to 15 at
every sample of the first 10^9 steps) while the seas between them grow, so the tape length grows like the square
root of the step count. Trips that reach the wall are rare (`c/deep.c`, the rightmost cell the head
reaches in each doubling of the step count): the head reached the wall (cells 42 to 56) between 1·10^6 and 8·10^6
steps, then not again until a trip between 2.1·10^9 and 4.3·10^9 steps grew the tape to cell 84, and once more
between 8.6·10^9 and 1.7·10^10; in the other doublings up to 6.9·10^10 it stayed left of cell −2.

**Where it could halt.** It halts on `E0`. E is entered only from `D0`; D from `C1` (moving left: then the cell E
reads is the 1 C just wrote) or from `D1`. So **two steps before a halt D reads a 1** (`halt_needs_drun`, kernel):
the head must be in a *D-run*, D erasing a block of 1s to the right, which then stops on `0 0`. D-runs need C to
meet `1 1` moving left, which the sea and the particles never show it: in the first 10^9 steps there were exactly
four D-runs, at steps 130, 309, 2,306,898 and 2,380,763, all of them the wall's block `1^6` being erased when a
trip reached the right end (each time the block after it, `1^4` or `1^5`, saved the machine). So halting is a
question about the rare trips that carry all the way to the wall, and about the wall they find there.

## Status and evidence

**Lean, kernel** (`lean/Halt.lean`): `halt_needs_drun`: two steps before a halt the head is D reading a 1.
**Lean, kernel** (`lean/Rules.lean`, written by `py/gen_rules.py` with `bbtools.symtm.prove`): `cycleP` (one cycle
of the gadget with P first, 40x + 330 steps, for every x, y and every tape R right of it).
**Lean** (`lean/Blank.lean`, generated): `step_none_iff`, no halt in 10^4 steps (kernel), 10^7 (`native_decide`).

**Computed (trusted)**: the direct C simulator finds no halt in the first 10^11 steps; `c/drun.c` lists every
D-run of the first 10^9 steps (the four above); `c/deep.c` gives the deepest point of the trips per doubling of
the step count; `c/twin.c` runs this machine and its twin side by side for 10^9 steps (see below).

**Heuristic**: the particle picture (`py/particles.py`, the displacements per cycle in the table) is read off
samples; it is not proved that the particle set stays finite-like or that D-runs happen only at the wall.

**Open**: whether a trip ever reaches the wall in a shape where the D-run ends on `0 0`.

## The twin

`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` is this machine with left and right swapped and the states renamed
(its A, B, C, D, E, F are this machine's F, A, B, C, D, E), started in this machine's state F. Its first step
writes a 1 and moves into this machine's state A, so from step 1 on it runs this machine from a tape with one extra
1 next to the start. `c/twin.c` runs both: at each of the 48,911 left-end records of the first 3·10^9 steps the two
tapes are equal except for one extra 1 at the end of the wall. The twin's lag in steps changes only when a trip
reaches the wall: 56 from step 4,194,242, then 60, 64, 68, 70, 76, 82 during the wall visits of 2.42 to 2.50·10^9
steps, and 84 since step 2,636,502,716. So the two machines do the same thing; they could differ only in a trip to the
wall, where the twin's last block is one longer.

### One question under one condition (9 December 2026)

**Lean, kernel** (`lean/Insert_1RB0RA1LC0RA0.lean`, written by `holdouts/insert_pair.py`): **`halt_together`: if
`GoodPair` holds, this machine halts from blank tape if and only if the twin does.** After the twin's first step its
configuration is this machine's blank start with the word `1` inserted one cell right of the head (`rel0`).
`TM.halts_iff_of_good` (`tools/lean/TM/Insert.lean`) follows the run of this machine and the place of the inserted
1: the head crosses it in the state it entered (a B-run going right turns it into a 0, the C-fill coming back turns
it into a 1 again), or it slides along a block of 1s (a shift). `GoodPair` says that this never fails. It is the
same kind of reduction as the four `GoodPair` pairs of `holdouts/EQUIVALENCES.md`. **Update, 19 December 2026: `GoodPair` is false.** With Return436.v's evaluator, the tapes split at return 1,995,189,120 after the seed. The twin halts too, much later: after a number of returns with 18,559 digits (28 December 2026, Lean with `native_decide`). See [the twin's folder](../1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/README.md#the-return436-route-and-goodpair-fails-19-december-2026).

**Computed** (`tools/c/inscheck.c`): `GoodPair` holds for the first 10^11 steps. In that time the head crosses the
inserted cell 84 times (42 B-runs rightwards, each undone by the C-fill that follows) and slides it 74 times (58 in
state A, 10 in C, 6 in E); at step 10^11 it sits 9 cells left of the rightmost cell the head has visited, and the
twin is 85 steps behind (its first step included).

**Why it is not a local fact.** `py/lastblock.py` runs the right end `0 1^n` against the twin's `0 1^(n+1)` for
every state in which the head can arrive at the separator (the 0 before the last block). For n ≥ 3 every arrival
keeps the twin's block one longer, or both halt: A (a B-run and C-fill) and C make the block longer, B and D turn it
into `1 0 1^(n-2)`, E halts at once. For n ≤ 2, B and D leave the twin's extra 1 detached from the block (n = 2)
or leave tapes of different shapes (n = 1). And this happens in the run: B reaches the separator of a last block of
2 cells at step 46,929 and of 1 cell at step 46,939, and again at 2,160,641 and 2,160,651 (`c/lastblock.c`); the
runs rejoin only because of what the wall holds left of that block. With the rest of the tape free, the end part
is not safe: `tools/py/shield.py` with the boundary 12, 20, 30 or 40 cells from the right end (contents taken from
the visits of 4.5 to 9·10^6 steps) grows past 3,000 contents with 1,266 to 1,457 halting visits. So `GoodPair`,
like the halting question, is a statement about the wall trips that the particle counter delivers, and the two
holdouts are **one question under one condition**.

### The wall trips (to 10^11 steps)

`c/wallvisits.c` lists every visit of the head to within 16 cells of the rightmost 1. In 10^11 steps there are 34,
in three clusters: 17 visits up to step 2,454,704, 3 between 4,178,754 and 4,696,016, and 14 between 2,424,183,476
and 2,662,344,438; none after that. The rightmost 1 moved from cell 42 to 56 in the first two clusters and from 56
to 84 in the third, and the last block grew from `1^6` to `1^10`. Every arrival at the last block's separator in
10^11 steps (`c/lastblock.c`): 39 in A (block lengths 1 to 9), 12 in B (lengths 1, 2, 4 to 7), 6 in D (4, 5, 8, 9),
none in C or E. A D arrival follows a D-run over the block before the last one; the last block (4 to 9 cells) saved
the machine each time.

What brings a trip to the wall (`c/deepest.c`, the rightmost cell of each cycle's deep trip): the deep trips end at
particles that walk. Up to 2.7·10^9 steps, the trips that go deepest alternate between two series: one particle
walks left 8 cells per visit, the other walks right 24 cells per visit until it meets the particles that sit 30 to
50 cells left of the wall, then walks back left 12 cells per visit. A cluster of wall visits starts when a
right-walking particle gets through to the wall: at step 2,420,280,000 one reached cell −42, and from the next visit
on, every second deep trip reached the wall (cells 3 to 84) for 2.4·10^8 steps. Before that, from 1.17·10^8 and
2.70·10^8 steps, right-walkers stopped at cells −2 and −18. So the rare wall trips are a top carry of the particle
counter: a walker that crosses the whole sea between the counter's last particle and the wall.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/lean/check.sh
python3 holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/py/gen_rules.py > Rules.lean   # regenerate the rules
cd holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF
gcc -O2 -o snap c/snap.c && ./snap 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 3000000 4 > s.txt && python3 py/particles.py s.txt
gcc -O2 -o drun c/drun.c && ./drun 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 1000000000      # the D-runs
gcc -O2 -o deep c/deep.c && ./deep 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 1000000000      # how deep the trips go
gcc -O2 -o twin c/twin.c && ./twin 3000000000                                                  # against the twin
python3 py/lastblock.py                                                                        # the right end against the twin's
gcc -O2 -o lastblock c/lastblock.c && ./lastblock 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 100000000000   # arrivals at the last block
gcc -O2 -o wallvisits c/wallvisits.c && ./wallvisits 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 100000000000
gcc -O2 -o deepest c/deepest.c && ./deepest 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF 2700000000 -1500
gcc -O2 -o inscheck ../../tools/c/inscheck.c && NOEXC=1 ./inscheck 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF A 0 F 1 r 1 1 100000000000   # GoodPair
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 14, history 1 up to width 12, history 2 up to width 10, history 3 up to width 10, LRU history up to width 2 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 1 under the head, 0 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/explainer.html`](../../pages/holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/explainer.html)
- [`pages/holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/proof-status.html`](../../pages/holdouts/1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/proof-status.html)

## For later

A decision needs the particle dynamics as an exact macro machine: the list of particles with the seas between them,
the rule for a deep trip (which particles it passes, how each moves, where it turns), and the collision rules. The
cycle rule in `lean/Rules.lean` is the first entry of that table. With it, the question becomes whether the
rare trips that reach the wall ever find it in a halting shape, which may be a counter-like or Collatz-like
question in its own right.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`](../1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A and exchange left and right; it is this table started in state F, in a mirror

<!-- end of related machines -->
