# 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE

bbchallenge id 142609, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The machine is a
*sweep counter*: the tape is a row of blocks of `10`s, every sweep adds one 1 to the youngest block (which therefore
counts the sweeps) and makes one small change further left, at a place set by the binary digits of the sweep number,
like a binary counter whose digits are pairs of blocks. Lean proves ten whole-sweep rules for all block lengths and that
the run reaches them; no halt in 1.03·10^11 (103,079,215,104) steps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0RA |
| C | 0LF | 0LD |
| D | 1LE | --- |
| E | 0LC | 0LB |
| F | 1LA | 0RE |

## What it does

**The tape.** At the start of every sweep the head is in state B on the blank cell right of the tape and the tape is

    0^inf (10)^n1 0 (10)^n2 0 ... 0 (10)^nk 1 B>0

blocks of `10`s, each followed by one extra 0, the last ending in a bare 1. The *count* of a block is its number of
1s (n_i, and n_k + 1 for the last). Example (step 12,451): counts 4 2 3 4 0 5 27 12 4 26 (an empty block is two extra
0s side by side).

**The head's moves.** In state C the head runs left over `10`s, shifting every 1 one cell left (C, D, E, B in turn, four
steps per `1010`); in A/B it runs right shifting them back (four steps per `1010`); in the region it works on it
zigzags left, crossing a `1010` in 12 steps (in deeper sweeps 28, 60, ... steps: the zigzag nests).

**One sweep** runs left over the last block, works through a few more blocks and returns. What it does depends only on
the parities of the counts it meets (E even, O odd), read from the right. Proved in Lean for all values (counts written
last first; an inner count is 2y+4 or 2y+5 with y >= 0, the last 2c+5 or 2c+6):

| parities (last \| inner, nearest first) | change of the counts | steps | Lean |
|---|---|---|---|
| E \| O E, E \| O O | +1, +1, -1 | 8c + 16y1 + 76 | `sweep_E_OE`, `sweep_E_OO` |
| E \| E E E, E \| E E O | +1, -1, +2, -1 | 8c + 16y1 + 16y2 + 104 | `sweep_E_EEE`, `sweep_E_EEO` |
| E \| E O E E, E \| E O E O | +1, -1, 0, +2, -1 | 8c + 16(y1+y2+y3) + 148 | `sweep_E_EOEE`, `sweep_E_EOEO` |
| O \| E E E E, O \| E E E O | +1, 0, 0, +1, -1 | 8c + 16y1 + 32y2 + 16y3 + 168 | `sweep_O_EEEE`, `sweep_O_EEEO` |
| O \| E O O E | +1, 0, 0, +1, -1 | 8c + 16y1 + 32y2 + 16y3 + 200 | `sweep_O_EOOE` |
| O \| E E O E E | +1, 0, 0, -1, +2, -1 | 8c + 16y1 + 32y2 + 16y3 + 16y4 + 212 | `sweep_O_EEOEE` |

A symbolic search over all parity patterns of up to seven blocks (`bbtools.symtm`, script in `py/gen_rules.py`'s
style) gives the same two shapes at every depth: a *move* (one block +1, its left neighbour -1) or a *split* (one
block -1, a block further left +2 and its left neighbour -1, with odd blocks in between skipped).

**The emergent behaviour: a binary counter of block pairs.** Number the blocks from the right, the last being block 0,
and let n be the sweep number (the count of the last block). In the 31,158 sweeps of the first 2·10^9 steps, apart
from a handful where the number of blocks changes, every sweep was a move M_k (block 2k+1 +1, block 2k+2 -1) or a split
S_k,j (block 2k+1 -1, block 2k+2+j +2, block 2k+3+j -1), where **k is the number of trailing zeros of n in binary**:

| n | change |
|---|---|
| 1 mod 4 | M_0 |
| 3 mod 4 | S_0,j |
| 2 mod 4 | M_1 or S_1,j |
| 4 mod 8 | M_2 or S_2,j |
| 2^k · odd | M_k or S_k,j |

(frequencies 7789 M_0, 3894 S_0,0, 3893 M_1, 1948 S_1,0, 1946 S_0,1, 1946 M_2, ...). So the pair of blocks 2k+1, 2k+2
is the k-th binary digit of the counter, touched half as often as the pair before; a split hands a 1 further left like
a carry, and the near-right blocks cycle through a few values (3/4, 12-14, 23-27, ...). When a carry gets to the left
end, a few new blocks of 3s and 4s appear there; the sweeps that reached the leftmost 1 were 2, 3, 4, 6, 7, 8, 10, 12, 16, 32, 48, 64, 160, 192, 448, 1472, 1984, 2496, 3008, 3520, 11712, 28096, 60864 and 126400 (none more up to sweep 226,517). The number of
blocks grows very slowly (22 after 4.6·10^6 steps, 38 after 3.2·10^10).

**Where it can halt.** The only halting transition is D1: C, running left, erases a 1 and moves onto another 1. Over
runs of `10` this never happens and no sweep rule above does it. A halt needs a sweep over short blocks (counts below
4, including empty blocks) or a carry arriving at the left end to put two 1s side by side in front of C.

## One halting question with 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE (9 December 2026)

**Proved in Lean (kernel, no conditions): this machine halts from blank tape if and only if
1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE does** (`halts_iff_partner`, `holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/Shield.lean`). This machine is that table started in E, in a
mirror. The two runs differ by the word `01010101`: one short block of background next to the long growing block is 8 cells shorter here. Cut at a fixed cell just past that short block, the part of the tape holding the two blocks takes only 26 pairs of forms in the two runs, and every visit of the head from the rest of the tape gets the same answer from both, whatever the rest holds; so the rest of the tape, where the irregular part of the run is, sees the same run in both. Details in that machine's README.

**Coq version (9 December 2026).** The same theorem is proved for busycoq in `../1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/coq/Eqv_F11Shield.v`
(`F11Shield.eqv : halts tm c0 <-> halts tm' c0`; closed under the global context, about 3 s with Coq 8.20.1,
coqchk OK). It is on the fork branch `claude/project-thread-o3atyc` of fractal-geometry-explorer/busycoq
(fork PR 7); submitted upstream as ccz181078/busycoq#142 (9 Dec 2026). The maintainer merged a shorter version the same day:
[`verify/Eqv_F11ShieldShort.v`](https://github.com/ccz181078/busycoq/blob/BB6/verify/Eqv_F11ShieldShort.v) (commit [20f5933](https://github.com/ccz181078/busycoq/commit/20f59334d93f682ee02771ae2605949a3a9b5372)), which checks each shield
visit with busycoq's symbolic return checker (`vsideRL_es`) instead of a custom simulator. Check: `sh coq/build.sh /path/to/busycoq` in the
first machine's folder.

## Status (27 December 2026)

Open. Lean, kernel: ten whole-sweep rules for every block length, one halting question with `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`, and the fixed signal of the growing side (`lean/Signal.lean`). Computed: no halt in 1.03·10^11 steps; the irregular side alone ran 10^11 steps without a halt. Measured: periods of the crossings double with depth (see *The growing side only sends a fixed signal*). Conjecture, supported by exhaustive tests: a tape whose gaps between 1s are all 2 or 3 never halts (see *A simple class of tapes*). Missing: a proof of that conjecture, or a rule for one level of the period doubling.

## Status and evidence

**Lean, kernel** (`lean/Rules.lean`, written by `py/gen_rules.py` with `bbtools.symtm.prove`): the ten whole-sweep
rules of the table, for every value of the counts and every tape left of the blocks involved.

**Lean, `native_decide`** (`lean/Reach.lean`, written by `py/gen_reach.py`): `reach_2183`, from blank tape the machine
reaches the sweep start with counts 27, 12, 4, 10 after 2,183 steps; `sweep_2367`, the next sweep is `sweep_E_EEO`.
`lean/Blank.lean`: `step_none_iff` (halting = D1), no halt in 10^4 (kernel) and 10^7 (`native_decide`) steps.

**Computed (trusted)**: `c/sweeps.c` runs 1.03·10^11 (103,079,215,104) steps (226,517 sweeps) without a halt, printing the sweeps that reach the
leftmost 1.

**Heuristic**: the binary-counter description above (checked on 31,158 sweeps, not proved for all).

**Open**: whether the machine halts. A proof of non-halting would need (1) the sweep rules for every parity pattern
(an induction over the skipped blocks, the same two shapes at every depth), (2) the rules for short blocks and for the
left end, and (3) an invariant showing that the counter never produces a short-block pattern that halts.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/lean/check.sh
python3 holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/py/gen_rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/py/gen_reach.py      # rewrites lean/Reach.lean
gcc -O2 -o sweeps holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/c/sweeps.c && ./sweeps 103079215104
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Rules.lean` | ten whole-sweep rules (generated by `py/gen_rules.py`) |
| `lean/Reach.lean` | blank tape to the first generic sweep (generated by `py/gen_reach.py`) |
| `c/gaps.cpp` | runs every tape with a given set of gaps |
| `c/blocks.cpp` | block lists at the sweep starts |
| `py/right_rules.py`, `c/learn_right.cpp` | the automaton of the tested rules, and a search that refines it from false paths |
| `py/sweep_rule.py` | one left sweep as a function, and the random test of the rule for the right half |
| `c/sweeps.c` | plain simulator counting sweeps, reporting left-end sweeps |

## The growing side only sends a fixed signal, and periods double with depth (26 December 2026)

**Proved** (`lean/Signal.lean`, kernel, written by `tools/signal/gen_signal.py`): list the head's crossings of the gap between the cells -1 and 0,
each with its direction and state. After at most one crossing the list repeats the same 4 crossings for as long as the head keeps coming back.
The right side is a repeated word `0101` with fixed ends, and it gains one copy in each period. So the whole question lies in the left side,
which gets a known input. This does not decide halting.

**Computed.** `tools/signal/half.cpp` therefore simulates the left side alone. It ran 10^11 steps on that side without a halt: 72,214,711 crossings, with only
673 cells in use. The full run needs about 3·10^15 steps to get there (estimated from the growth of the right side, not counted).

**Measured** (`tools/signal/depth.cpp`, 2·10^8 steps on the irregular side). The crossings of every deeper gap become periodic too, at every depth
down to about 310 cells, and the period doubles again and again. For `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`, depth in cells from the start gap:

| depth | 8 | 41 | 92 | 118 | 137 | 160 | 171 | 245 | 268 | 309 |
|---|---|---|---|---|---|---|---|---|---|---|
| period | 16 | 32 | 64 | 256 | 512 | 1,024 | 2,048 | 8,192 | 16,384 | 131,072 |

This is the binary counter of the sweeps seen from a fixed place. Once a gap is periodic, the cells next to it repeat their behaviour, so a
halt can only come from the part that has not settled yet, at the far end. The depths at which the period doubles follow no pattern found so far.

**Not enough for a proof.** Closed sets of crossing histories (all cells treated alike) reach a halt for histories of 8 to 48 crossings and run
out of room at 64. What is missing is a rule for one level: how a part with period p answers so that the next part gets period 2p, whatever
the block lengths, and what happens at the far end when a new level starts. `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`
has the same picture.

## Many sweeps at once: no halt in 10^151 steps (28 December 2026)

**Proved** (`lean/FarRun.lean`, `native_decide`, about 3 minutes and 7 GB): no halt in the first 10^151 steps. Before, the longest run in
Lean had 10^13 steps.

**How.** The growing side sends the head back in D and B by turns (`sends` in `lean/Far.lean`, with its number of steps), so the irregular side gets a
word of states that is known in advance. That side is cut into stretches of 12 to 36 cells.

- For each stretch a table says in which state the part behind it returns the head. With the table, the stretch alone turns the word it gets
  into a word for the part behind. That word goes to the next stretch, which also checks the table.
- A word is a tree whose equal parts are shared, and what a stretch does with a part is remembered. The words repeat themselves so much that
  2^250 rounds need only a few million nodes and about 6,000 cells of tape.
- Where a table fails, the word is halved down to one entry. The single entry is followed step by step, and the table is changed. A stretch whose table
  changes too often is joined to the next one. For 2^100 rounds this happens at some 330 entries.

The general part is `tools/lean/TM/Cascade.lean`, for any machine: `Resp` (a half line answers a word), `exec` (a whole word, with its proof) and
`rounds` (both sides together, in steps of the machine). `tools/signal/cascade.cpp` is the test program: its tape after 2^6, 2^10, 2^14 and 2^17
rounds is the one of a plain simulation, and it goes to 2^241 rounds in 66 seconds without a halt.

**What it does not give.** This is a longer run and not a proof that the machine never halts. New stretches at the far end keep changing the
tables, about three times for each doubling of the number of rounds.

**Late halts look rare (measured).** The same program ran 2,000 changed copies of the tape after 10^6 steps: its last 25 or 60 cells were replaced
by 1s at random distances of 2 and 3 cells, with 0, 5 or 20 percent of distances 4 and 5. None halted. 1,870 were followed for 2^24 rounds; the other
130 were given up earlier because they need too many single steps. With fully random cells at the far end nearly every tape halts within 40 rounds.
So the tapes that the run makes are far from the ones that halt, which speaks for a rule that nobody has found yet.
(`ALTER=500:60:0.05:2 ./cascade 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE L 24 1e6 2`.)

**No closed set found with labelled gaps (28 December 2026).** By the proved signal the machine never halts if its left half, blank at the start and
entered in D and B by turns, never halts. `tools/signal/labels.cpp` looked for a closed set of tapes of that half alone. Each gap between
two cells gets a label, and two neighbouring cells only have to agree on the label of their common gap. Trusted computation, no proof:

- labels that are a finite automaton on the list of crossings: with up to 3 labels for each direction of the last crossing none works (a complete search
  with a SAT solver, script not kept);
- labels that keep the last crossings with long repeats shortened (counts kept modulo 1, 2 or 3): each of the settings that finished meets a halt;
- the same together with the cells beyond the gap, shortened in the same way: smaller settings meet a halt within 95 million facts. The four
  largest had met none when they ran out of room at 190 million facts, and their lists were still growing.

The halts are false paths: at the end the head meets `11` in phase C ("The sweep rules" below), which the run has never been seen to do. Finer labels
only make the false paths longer (80 to 1,300 facts one after the other). So the labels miss how the two sides of a gap depend on each other far away.

## A simple class of tapes that never halted in tests (26 December 2026)

Read the tape as the gaps between neighbouring 1s: 2 inside a block, 3 between two blocks. At many sweep starts of the real run every gap is 2 or 3
(sweep 1,472, for example). `c/gaps.cpp` puts **every** word of gaps of a given length in front of a growing block of 20 or 21 copies and runs it:

| gaps allowed | word length | steps each | tapes | halted |
|---|---|---|---|---|
| 2, 3 | 12 | 10^6 | 8,192 | 0 |
| 2, 3 | 8 | 10^7 | 512 | 0 |
| 2, 4 | 12 | 10^5 | 8,192 | 0 |
| 2, 3, 4 | 6 | 10^6 | 1,458 | 210 |
| 2, 3, 5 | 6 | 10^6 | 1,458 | 364 |
| 1, 2 | 8 | 10^5 | 512 | 420 |

**Conjecture: a tape whose gaps are all 2 or 3 never halts.** It would settle this machine and `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`,
because the real run reaches such a tape. It needs no knowledge of the exact block lengths, so it is a better target than the counter itself. A gap of
4 does appear later in runs from such tapes, so a closed set of tapes has to say where a 4 may stand; allowing it anywhere is wrong (fourth line).

`c/blocks.cpp` prints the block lists. The blocks near the growing one settle for good (3 13 25 9 3 9 11 5 33 3 11 13 ..., each within 2), and only the
far end is rearranged. The head reached a new farthest cell at sweeps 3,519, 11,711, 28,095, 60,863, 126,399, 388,543, 650,687 and so on.

### The sweep rules, and a rule for the right half (27 December 2026)

Write both halves as distances between neighbouring 1s. The head turns on the right at `00` and starts a left sweep in state E. The sweep is in one of
two phases, E or C, each time it stands on a 1, and looks at the distance to the next 1:

- phase E: a distance 2 is passed and the phase becomes C; any other distance turns the head;
- phase C: a distance 2 is passed and the phase becomes E; a distance 3 is passed and the phase stays C; a distance 1 **halts**; 4 or more turns the head.

So the machine halts only if a left sweep meets `11` in phase C. `11` is made on the left when phase E meets a distance 5, and in every test it was met
again in phase E, where it is harmless. `py/sweep_rule.py` has the sweep as a function; it agrees with the machine on 20,000 random tapes (3,581 of them halt).

**Rule for the right half, tested and not proved.** At the start of every left sweep the right half begins with `101`, uses only the distances 1, 2
and 3, and never has a 1 directly after a 1 or a 3 (and it is not an even number of 2s when the left half starts with `00`). The test starts from left
halves with distances 2 and 3, and after every sweep swaps the right half for a random one that obeys the rule and has the same first J distances
(480,000 sweeps a line):

| J | halts | times the rule broke |
|---|---|---|
| 0 | 10 | 0 |
| 1 | 12 | 0 |
| 2 (two seeds) | 0 | 0 |

**Why this is not a proof yet.** The left half can be kept exact and the right half replaced by a finite automaton. Thirty automata built from the
rule, with up to 7,357 states, do not close. The shortest false path to a halt grows from 22 to 607 steps as they get finer, and the longest ones use the
parity of the number of 2s between two 1s far from the head. For left halves with n distances before a `11` or a 5, right halves of up to 7 distances
fall into 4, 4, 5, 14, 30 and 71 classes for n = 0 to 5, so no small automaton can hold for every left half. What is missing is a statement that links
the parities on the two sides.

### Two parity facts, and automata learned from false paths (27 December 2026)

Both facts are tested, not proved.

1. **When a distance 5 is dangerous.** Let a left sweep reach a distance 5 in phase E after an even number of 2s. Take the right half up to its first
   distance 3 (or its end) and split it at the distances 1; this gives runs of 2s. The machine
   then halts within two sweeps if the first run is even, the last is even and all between are odd, or if there is only one run and it is odd (a run can
   be empty). On every other right half it did not halt in 300 sweeps. Checked on all right halves of up to 8 distances that obey the rule above, with 6 random left halves each.
2. **Parities behind the first part.** Between two distances 3, a stretch of 2s only has even length. After the last 3, a stretch of 2s only has odd
   length. There was no exception in 6,076,000 sweeps, and none inside the sweeps of 150 runs of 4,000 steps.

`c/learn_right.cpp` starts from the automaton of these rules (`py/right_rules.py`), looks for the shortest false path to a halt, and splits the class that
causes it. Starting with 1,016 states, the shortest limit on the left half at which false paths appear is 24 cells; without fact 2 it was 20, and without
any rule 14. The search does not stop: it needs 2 extra tests for 24 cells, 16 for 26 cells and more than 150 for 28 cells. The false paths depend on the
parities of several parts of the right half at once, and each new part gives more classes. Learning the left half with the right half exact
does worse (2,000 tests for 12 cells). So an automaton for one half with the other half exact is probably not the right form of proof here.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 20, history 2 up to width 24, history 3 up to width 22, LRU history up to width 22 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 1 two left, 1 left, 0 under the head; E with 1 two left, 1 left, 0 under the head.

## Pages

- [`pages/holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/explainer.html`](../../pages/holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/proof-status.html)

## For later

Make the counter exact: describe the sweep as a finite transducer on the parity sequence of the blocks (the symbolic
search in the style of `py/gen_rules.py` already shows the two shapes at every depth), prove the families with an
induction over the skipped odd blocks, add the short-block and left-end cases, and then look for an invariant of the
block pairs (they cycle through few values near the right end) that excludes two adjacent 1s in front of C.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other's, even up to a shift of the tape. But it is proved that the two halt together or not at all: the part of the tape left of a fixed cell (the long growing block and the short block that holds the one extra word) answers every visit of the head in the same way in both runs, whatever the rest of the tape does (Lean: `halts_iff_partner`, `holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/Shield.lean`). So these two are one halting question.

- [`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`](../1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/README.md): rename A→E, B→F, C→C, D→A, E→B, F→D and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
