# 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---

bbchallenge id 12600. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly). Analysed by hand from the generated folder.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1RC | 1RB |
| C | 1LD | 0RA |
| D | 1LA | 0LE |
| E | 0LC | 1LC |
| F | 1LE | --- |

## What it does

**One background, two forms.** After a sweep to the right the tape repeats `0111`; a sweep to the left turns
each `01110111` into `01001111`, and the next rightward sweep turns it back. The four shift rules of these sweeps
are proved (`lean/Rules.lean`).

**A few defects.** Two consecutive end turns:

```
step 394,721,780  right end  (1110)^3460 1^8 0 1^3 0 1^6 (0111)^200 1^17 (0111)^1206 110 1^3 0 1^7 0 1^3 0 1^6 (0111)^74 (1110)^3 1100
step 394,821,133  left end   0 (01001111)^1731 1^5 0100 1^7 (01001111)^100 1^17 (01001111)^603 110100 1^8 0100 1^7 (01001111)^36 ...
```

Four to six short defects (`1^8 0 1^3 0 1^6`, `1^17`, ...) separate long, uneven domains (3460, 200, 1206, 74 copies
here; 1676, 6498, 10, 552, 1018 at step 1.5·10^9). At the left end a block `1^N` grows by about one cell per sweep
while the domain next to it shrinks.

## Halting

F1 is the only halting transition, reached as `1 A>1`. It cannot happen inside a domain; whether a defect ever
produces it is open.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (from `py/rules.py`, kernel): the four sweep rules over the background (`b_right`, `c_right`, `d_left`, `c_left`).
- Computed (`tools/c/triage.c`): no halt in 10^9 steps.

Everything else on this page is heuristic: read off runs of up to 2·10^9 steps (`tools/c/tokrun.c`), not proved.

## The trip rule (25 December 2026)

This is the table of [`1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`](../1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/README.md) started in state E. The rule for one
round trip is proved there for every tape (`lean/Trip.lean`): the list of blocks changes only where the trip turns, and
the trip turns at the same wall until the block in front of it is used up. With it, this start takes 10^47 round trips without a halt
(`c/trips.cpp`, trusted).

## For later

- Write each defect type as a rule for a full sweep (in both directions), to see how far it moves and how it changes
  the domains next to it; with that the run could be accelerated far beyond 10^9 steps.

## Reproduce

```sh
python3 holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/py/rules.py | diff - holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/lean/Rules.lean   # the rules file is current
gcc -O2 -o tokrun tools/c/tokrun.c
./tokrun 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- 400000000 x=0 LR 2000 | tail -4   # the tape each time the head extends it (x is a 0)
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 22, history 1 up to width 22, history 2 up to width 20, history 3 up to width 18, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..7; n = 8 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 1 two left, 1 left, 0 under the head.

## Collision table and halting windows (24 December 2026)

The run is cut into *travel* (a one-cycle shift rule `s> w → w' s>` or its mirror applies, for a word of at most
12 cells) and *collisions* (the steps between two travels). `[A]` is the head in state A, standing on the cell after
the bracket. `tools/defectgas/gencol.cpp` writes `collisions.txt`.

Census of 20,000,000,000 steps from blank tape: 73.290% of the steps are travel, 1,997,581,824 collisions of 18 kinds. Kinds seen by step: 15 by 1e3, 18 by 1e4, 18 by 1e5, 18 by 1e6, 18 by 1e7, 18 by 1e8, 18 by 1e9, 18 by 1e10.

| shift rule | steps a copy | copies crossed |
|---|---|---|
| `C> 1010` → `0111 C>` | 4 | 1,335,607,343 |
| `110 <C` → `<C 101` | 3 | 1,004,526,703 |
| `11 <E` → `<E 10` | 4 | 662,186,213 |
| `C> 100` → `011 C>` | 3 | 331,025,803 |
| `100 <E` → `<E 010` | 3 | 331,018,031 |
| `C> 10110` → `01111 C>` | 5 | 330,624,085 |
| `B> 1` → `1 B>` | 1 | 10,781,010 |
| `C> 10111110` → `01111111 C>` | 8 | 122,793 |
| `C> 1011110` → `0111111 C>` | 7 | 79,628 |
| `A> 001` → `110 A>` | 3 | 45,532 |
| `A> 01101` → `11110 A>` | 5 | 45,501 |
| `00001 <A` → `<A 11010` | 5 | 45,466 |
| `101 <E` → `<E 011` | 3 | 45,076 |
| `C> 101110` → `011111 C>` | 6 | 31,908 |
| `C> 1011111110` → `0111111111 C>` | 10 | 21,642 |
| `C> 10111111110` → `01111111111 C>` | 11 | 21,093 |
| `B> 010` → `101 B>` | 3 | 19,168 |
| `C> 101111110` → `011111111 C>` | 9 | 18,451 |
| `C> 101111111110` → `011111111111 C>` | 12 | 6,005 |
| `0011101 <A` → `<A 1111010` | 9 | 32 |
| `0001110001 <A` → `<A 1101001010` | 12 | 32 |
| `0011110001 <A` → `<A 1111001010` | 12 | 32 |
| `A> 0111101` → `1111110 A>` | 7 | 32 |
| `0001101 <A` → `<A 1101010` | 9 | 1 |
| `A> 011101` → `111110 A>` | 6 | 1 |

| collision | arrives moving | leaves moving | times | first at step |
|---|---|---|---|---|
| `10[C]11` → `[C]1010` | left | right | 673,416,410 | 42 |
| `1[E]0` → `[C]10` | left | right | 662,029,993 | 106 |
| `0[C]11` → `[E]010` | left | left | 331,018,031 | 184 |
| `1[C]11` → `[E]110` | right | left | 330,952,246 | 324 |
| `[C]11` → `0[A]1` | left | left | 45,563 | 21 |
| `10[A]1` → `[E]110` | right | left | 45,500 | 100 |
| `10[C]11` → `[C]1010` (tape end) | left | right | 45,466 | 75 |
| `[C]101` → `01[B]1` | right | right | 13,944 | 6,937 |
| `[B]011` → `[E]110` | right | left | 13,626 | 7,753 |
| `1[C]11` → `[E]110` | left | left | 592 | 128 |
| `[B]00` → `1[C]0` | right | left | 368 | 38 |
| `[A]01` → `1[B]1` | right | right | 33 | 36 |
| `[A]01` → `1[B]1` (tape end) | left | right | 32 | 562 |
| `[B]00` → `1[C]0` (tape end) | right | left | 15 | 6,960 |
| `000[E]0` → `[A]0110` (tape end) | left | right | 2 | 197 |
| `[A]000` → `11[C]0` (tape end) | start | left | 1 | 0 |
| `00[C]0` → `[A]011` (tape end) | left | right | 1 | 5 |
| `[A]000` → `11[C]0` (tape end) | right | left | 1 | 13 |

Exit analysis: 519 possible collisions, 6 halting windows, 0 unresolved cases.

Halting windows: `1[A]1` (1 steps), `110[C]0` (3 steps), `11[D]0` (2 steps), `1100[E]0` (4 steps), `1100[E]1` (4 steps), `[F]1` (0 steps).

The halting windows come from `tools/defectgas/coltree.py`: from each state with a shift rule and every cell unknown, the
run is split whenever an unknown cell is read. Every case ends in a collision or a halt, so the machine halts if and
only if, right after a shift step, the cells around the head match a halting window. Lean (`lean/Collisions.lean`,
generated by `tools/defectgas/gencollean.py`): the shift rules for any number of copies (`sh_*`), the collisions (`col_*`),
the halting windows (`halt_*`) and `halts_iff_window` (halts iff the run reaches the configuration one step before
the halt: state A reads 1 with a 1 on its left).

**Not decided.** With never-visited cells kept apart (`tools/defectgas/cpsmark.py`), halting configurations stay reachable in
the middle of the tape, so the edge argument that works for 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA does not apply here.

## A learned list of forbidden patterns does not settle (25 December 2026)

A search in this machine's own naming, done without knowing of the trip rule above, came to the same picture. An accelerated run on
blocks of 8 cells (3.5·10^35 steps, no halt, checked against a cell-by-cell run up to 1.3·10^10 steps) meets 56 crossing
sequences in its first 10^26 steps. 89,180 configurations with one or two long blocks changed in length did not halt within
200,000 block moves.

The new part is a forward search for a finite list of forbidden patterns that every trip preserves. A word of 8 cells
repeated more than `c` times counts as `c` copies. Each tape without the patterns that leads to a tape with one gives a new pattern. No list
became complete:

| rule for a new pattern | c | patterns when stopped |
|---|---|---|
| the shortest part that no tape of the run has | 2 | 19,451 |
| only from tapes that really halt (nearly always within 13 trips) | 3 | 1,409 |
| the same | 4 | 1,314 |
| also parts of at most 24 cells that no tape of the run has | 3 | 2,648 |
| the same, 32 cells | 3 | 3,400 |
| the same, 40 cells | 3 | 12,171 |

The longest runs took about half an hour, so this shows no convergence, not that no list exists. `c = 2` is too coarse in any case:
a tape with two copies of a word can halt where three or more do not. The program is not in the repository.

## Pages

- [`pages/holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/explainer.html`](../../pages/holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/explainer.html)
- [`pages/holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/proof-status.html`](../../pages/holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/lean/check.sh
```

## Domains and absorbers (14 December 2026)

Observed, not proved (`../F11_SEAS.md`, group C; tools in `tools/seas/`). The head does not sweep the whole tape: in
10^9 steps it comes back to the left end 10,308 times but reaches the right end only 370 times. At a left turn the
tape is a list of domains of `11010011` (and its rotations) between short walls, plus *absorbers*, blocks `1^k` with
k in the hundreds or thousands. In a steady phase the head bounces between the left end and an absorber, and every
round is the same. The left domain gains one word, the domain left of the absorber loses one word, the absorber
grows by 3 cells and the tape by 3 cells on the left (for example 1,622 rounds of exactly 105,487 steps from step
2.117·10^8 to 3.83·10^8). A phase ends when the eaten domain runs out. Then the walls near the turning point are
rewritten and the right end grows. So the domain lengths act as registers, and a halt can only come at a phase
transition. Next: list the transition kinds.

## A long run in Lean: no halt in 10^27 steps (27 December 2026)

`no_halt_27` ([`lean/SpanRun.lean`](lean/SpanRun.lean), `native_decide` with compiled code, `lean/check_spans.sh`): the machine makes
10^27 steps from blank tape without a halt (Lean had 10^15). The tape is a list of irregular spots and of stretches between them,
each one word repeated many times. What the head does at a spot depends only on the spot, the side, the state and a few copies of
the words around it, so each meeting is run once and remembered. When the last meetings repeat the ones before them, the cycle is
run once more with the lengths of the stretches as variables, and then all the cycles that the lengths allow are done at once.

The program is [`tools/lean/TM/Span.lean`](../../tools/lean/TM/Span.lean) and `TM/SpanFind.lean`, `TM/Meet.lean` extended from the pattern `0101...` to any
repeated words. Every move is proved for every machine (`move_ok`, `moveRest_ok`, `jump_more`, `far_sound`, kernel). Only the
choice of the meetings, words and cycles is unproved, and a wrong choice can only make the check fail. A bounded run says nothing
about later steps.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`](../1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`](../1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF/README.md): rename A→E, B→F, C→C, D→D, E→B, F→A and exchange left and right; it is this table started in state F, in a mirror

<!-- end of related machines -->
