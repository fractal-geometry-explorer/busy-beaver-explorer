# DeepMind's halting shapes against our near misses

*Written by `tools/outside/halt_shapes/page.py`; edit `verdicts.json` there, not this file.*

DeepMind's files name tapes that halt. For 338 machines there are 777 statements that say only that. 703 of them, on 321 machines, were turned into **halting shapes**: a state, the cell under the head and a few cells on each side, from which the machine halts whatever else is on the tape. Here they are compared with the two lists of near misses kept here: the conditions in [`ONE_LEMMA_AWAY.md`](ONE_LEMMA_AWAY.md) and the machines in [`HALT_SIDE.md`](HALT_SIDE.md). Each machine's own shapes are in its `OUTSIDE.md`.

## Result

- **One match closed a gap.** For [`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`](1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/OUTSIDE.md) it is now proved in Lean that the machine halts from blank tape if and only if B meets 0 0 1. Before, "there is no other way in" rested on reading the table.
- **No machine is decided.** On the other 74 board entries with such statements the shapes are the last moves of a halt our reduction already describes, or examples that warn against a kind of proof, or do not touch the missing piece. The reason is given for each entry below.
- **6 entries carry a warning**: DeepMind shows that tapes of the right form do halt, so only the sizes that occur in the run can prove the condition.
- **Untouched tape.** 65 of the 75 machines that can only halt on untouched tape have shapes. Every one of these shapes can stand at the end of the tape where a halt is possible, so none is ruled out.
- **For 267 of the 321 machines the shapes are complete**: a backward search from the undefined transition shows that every halt passes one of them. To hunt for a halt, or to rule one out, it is enough to look for these shapes.
- **No run reached a shape** in its first 3·10^8 steps. 1,457 of the 2,401 shapes followed were missed by a single cell. That is common and not a sign of a near halt: most shapes have only one to four cells beside the head. For 530 shapes of two or more cells it was always the same cell that was wrong, which makes that cell a candidate for a small lemma.

## How sure this is

- Lean: only the theorem in the first point. Everything else is computation.
- A shape comes from running a tape, so "this shape halts" is checked by direct simulation. In 607 statements every sampled tape halts. In the other 96 a hypothesis was dropped because Lean could not decide it on samples; the tapes that do not halt were discarded.
- A statement about a whole family of tapes gives only the members that were sampled (up to 200), so its longer shapes are missing.
- 74 statements gave no tape; they are named in the machines' `OUTSIDE.md`.
- The closest approach was measured for the 30 shortest shapes of each machine with at most 60 cells a side.

## Board entries

Entries of the "one lemma away" board on which at least one machine has such a statement. "Complete" counts the machines whose shapes are complete.

### Used in a proof (1)

| entry | tier | machines | complete | what the shapes give |
|---|---|---|---|---|
| The parity law of the 0-runs | lemma | [`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`](1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/OUTSIDE.md) | 1 of 1 | DeepMind's shapes are complete: every halt passes one of them. That pointed at the one step here that rested on reading the table, and it is now a Lean theorem (`halts_blank_iff_B`, `lean/OnlyWayIn.lean`): the machine halts if and only if the run reaches B> 0 0 1. The parity law itself is untouched. |

### Same as our halts-iff (37)

Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

| entry | tier | machines | complete |
|---|---|---|---|
| The 3-adic phase orbit never reaches a halt | orbit | [`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`](1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA/OUTSIDE.md) | 1 of 1 |
| The zone never reaches the right end | orbit | [`1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`](1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/OUTSIDE.md) | 1 of 1 |
| Antihydra | orbit | [`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`](1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA/OUTSIDE.md) | 0 of 1 |
| N is a power of two at a super step | orbit | [`1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`](../bb6-1RB1RA_1RC1LB/OUTSIDE.md) | 1 of 1 |
| A Euclid coincidence | orbit | [`1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA`](1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/OUTSIDE.md) | 1 of 1 |
| A carry of value 2^t - 1 or 2^t - 2 at the end | orbit | [`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`](1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/OUTSIDE.md)<br>[`1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`](1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF/OUTSIDE.md)<br>[`1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD`](1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/OUTSIDE.md) | 3 of 3 |
| A power of two reaches the left end | orbit | [`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`](1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/OUTSIDE.md) | 1 of 1 |
| The recursion G meets G(4) before G(6) | orbit | [`1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`](1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/OUTSIDE.md) | 1 of 1 |
| DeepMind's map visits m = 3b + 1 | orbit | [`1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---`](1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---/OUTSIDE.md) | 0 of 1 |
| A zigzag starts on a halting row | orbit | [`1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`](1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/OUTSIDE.md) | 1 of 1 |
| n + 2 a power of two | orbit | [`1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB`](1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB/OUTSIDE.md) | 0 of 1 |
| p + 3 a power of two | orbit | [`1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`](1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/OUTSIDE.md) | 0 of 1 |
| F10's halving map reaches a critical frame | orbit | [`1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`](1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/OUTSIDE.md)<br>[`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`](1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA/OUTSIDE.md)<br>[`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`](1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA/OUTSIDE.md) | 2 of 3 |
| Unary blocks used up together | orbit | [`1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`](1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/OUTSIDE.md)<br>[`1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB`](1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB/OUTSIDE.md)<br>[`1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`](1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/OUTSIDE.md) | 2 of 3 |
| A term D_k is a power of two | orbit | [`1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`](1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD/OUTSIDE.md) | 1 of 1 |
| A phase ends in the halting residue | orbit | [`1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`](1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA/OUTSIDE.md) | 0 of 1 |
| The fold map reaches a halt | orbit | [`1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`](1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB/OUTSIDE.md)<br>[`1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`](1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB/OUTSIDE.md) | 2 of 2 |
| The base 31/10 walk runs out at the wrong place | orbit | [`1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA`](1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/OUTSIDE.md) | 1 of 1 |
| A halting odd pool without a bracket | orbit | [`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`](1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE/OUTSIDE.md) | 1 of 1 |
| A reset with 2u = v | orbit | [`1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC`](1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC/OUTSIDE.md) | 0 of 1 |
| The orbit of 1 hits a threshold | orbit | [`1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`](1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/OUTSIDE.md) | 0 of 1 |
| An overflow lands on (d, M, 2^(d+1) + 1) | orbit | [`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`](1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/OUTSIDE.md) | 1 of 1 |
| Z_k with k odd and n = 12k + 9 | orbit | [`1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`](1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/OUTSIDE.md) | 1 of 1 |
| The counter a runs out | orbit | [`1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB`](1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB/OUTSIDE.md) | 0 of 1 |
| Three- and four-counter budgets | orbit | [`1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA`](1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA/OUTSIDE.md)<br>[`1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`](1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE/OUTSIDE.md) | 0 of 2 |
| Small reductions to a two- or three-number orbit | orbit | [`1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`](1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE/OUTSIDE.md)<br>[`1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`](1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---/OUTSIDE.md)<br>[`1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB`](1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/OUTSIDE.md)<br>[`1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC`](1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC/OUTSIDE.md)<br>[`1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`](1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA/OUTSIDE.md)<br>[`1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`](1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB/OUTSIDE.md)<br>[`1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD`](1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/OUTSIDE.md)<br>[`1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC`](1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC/OUTSIDE.md)<br>[`1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE`](1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE/OUTSIDE.md)<br>[`1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD`](1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD/OUTSIDE.md)<br>[`1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`](1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/OUTSIDE.md)<br>[`1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`](1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/OUTSIDE.md)<br>[`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`](1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/OUTSIDE.md) | 4 of 13 |
| E(x, 0) or E(x, 1) | orbit | [`1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE/OUTSIDE.md)<br>[`1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE/OUTSIDE.md)<br>[`1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE/OUTSIDE.md) | 0 of 3 |
| Event maps with a counter run-out | orbit | [`1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`](1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/OUTSIDE.md)<br>[`1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`](1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF/OUTSIDE.md)<br>[`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`](1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC/OUTSIDE.md)<br>[`1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`](1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC/OUTSIDE.md)<br>[`1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`](1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE/OUTSIDE.md)<br>[`1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`](1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD/OUTSIDE.md)<br>[`1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`](1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/OUTSIDE.md) | 4 of 7 |
| Epoch maps that halt when m runs out | orbit | [`1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`](1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/OUTSIDE.md)<br>[`1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC`](1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/OUTSIDE.md)<br>[`1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD`](1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD/OUTSIDE.md) | 1 of 3 |
| A push run starts at a + 3 = 2^m | orbit | [`1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/OUTSIDE.md) | 1 of 1 |
| A first block reaches 1 | orbit | [`1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/OUTSIDE.md) | 1 of 1 |
| DeepMind's map reaches A(a, a) | orbit | [`1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC`](1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/OUTSIDE.md) | 0 of 1 |
| A 4/3 round map reaches a halting tail | orbit | [`1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD`](1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/OUTSIDE.md) | 1 of 1 |
| The clock-and-word phase map reaches a halt | orbit | [`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`](1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF/OUTSIDE.md)<br>[`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`](1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD/OUTSIDE.md) | 2 of 2 |
| The token map stops at a parity defect | orbit | [`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF`](1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/OUTSIDE.md)<br>[`1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`](../bb6-1RB0LF_1RC0LB/OUTSIDE.md) | 2 of 2 |
| A jump leaves an unsafe remnant | orbit | [`1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`](1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE/OUTSIDE.md) | 1 of 1 |
| No overflow stream reads 10111 before the room runs out | orbit | [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/OUTSIDE.md) | 1 of 1 |

### Already in our reduction (13)

| entry | tier | machines | complete | what the shapes give |
|---|---|---|---|---|
| A long P2 never carries through every counter level | lemma | [`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/OUTSIDE.md) | 0 of 1 | The shape is a tape 4 steps before the halt. Our theorems follow the halt much further back, to a +3 that carries through the whole counter, so the shape adds nothing. |
| Every overflow cycle lands on another block list | lemma | [`1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`](1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/OUTSIDE.md)<br>[`1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`](1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD/OUTSIDE.md) | 2 of 2 | Their families are the last sweeps before the halt, with odd runs at the head. Our Lean overflow laws already cover every run up to 14, which is more. |
| No round's cascade halts at the word's right end | lemma | [`1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`](1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---/OUTSIDE.md)<br>[`1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`](1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/OUTSIDE.md)<br>[`1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`](1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/OUTSIDE.md) | 2 of 3 | The shapes 1 1 1 and 1 1 1 1 at C are the word our visit law already names. They give no reason why the cascade misses the end of the word. |
| The Pascal bulk never sends 303 copy bits in a row | lemma | [`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`](1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD/OUTSIDE.md)<br>[`1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`](1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC/OUTSIDE.md) | 2 of 2 | Their shapes are the words our zone automaton stops on. The open part is how many copy bits the bulk sends in a row, and no shape speaks about that. |
| RoundGood: six start-twin pairs | orbit | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/OUTSIDE.md)<br>[`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---/OUTSIDE.md)<br>[`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/OUTSIDE.md)<br>[`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---/OUTSIDE.md)<br>[`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---/OUTSIDE.md)<br>[`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---/OUTSIDE.md)<br>[`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---/OUTSIDE.md) | 12 of 12 | The shape is where the machine started in A halts. Our pair theorem already treats it as the halting case; RoundGood is about earlier moments, where the two runs differ. |
| F05 twin windows: ten pairs | pair | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---/OUTSIDE.md)<br>[`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---/OUTSIDE.md)<br>[`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---/OUTSIDE.md)<br>[`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---/OUTSIDE.md)<br>[`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---/OUTSIDE.md)<br>[`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---/OUTSIDE.md)<br>[`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---/OUTSIDE.md)<br>[`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---/OUTSIDE.md)<br>[`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---/OUTSIDE.md)<br>[`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---/OUTSIDE.md)<br>[`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/OUTSIDE.md)<br>[`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---/OUTSIDE.md)<br>[`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---/OUTSIDE.md)<br>[`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---/OUTSIDE.md) | 17 of 20 | Already used: `lean/Twin.lean` of each pair counts a 1 left of D as a halt of both machines. The board's condition was written more strictly than the proof needs: a 1 left of D does not have to be excluded. The board text is corrected. |
| The head never meets the dangerous block in the bouncing phase | lemma | [`1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`](1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA/OUTSIDE.md)<br>[`1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`](1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/OUTSIDE.md)<br>[`1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF/OUTSIDE.md)<br>[`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB/OUTSIDE.md) | 4 of 4 | The shape is the halting word our reduction already ends in. It gives no reason why the run avoids it. |
| No left tape leads to a halt | lemma | [`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`](1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/OUTSIDE.md) | 1 of 1 | Our theorem names the exact word on which the machine halts. Their shapes are the last 1 to 11 steps before a halt. |
| Every fork is safe | lemma | [`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`](1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/OUTSIDE.md)<br>[`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`](1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/OUTSIDE.md) | 2 of 2 | Their shapes are the last steps before a halt. Our `halt_needs_fork` and `halt_needs_word` name a necessary shape further back. |
| The game on two lists never stops | lemma | [`1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---`](1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---/OUTSIDE.md)<br>[`1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---`](1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---/OUTSIDE.md)<br>[`1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---`](1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---/OUTSIDE.md)<br>[`1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---`](1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---/OUTSIDE.md) | 4 of 4 | Their two shapes are the last 2 and 6 steps before the halt, and our game already stops exactly on its bad patterns. |
| No turn at the left end faces a dead word | lemma | [`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`](1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/OUTSIDE.md)<br>[`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`](1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/OUTSIDE.md) | 2 of 2 | Their shapes are the last steps before a halt. Among them are short tapes with three 0s right after 1 0 pairs, the form of the dead words in our `halts_iff`. |
| The odd token at the right end does no harm | nearly | [`1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA`](1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/OUTSIDE.md)<br>[`1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`](1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/OUTSIDE.md) | 2 of 2 | Their shapes are the last 2 to 5 steps before a halt, and our token models already give the exact halting conditions. |
| The head never comes back to the right end | nearly | [`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`](1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/OUTSIDE.md) | 1 of 1 | All shapes stand at the right end of the tape, as our theorem says they must. How deep the trips go is not in them. |

### End of a case we reduce to (7)

| entry | tier | machines | complete | what the shapes give |
|---|---|---|---|---|
| The counter is never exactly 2^(B-1) at a one-block anomaly | orbit | [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---/OUTSIDE.md) | 1 of 1 | Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there. |
| No inside 000 in the (1110)^n particle system | orbit | [`1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`](1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/OUTSIDE.md)<br>[`1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`](1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC/OUTSIDE.md)<br>[`1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`](1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---/OUTSIDE.md) | 3 of 3 | The shape is the halting word our reduction already ends in. It gives no reason why the run avoids it. Their shapes are the pattern 0 0 0 (1 0 0 for the third machine) and the same pattern met 7 steps later at the end of a runner. |
| No block of zeros gets a halting size | orbit | [`1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD`](1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/OUTSIDE.md)<br>[`1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`](1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/OUTSIDE.md)<br>[`1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`](1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE/OUTSIDE.md) | 3 of 3 | The shape is only the last step before the halt. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there. |
| The wall counter y returns to 0 off a multiple of 3 | orbit | [`1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`](1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---/OUTSIDE.md) | 0 of 1 | Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there. |
| Base-5 wall counters: two mergers close together | orbit | [`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`](1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/OUTSIDE.md) | 1 of 1 | Their shapes are the last sweep over a solid wall. No halts-iff onto the merger condition is proved here, and the shapes do not give one: they say nothing about how two mergers make such a wall. |
| Hole-wandering blocks: the arithmetic machine stays in its domain | orbit | [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/OUTSIDE.md)<br>[`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE/OUTSIDE.md) | 2 of 2 | The shapes are the last two steps before the halt. Our proof needs three events in a row much earlier; no shape reaches back that far. |
| The up/down counters' rebuild walk always stops below the top | orbit | [`1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`](1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---/OUTSIDE.md)<br>[`1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`](1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/OUTSIDE.md) | 1 of 2 | For the second machine the shape is the last 3 steps before the halt; the other one was not decoded. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there. |

### Shows that form alone cannot prove it (6)

| entry | tier | machines | complete | what the shapes give |
|---|---|---|---|---|
| No lone 1 is born in the rule-102 bulk | orbit | [`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`](1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/OUTSIDE.md) | 0 of 1 | These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. Here all their shapes hold 1 0 0 at the head, the hole that our halts-iff names. |
| Every change of stage returns to the stage layout | lemma | [`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`](1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/OUTSIDE.md)<br>[`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/OUTSIDE.md)<br>[`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---/OUTSIDE.md)<br>[`1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`](1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/OUTSIDE.md)<br>[`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA/OUTSIDE.md) | 5 of 5 | These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. They confirm that a change of stage has to be followed on real tapes. |
| Translated counters: the higher level | nearly | [`1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`](1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/OUTSIDE.md) | 1 of 1 | The first shapes, 1 0 0 1 at C with whole blocks before it, are the known halting word. Longer members show that a gap of exactly the wrong length halts, which fits our finding that no invariant may forget gap lengths. |
| No rebuild next to an empty block | nearly | [`1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`](1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---/OUTSIDE.md) | 1 of 1 | These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. What makes an empty block is not in them. |
| The long unit never runs out | lemma | [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/OUTSIDE.md) | 0 of 1 | These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. Their five shapes are the last unit with 3, 2 or 1 1 left, which is what `halt_needs_short` excludes. |
| The stage pair never meets 000 1 in state D | pair | [`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA/OUTSIDE.md) | 1 of 1 | These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. The stage pair has a proved joint tape language; the shape 1 D> 1 is a halt of both machines, not the window 0 0 0 D> 1 that is open. |

### Does not touch the missing piece (5)

| entry | tier | machines | complete | what the shapes give |
|---|---|---|---|---|
| Two global events | nearly | [`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`](1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/OUTSIDE.md) | 1 of 1 | The shape is the last step before the halt. The two missing facts are about growth over the whole run. |
| Nested counter: a closed set of round templates | nearly | [`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`](1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/OUTSIDE.md) | 1 of 1 | Their shapes are single last stages of a halt, of the kind `wall_halts` already proves for all lengths. What is missing is a closed set of round templates. |
| A Long49-style counter behind doublers | nearly | [`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`](1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/OUTSIDE.md) | 1 of 1 | One shape holds 0 1 1 0, the damaged doubler. The missing piece is a lower bound on how often the counter is called. |
| Every overflow excursion returns to the between-overflow invariant | nearly | [`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/OUTSIDE.md) | 1 of 1 | The shape is the halting transition itself. |
| No wall runs into a frozen 01 wall | nearly | [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/OUTSIDE.md) | 0 of 1 | The shape, A> 1 1, is one step before the halt, and other ways to halt exist beside it. That a halt needs a frozen 01 wall still rests on simulation. |

### No tape obtained (6)

| entry | tier | machines | complete | what the shapes give |
|---|---|---|---|---|
| No anomaly with a gap 3q pending, and no word-end collision with too much fuel | orbit | [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/OUTSIDE.md) | 0 of 1 | The statement speaks about their step function on an index we could not sample. By its text it only repeats that the machine halts where their map stops. |
| The orbit of 4 lands on 5·2^k - k - 6 | orbit | [`1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE`](1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE/OUTSIDE.md) | 0 of 1 | No tape could be sampled. Their rules 4 and 5 are the two stops of the map, which our halts-iff already covers. |
| The two binary counters reach a corner | orbit | [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/OUTSIDE.md)<br>[`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---/OUTSIDE.md)<br>[`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/OUTSIDE.md)<br>[`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---/OUTSIDE.md) | 0 of 4 | No tape could be sampled. By their text the statements say that the two overflow cases halt, which is the corner of our theorem. |
| The remainder m_j is 0 | orbit | [`1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`](1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE/OUTSIDE.md) | 0 of 1 | No tape could be sampled. Their rules 4 and 5 are the stops of the map, which our halts-iff already covers. |
| A doubling leaves exactly one pair | orbit | [`1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB`](1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/OUTSIDE.md) | 0 of 1 | No tape could be sampled. Their rules 1 and 8 are the stops of the map, which our halts-iff already covers. |
| A near-power-of-2 chain | orbit | [`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`](1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD/OUTSIDE.md) | 0 of 1 | No tape could be sampled. Their six halting rules are the stops of the map, which our halts-iff already covers. |

## Machines only on the untouched-tape list

28 machines are on that list and not on the board. For them no condition is stated here that a shape could prove. A shape says what the tape's end must look like when the head arrives there; the list already says that the head must arrive there.

- [`1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`](1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/OUTSIDE.md): `0 C> 0` and 6 more
- [`1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`](1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/OUTSIDE.md): `0 C> 0` and 6 more
- [`1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`](1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/OUTSIDE.md): `0 C> 0` and 6 more
- [`1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`](1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/OUTSIDE.md): `B> 1 0 0` and 119 more
- [`1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`](1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/OUTSIDE.md): `0 D> 0 0` and 8 more
- [`1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA`](1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/OUTSIDE.md): `0 E> 0` and 25 more
- [`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`](1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/OUTSIDE.md): `E> 0 0` and 1 more
- [`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`](1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/OUTSIDE.md): `0 0 A> 1` and 61 more
- [`1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`](1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/OUTSIDE.md): `0 E> 0` and 3 more
- [`1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`](1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF/OUTSIDE.md): `D> 0 0` and 3 more
- [`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`](1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/OUTSIDE.md): `0 0 1 1 B> 0` and 30 more
- [`1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`](1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/OUTSIDE.md): `0 C> 0` and 13 more
- [`1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`](1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD/OUTSIDE.md): `C> 0 0` and 5 more
- [`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/OUTSIDE.md): `A> 1 0 0` and 25 more
- [`1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`](1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/OUTSIDE.md): `0 B> 0` and 58 more
- [`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/OUTSIDE.md): `0 C> 1 0` and 2 more
- [`1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE`](1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE/OUTSIDE.md): `0 B> 0` and 25 more
- [`1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD`](1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/OUTSIDE.md): `E> 0 0`
- [`1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`](1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/OUTSIDE.md): `B> 1 1 0 0` and 3 more
- [`1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/OUTSIDE.md): `F> 0 0 0` and 4 more
- [`1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`](1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/OUTSIDE.md): `B> 0 1 0 0` and 2 more (not complete)
- [`1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`](1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD/OUTSIDE.md): `F> 1 0 0` and 2 more
- [`1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`](1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB/OUTSIDE.md): `0 0 F> 1` and 2 more
- [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD/OUTSIDE.md): `A> 0 1 1 0` and 2 more
- [`1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`](1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC/OUTSIDE.md): `D> 0 0` and 57 more
- [`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`](1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA/OUTSIDE.md): `0 0 1 0 A> 0 0` (not complete)
- [`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`](1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/OUTSIDE.md): `0 0 E> 1`
- [`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`](1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/OUTSIDE.md): `0 C> 0` and 25 more

## Machines whose shapes are not complete

Either there are other ways to halt, or the statement is about a family and only some members were sampled.

- [`1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA`](1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA/OUTSIDE.md)
- [`1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA`](1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/OUTSIDE.md)
- [`1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`](1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/OUTSIDE.md)
- [`1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`](1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/OUTSIDE.md)
- [`1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB`](1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB/OUTSIDE.md)
- [`1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA`](1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA/OUTSIDE.md)
- [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---/OUTSIDE.md)
- [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---/OUTSIDE.md)
- [`1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`](1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE/OUTSIDE.md)
- [`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/OUTSIDE.md)
- [`1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`](1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE/OUTSIDE.md)
- [`1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`](1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---/OUTSIDE.md)
- [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/OUTSIDE.md)
- [`1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`](1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---/OUTSIDE.md)
- [`1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---`](1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---/OUTSIDE.md)
- [`1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA`](1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/OUTSIDE.md)
- [`1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC`](1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC/OUTSIDE.md)
- [`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`](1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA/OUTSIDE.md)
- [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---/OUTSIDE.md)
- [`1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF`](1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/OUTSIDE.md)
- [`1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`](1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA/OUTSIDE.md)
- [`1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`](1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB/OUTSIDE.md)
- [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/OUTSIDE.md)
- [`1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB`](1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB/OUTSIDE.md)
- [`1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`](1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/OUTSIDE.md)
- [`1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`](1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/OUTSIDE.md)
- [`1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`](1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA/OUTSIDE.md)
- [`1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`](1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/OUTSIDE.md)
- [`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`](1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/OUTSIDE.md)
- [`1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`](1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF/OUTSIDE.md)
- [`1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`](1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/OUTSIDE.md)
- [`1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD`](1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/OUTSIDE.md)
- [`1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`](1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/OUTSIDE.md)
- [`1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC`](1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC/OUTSIDE.md)
- [`1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`](1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/OUTSIDE.md)
- [`1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC`](1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/OUTSIDE.md)
- [`1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC`](1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC/OUTSIDE.md)
- [`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`](1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA/OUTSIDE.md)
- [`1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC`](1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/OUTSIDE.md)
- [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA`](1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA/OUTSIDE.md)
- [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/OUTSIDE.md)
- [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE/OUTSIDE.md)
- [`1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`](1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/OUTSIDE.md)
- [`1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE/OUTSIDE.md)
- [`1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE/OUTSIDE.md)
- [`1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE/OUTSIDE.md)
- [`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`](1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF/OUTSIDE.md)
- [`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`](1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA/OUTSIDE.md)
- [`1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`](1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/OUTSIDE.md)
- [`1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`](1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/OUTSIDE.md)
- [`1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`](1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/OUTSIDE.md)
- [`1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`](1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE/OUTSIDE.md)
- [`1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/OUTSIDE.md)
- [`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`](1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/OUTSIDE.md)
