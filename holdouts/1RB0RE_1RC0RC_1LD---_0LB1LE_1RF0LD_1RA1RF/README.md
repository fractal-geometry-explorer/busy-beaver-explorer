# 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF

bbchallenge id 121862. A slower twin of 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF: the same running-parity (Sierpinski) word in 4-cell letters 1110/1111, with the same epochs; at the epoch starts the two machines have identical tapes, head position and state.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1RC | 0RC |
| C | 1LD | --- |
| D | 0LB | 1LE |
| E | 1RF | 0LD |
| F | 1RA | 1RF |

## What it does

The twin of `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`: at 12 of the 13 epoch starts up to 1.7·10^9 steps the two
machines have **identical configurations** (tape, head position, state), this one about 1.5 times later
(`c/dump.c`):

| this machine | twin |
|---:|---:|
| 3,350 | 2,284 |
| 8,689 | 5,873 |
| 72,335 | 47,799 |
| 734,951 | 487,979 |
| 6,420,857 | 4,277,179 |
| 60,731,203 | 40,483,837 |
| 1,744,002,084 | 1,162,585,978 |

(all 12 listed in `status.json`; the epoch near 2·10^7 was sampled at different turns). So it computes the same
thing: a word in `u = 1110`, `v = 1111` replaced by its running XOR on each leftward sweep, epochs x1.75.

**Proved** (`lean/Rules.lean`): eleven shift rules over `1111`, `0101`, `1010`. **Proved** (`lean/NoBreak.lean`): if
the twin's list machine never fails, neither machine halts (see "No break" below).

## Halting

Only C1 halts; C is entered only from B (moving right): halts iff `B> x 1`. CTL K = 3..6: halts remain; n-gram CPS
3..7 fails; no halt in 3·10^9 steps.

## Notes for later

- The agreement with the twin is proved as a simulation up to the first break (`lean/Twin.lean`), and the twin's list
  hypothesis rules out every break (`lean/NoBreak.lean`). What is left is the twin's list question.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 18, history 2 up to width 16, history 3 up to width 16, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 two right.

## No break: the twin's list question decides this machine too (22 November 2026)

`lean/Twin.lean` proves that this machine follows the twin step for step until the first **break**, the twin in B
with a 1 in one of the two cells ahead, and that neither halts if no break comes. A break is not the twin's halt:
the twin halts on `F> 0 0 1`, this machine on `F> 0 0 1 1` and `F> 0 0 0 1` (in the twin's terms; the second is a
configuration the twin crosses without stopping, its rule `f_three_zeros`). So a proof that the twin never halts
did not by itself settle this machine.

The twin's non-halting is now one question about a list program (`not_halts_of_arun` in the twin's `End.lean`: if
`arun` never fails from the first right turn, the twin never halts). Lean now proves that **the same hypothesis also
rules out every break**, so it settles this machine as well (`not_halts_of_arun`, `lean/NoBreak.lean`, kernel):

* `lean/watch/Machine.lean` is the twin's table with a seventh state G watching the cell after `B> 0`: B on 0 goes
  to G instead of C, G on 0 acts as C (`1LD`), G on 1 halts. It runs the twin's run cell for cell (`wsteps`) and
  halts exactly at a break.
* `lean/watch/Pascal.lean` ... `Race.lean`, `Window.lean` are the twin's own files, copied unchanged except for the namespace by
  `py/port_watch.py`, and they check for the watched table: none of their lemmas passes B except on `B> 0 0`, where G
  does what C does. So the twin's `not_halts_of_arun` holds for the watched twin with the same list program.
* `noBreak_of_watched`: if the watched twin never halts, the twin's run has no break; with `not_halts_of_noBreak`
  neither machine halts.

So a proof that the twin's list machine never fails (lead 5 of the plan) proves both machines never halt. That is
only half of an equivalence: see the next section for why a halt of the twin need not settle this machine. If the twin's files change, rerun `python3 py/port_watch.py` and `lean/check.sh`.

The watched twin runs 3·10^9 steps (113,048 cells) without a halt, i.e. the twin has no break in that run
(`c/watch.c`).


## The tie is "neither halts", not "halt together" (9 December 2026)

`lean/Joint.lean` (kernel, no assumption) closes the other direction of the simulation:

* `halts_or_iff_break`: this machine halts **or** the twin halts if and only if the twin's run reaches a break.
* `neither_iff_noBreak`: neither halts if and only if no break ever comes.

So "does at least one of the two halt?" is exactly one question. "Does this machine halt iff the twin halts?" is not
proved, and it is probably false. At the first break the two part ways: on `B> 1` the twin halts and this machine
goes on (`break_one`); on `B> 0 1` this machine halts and the twin goes on (`break_zero_one`). Which kind comes, and
what the survivor does next, depends on the whole tape.

**What happens when the list program fails (observed, `c/pairfail.cpp`).** The twin's perturbed-orbit experiment
(`c/perturb.cpp` in its folder: machine-like list orbits through 9 crossings) was rerun with both machines started
from each failing configuration. In 1,300 perturbed orbits (seeds 11 and 12), 84 failed: 60 made the twin halt, every
one at a first break `B> 1 0`, and in all 60 this machine ran on for 3·10^8 steps afterwards (its written tape keeps
growing irregularly to the left; no simple pattern); 24 halted neither machine within the budget. No failure gave a
`B> 0 1` break, and this machine never halted. The twin's model (`halting_odds` there) says it probably halts at a
far-off failing crossing; if so, the runs above suggest this machine keeps running past that point, and its own
question stays open even after the twin is settled.

Consequence for busycoq: there is no equivalence to submit. The one-way statement (twin's list program never fails ⇒
neither halts) depends on the twin's list program, which busycoq does not have.

<!-- wiki-family 2026-12-03 -->
## The six list orbits of the Wiki clusters (3 December 2026)

Every machine of the two Wiki clusters (the Pascal table `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and its slow twin table `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`, each
started in several states) follows the Pascal machine's list program `astep` (`lean/End.lean` there) from one of
six starts. `holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp` is that machine's bit-parallel `c/bitlist.cpp` with the start as a parameter; it
matches the byte version state for state for 20,000 list steps from each start (`verify`), and `tmfind`/`tmcheck` run
the plain table from blank tape and check that the configuration of every list state occurs in the run, in order:

| table, start state | holdout | first right turn (step) | list start `EO W none p` | list states matched (machine steps) |
|---|---|---:|---|---:|
| Pascal, A | `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | 12 | `b a`, 1 | 44,873 (10^9) |
| Pascal, C (mirror) | `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | 26 | `b a b a`, 1 | 44,920 (10^9) |
| Pascal, D (mirror) | `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | 46 | `b a b a a a`, 0 | 42,477 (10^9) |
| Pascal, E | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | 48 | `b a b a a a`, 1 | 45,969 (10^9) |
| Pascal, F | `1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD` (halts) | 11 | `b a`, 0 | the list program fails after 5,127 states ("even bounce blocked by far part", step 17,619,323); the machine halts at 17,825,053 |
| twin, A | `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | 14 | `b a`, 1 (= Pascal A) | 33,878 (10^9) |
| twin, B | `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | 29 | `b a b a`, 1 (= Pascal C) | 33,839 (10^9) |
| twin, C (mirror) | `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | 28 | `b a b a`, 0 (its own) | 37,666 (10^9) |
| twin, E | `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | 60 | `b a b a a a`, 1 (= Pascal E) | 32,425 (10^9) |
| twin, F | `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | 11 | `b a`, 0 (= Pascal F) until list state 5,127; then a new start | 5,127, then from step 26,845,278 another 28,672 (10^9) |

(The twin table's run is compared in its state E, which `Twin.lean`'s `Sim` pairs with the Pascal machine's E on an
identical tape.) So the Wiki's "same behaviour from every start state" (and DeepMind's "E1 sibling" labels) is
literally true at the level of the list program, but it is **not an equivalence**: the six list orbits are different.
`hashes` over the first 3·10^5 list states of the six starts (`A`, `C`, `D`, `E`, `baba:0`, the twin-F restart) finds
no state in common between any two. Each machine is its own run of the same list program, and one non-halting
argument covers the cluster only if it is an invariant closed under `astep` that contains all six starts.
(`Twin.lean`'s `sim_step` is about the tables, not the start, so each twin-table machine follows its Pascal partner
up to the first *break*; only for start A is it proved, `NoBreak.lean`, that the list hypothesis rules out breaks.)

This machine is the twin table started in A; its right turns are the list states of the Pascal A orbit (observed). If that list program never fails, the Pascal partner never halts; this machine could still halt at a break, which is ruled out in Lean only for start A (`NoBreak.lean`).

## No halt in the first 10^15 steps, in Lean (27 December 2026)

`lean/LongRun15.lean` (`blank_runs_1e15`, by `native_decide`), with the jumping engine for the list program that is
explained in the README of `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`.
This machine is a slowed copy of that one as long as no break comes. The run is made for the watched twin, whose table halts at a break, so the 10^15 steps also show that no break comes in them, and this machine then makes at least as many steps.
`lean/LongRun.lean` holds the link (`runs_of_far`) and a shorter run of 10^12 steps.  The engine files are kept once, in
that folder, and copied for this machine's table when they are checked:

```sh
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF long
```

## Pages

- [`pages/holdouts/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/explainer.html`](../../pages/holdouts/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/explainer.html)
- [`pages/holdouts/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/proof-status.html`](../../pages/holdouts/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/lean/check.sh
```

## One bounce is one row of Pascal's triangle mod 2, from this table alone (`lean/Bounce.lean`)

Added 6 December 2026 (CA-fit hits to proofs). `Twin.lean` follows the twin only up to the first break; `Bounce.lean`
proves the bulk directly from this machine's table, with no hypothesis: `bounce` takes a right turn (E on a frozen
`1 1 1`, zone `ws` of 4-cell letters `u = 1110`, `v = 1111` to the left, prefix `p`) to the next right turn with zone
`tmap ws` (the running XOR of `ws 1`, one row of Pascal's triangle mod 2) and the frozen block two cells shorter;
`bounces` iterates it over a block of `2k + 1` cells. The list functions are those of `watch/Pascal.lean`, so Lucas'
closed form applies unchanged. The only difference from the twin is the leftward sweep: this machine carries a hole
(a 0) left in B, C, D and fills it when the walk ends, so at even parity the head is in B with the hole to its right
(`msweep1`: D on u 10 steps, D on v 4, B on u 6, B on v 12). The four bells with this table get the theorem through
`tools/cafit/twinport.py`. Kernel only; the wall, the frozen blocks and the right end are not covered.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**A slowed-down copy of [`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`](../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md) (observed, not proved).** Read this machine's states A as A, B as B, D as C, E as E, F as F of the other machine. Then 4,995,966 of this machine's first 10^7 configurations (tape, head position and state) are configurations of the other machine, in the same order. The last one is step 9,999,982 here and step 6,664,008 there, so this machine takes about 1.5 times as many steps. At most 229 steps pass here between two such configurations. The tables are not renamings of each other. Lean proves (`lean/Twin.lean` here, `sim_or_break`, `not_halts_of_noBreak`) that each step of the faster machine is matched by one or three steps of the slower one up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`](../1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD/README.md): rename A→F, B→C, C→A, D→B, E→D, F→E and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD`](../1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B
- [`1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`](../1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B; it is this table started in state E
- [`1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`](../1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A; it is this table started in state F

<!-- end of related machines -->
