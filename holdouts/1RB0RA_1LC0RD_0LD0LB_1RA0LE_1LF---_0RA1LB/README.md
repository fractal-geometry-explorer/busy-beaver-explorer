# 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB

bbchallenge id 65987, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** A fixed gadget at the
left end pumps a marker `111 0` through a block of `10`s, 12 pairs per trip, leaving 15 new pairs each time. Lean
proves that pump exactly (every block length, every rest of the tape) and that the run reaches it. The pump runs in
phases whose block lengths follow a Collatz-like map (about x5/4 per phase) until a remainder case ends it near step
435,764; after that the tape is a row of units that change irregularly. At the far right it ends in a small countdown that halts the
machine if it reaches zero in the wrong state (proved). No halt in 10^19 steps; random tapes suggest at most about one chance in 1,000 for each tenfold.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0RD |
| C | 0LD | 0LB |
| D | 1RA | 0LE |
| E | 1LF | --- |
| F | 0RA | 1LB |

## What it does

**The gadget and the cycle.** From step 16,718 on, whenever the head is at the left end (state C on the first cell,
blank tape to the left) the tape starts with the 17-cell gadget

    G = 0 1 0 1 0 111 0 1 00 1 0 11 0

In the first regime the rest is `(10)^X 111 0 R` with X even. One trip of the head carries the marker `111 0` twelve
pairs to the left and leaves fifteen pairs behind it:

    C> G (10)^(2x+12) 111 0 R   ->   C> G (10)^(2x) 111 0 (10)^15 R      in 120x + 878 steps

The trip never reads R, so this holds for every tape R.

**Phases (first regime).** The cycles run until fewer than 12 pairs are left (X mod 12 = r). Then the head
reorganizes the short blocks right of the new pairs and a new phase starts with the shape
`G (10)^X 111 0 (10)^Y 0 (10)^t`:

| step | X | Y | t |
|---|---|---|---|
| 16,718 | 64 | 15 | 4 |
| 33,824 | 90 | 8 | 3 |
| 61,598 | 118 | 5 | 2 |
| 102,230 | 152 | 0 | 5 |
| 169,786 | 190 | 2 | 4 |
| 283,966 | 230 | 14 | 3 |

so X' = Y + 15 floor(X/12) + a(r, t) with a small correction a: about 5X/4, a Collatz-like map. The symbolic prover
writes the phase ends for r in {0, 4, 6, 8, 10} without trouble; for r = 2 (first met at X = 230) the head makes long
trips into the right part (`NeedSplit` in `bbtools.symtm`), and that phase ends the first regime.

**Second regime.** From step 435,764 on, right of the gadget the tape is a row of *units* `(10)^a 111 0 (10)^b`
separated by extra 0s (in the block notation of the group, `1^a 3 1^b` separated by `0`). At step 3·10^9 there are 13
units after a short irregular stretch next to the gadget, (a, b) = (51, 16), (2512, 22), (374, 34), (284, 107),
(125, 1), (204, 947), (456, 40), (3559, 1), (17222, 29), (130, 28), (413, 1), (40, 100), (6, 1), followed by
`(10)^116`. Each return of the head to the left end changes a few units; no rule for these changes has been found.

**Halting.** The only missing transition is E reading 1. E is entered only from D reading 1 (`0LE`), so the machine
halts exactly when D erases a 1 that has another 1 just to its left. The cycle never does this.

## Status

Open.

**Lean (kernel)**:
- `cycle_cells` (`lean/Rules.lean`, written by `py/gen_rules.py` with `bbtools.symtm.prove`): the cycle with the
  cells written out.
- `cycle` (`lean/Cycle.lean`): `steps (120*x+878) (cyc (x+6) R) = some (cyc x (rep 15 [true,false] R))`, where
  `cyc x R` is `C> G (10)^(2x) 111 0 R`.
- `cycles` (`lean/Cycle.lean`): k cycles at once, `steps (ccost x k) (cyc (x+6k) R) = some (cyc x (rep (15k) [true,false] R))`,
  with `ccost` recursive (it equals k(120x+878) + 360k(k-1); the closed form is not proved, there is no Mathlib).

**Lean (native_decide)** (`lean/Reach.lean`, written by `py/gen_reach.py`):
- `reach_16718`: blank tape reaches `cyc 32 R0` (X = 64) after 16,718 steps.
- `phase_end_29508`: five cycles later, at step 29,508, it is `cyc 2 ((10)^75 R0)`.
- `tools/lean/far/Runs.lean` (the run on blocks of 12 cells of `tools/lean/TM/CarryRun.lean`): **no halt in the first 10^17 steps**
  (27 December 2026, was 10^13; about 11 minutes with compiled code, `python3 tools/lean/far/check.py --redo 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`).

The bounded runs of `lean/Blank.lean` (no halt in 10^7 steps) are as generated.

**Computed (trusted)**: `tmrun` runs 10^11 steps without a halt. At the end 176,677 cells hold a 1.

**Heuristic**: the phase table and the description of the second regime come from the list of configurations with
C at the left end (25,758 of them up to 3·10^9 steps).

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/lean/check.sh
python3 holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/py/gen_rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/py/gen_reach.py      # rewrites lean/Reach.lean
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Rules.lean` | the cycle with cells written out (generated by `py/gen_rules.py`) |
| `lean/Cycle.lean` | `cyc`, `cycle`, `cycles` |
| `lean/Phases.lean`, `lean/Sizes.lean` | the map of the early regime for every X, Y, t; the simulator for open block sizes |
| `lean/Countdown.lean` | the countdown `00 (10)^m 1` at the right end, and the halt at zero |
| `c/meet.cpp` | exact simulator, meeting by meeting; made-up tapes |
| `lean/Reach.lean` | blank tape to the cycle and the first phase end (generated by `py/gen_reach.py`) |

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 13 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: C with 1 two left, 1 left, 0 under the head.

## The low part and a random tape beyond it (24 December 2026)

For [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](../1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md) and nine other machines Lean
proves that the regular part of the tape at the fast end goes round for ever whatever stands beyond it, unless the head is
lost there: the pairs `10` just behind the cut are used up more slowly than the cycle adds new ones. Here this
is **not** true. At sweep 1,500 the first long stretch gives a cycle of 24 sweeps in which the head goes over to the pairs 78
times (1 = state A, 2 = state B) and 24 pairs are added. But with 50 random cells beyond the cut, 123 of 300 tapes use the
stretch up, losing about 15 pairs more per cycle than are added, whether it begins with 100 or with 400 pairs; 73 let it
grow, 102 halt out there and 2 keep the head for more than 3,000,000 steps (`tools/raywalls/fartapes.cpp`; an experiment, not a
proof). So whether the regular part survives depends on what stands beyond it, and an argument about the low part alone
cannot work for this machine.

```sh
g++ -O2 -o /tmp/fartapes tools/raywalls/fartapes.cpp
/tmp/fartapes 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB 121212212121212112121212122121212121212121212121121212121221212121211212121212 24 A B B 50 300 5 30 100
/tmp/fartapes 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB 121212212121212112121212122121212121212121212121121212121221212121211212121212 24 A B B 50 300 5 30 400
```

## The map of the early regime (27 December 2026)

In the first regime the tape at the start of a phase is `P X Y t` = `G (10)^X 111 0 (10)^Y 0 (10)^t`, then blank. Put `N = Y + 15 floor(X / 12)`. For
every X, Y and t with `N >= 26` the next phase is:

| X mod 12 | head comes to the end in state A | in state D, t even | in state D, t = 1 |
|---|---|---|---|
| 0 | N odd: (N - 7, 11, t - 1) | N even: (N - 10, 12, t + 3) | **halts** |
| 4 | N even: (N, 8, t - 1) | N odd: (N - 3, 9, t + 3) | **halts** |
| 6 | N odd: (N + 5, 5, t - 1) | N even: (N + 2, 6, t + 3) | **halts** |
| 8 | N even: (N + 10, 2, t - 1) | N odd: (N + 7, 3, t + 3) | **halts** |
| 10 | N odd: (N + 3, 14, t - 1) | N even: (N + 12, 0, t + 3) | **halts** |
| 2 | leaves the regime | leaves the regime | N odd: **halts** |

So `t` is a countdown: state A lowers it, state D at an even `t` adds 3, and state D at `t = 1` halts. With D at an odd `t >= 3` the regime is left. All of this is
proved in `lean/Phases.lean` (`next_go`, `next_halts`, kernel), with a checked simulator for tapes with open block sizes
(`lean/Sizes.lean`). A plain simulator agrees in 1,160 of 1,160 cases with X from 48 to 198.

The run from blank tape makes the phases (64, 15, 4), (90, 8, 3), (118, 5, 2), (152, 0, 5), (190, 2, 4), (230, 14, 3) (`blank_reaches_230`), and 230 = 2 mod 12, so it
leaves the regime there. For a random large X the map halts before it leaves in 50% of cases from `t = 1`, 21% from 2, 9% from 3 and 4% from 4.

## The run meeting by meeting, and the countdown at the right end (27 December 2026)

**An exact fast simulator.** Outside a few irregular spots the tape is the background `0101...`, which the head crosses in a
fixed rhythm (period 4 to the right, period 2 to the left). `c/meet.cpp` keeps only the spots (*clusters*) and the
lengths of the background between them. What the head does at a cluster depends only on its cells, the side and the state, so each
such *meeting* is run once and remembered. The whole run after step 20,000 uses 2,430 different meetings, and no new one
came after step 10^16. Checked: the tape, the state and the head are equal to those of a plain simulator at 9
checkpoints, the last at 3.3·10^9 steps. It makes about 5·10^7 meetings a second, and the number of meetings
grows like the square root of the number of steps. **No halt in the first 10^19 steps** (exactly 10,000,000,000,304,376,184; 52 clusters at the end).

**The countdown.** The same countdown goes on after the early regime. Beyond the last unit the tape often ends in `00 (10)^m 1` and then blank tape. The head comes there from the left in state A
or in state D (`m` here is `t - 1` above):

- in **A**, `m` goes down by one (the next visits, in state B, only carry a unit away to the left);
- in **D** with `m >= 1` the tail is rewritten to something longer, and the countdown starts again later, most often from `m = 3`;
- in **D** with `m = 0` the machine **halts** after 18 more steps, whatever stands to the left.

`lean/Countdown.lean` (kernel, no axioms) proves the first and the third point for every `m` and every tape on the left; the second is read off the runs. The
real run has come to such a tail 16 times in its first 10^16 steps:

| step | state, m |
|---|---|
| 30,072 and on | A3, A2, D1 |
| 167,030 and on | A4, A3, D2 |
| 10,568,802 and on | A3, A2, **D1** |
| 11,001,242 and on | A4, A3, D2 |
| 5,313,582,862 | D3 |
| 1,504,632,962,746 and on | A3, A3, D2 |

At steps 101,868 and 10,816,802 it was one short of zero.

**How likely is a halt?** `./meet tapes` takes the tape at some step, changes every long distance at random by a multiple of 4 and runs
on. Every halt it finds within 10^9 steps is repeated on a plain simulator.

| start | followed to | tapes | halts | tail `m = 3` met | `m = 0` met in A, D |
|---|---|---|---|---|---|
| 10^6 | 10^8 | 12,000 | 22 | 11,751 | 19, 20 |
| 10^8 | 10^10 | 1,400 | 3 | 320 | 0, 3 |
| 10^10 | 10^12 | 130 | 0 | 28 | 0, 0 |

23 of the 25 halts are the countdown (one of the others is at the left edge). At `m = 3` A and D come about equally often, and about one
visit to `m = 3` in 500 ends in a halt. Such visits come 0.5 times per tape and tenfold of steps in the first line, 0.1 times in the second and the third, and 0.6
times on 36 tapes followed from 10^12 to 10^14 steps. That gives between 1 in 5,000 and 1 in 1,000 halts for each tenfold of steps. If this goes on for ever, the
machine halts, but at a size like 10^1000 steps, which no run can reach. That is an extrapolation of a random model, not a proof: the distances
of the real run are not random, and a hidden rule that keeps the head out of state D at `m = 0` is not excluded. With distances changed by multiples of 2 only,
tapes halt as well, so no rule on the distances mod 2 or mod 4 can be the reason.

```sh
cd holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/c
g++ -O3 -march=native -std=c++17 -o meet meet.cpp
./meet check 1e9                    # against the plain machine
./meet run 1e16                     # about a minute; prints every visit to the countdown
./meet tapes 1e6 9.9e7 12000 51 4   # the first line of the table
```

## Pages

- [`pages/holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/explainer.html`](../../pages/holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/proof-status.html)

## For later

1. Done (27 December 2026): `lean/Phases.lean`.
2. Handle r = 2 and find the rules of the second regime: what one excursion from the left end does to the row of
   units. The units look like frozen copies of the first-regime marker, so the right description may be a
   counter-like system on the pairs (a, b).
3. Only then is there a chance of an invariant that keeps D away from `11`.

## A defect gas on `10` (14 December 2026)

The G10 defect-gas toolkit (`tools/defectgas/`) runs on this machine unchanged. Its 10^9-step collision census and
the walls that can halt are in `../F11_SEAS.md`, group A.
