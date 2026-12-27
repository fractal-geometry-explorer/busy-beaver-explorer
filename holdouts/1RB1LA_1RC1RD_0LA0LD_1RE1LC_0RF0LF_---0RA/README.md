# 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA

bbchallenge id 100124, group G10 (one side grows like √t, the other like a smaller power). Family: **bouncer over a 11100 background, chaotic slow side**. Halting from blank tape: **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 1RC | 1RD |
| C | 0LA | 0LD |
| D | 1RE | 1LC |
| E | 0RF | 0LF |
| F | --- | 0RA |

## What it does

The right part of the tape is the word `11100` repeated (right end at step 2.7·10^8: `3 : 3 : 3 : … 3 : 2 .` in run notation), growing like √t: a bouncer whose leftward passes rewrite each copy (eight proved shift rules) and whose rightward passes restore it.

The left side (3,507 cells after 10^9 steps, exponent about 0.16) is different: runs of one to six 1s with gaps of one or two 0s and no visible order, e.g. `. 3 . 1 . 1 . 1 . 1 . 1 . 1 . 1 . 2 . 1 . 1 . 1 . 1 . 2 . 1 …`. Between 5.80·10^8 and 5.80·10^8+70,000 steps the left wall advances 120 cells in a burst, and only 30 more in the next 4.5·10^7 steps: the slow side grows in bursts.

## The right part is a wall with a counter (25 December 2026)

Computed with the wall model; the part on halting is now also a theorem in Lean (below). At a visit to a fresh right cell the tape ends in a stretch that repeats `11100`, then `110` with C on
the last cell. Let D be the length of the regular stretch as the head finds it when it is back in the left part.

- **Five modes.** When the head has left the stretch to the left, the stretch reads P P ... P with P one of `11010`, `10110`,
  `01101`, `01011`, `10101`. When the head comes back, the state in which it comes, the mode and the few cells next to the
  stretch decide what happens. The answer does not depend on D from three copies of P on (`py/wall.py uniform`: 7,680 cases, each
  the same for 3 to 20 copies). So the machine is a head working on the left part, a wall with five modes, and the counter D.
- **Check.** The wall model gives the same left part, mode, D and state as the direct run at all 1,160 visits from 41 to 1,200
  (`py/wall.py run 1200`).
- **A halt needs a short stretch.** The n-gram closure of the wall model with 5 cells on each side of the head, started from
  visit 200 of the run and blind to D, closes at 4,657 local situations without a halt (`py/wall.py closure 5`; also 6 and 7;
  3 and 4 are too coarse). So the machine can halt only if the regular stretch first falls below three copies, that is below
  about 20 cells.
- **In the run the stretch grows.** By visit 36,578 (3·10^9 steps) it has about 35,000 cells and has never been more than 2 cells
  below its record. It gains 0.96 cells per visit on average. The edge of the stretch moves in six ways only in that time
  (`c/right_end.cpp`); up to 2.6·10^10 steps three more moves occur, once each, at visits 63,103 to 63,105. The left part grows
  much more slowly: 5,956 cells at visit 32,768.
- **A halt needs a short stretch, in Lean.** `lean/WallProof.lean` (`native_decide`, written by `py/exits.py`):
  `halts_needs_short_end`, if the machine halts from blank tape, then at some time after step 18,334 the head has at most 9 written
  cells to its right and the situation is not one of 46 listed turns. In each of these turns 10 cells of the regular stretch lie at
  most 3 cells to the left of the head (`turns_regular`, kernel). The certificate is two automata of 70 and 93 states, one reading
  each side from its far end; their closed set has 13,046 situations, 107 of them exits. The run uses all 46 and is in
  no other situation that close to the end from step 3,503 to step 3·10^9 (C++ count). General theorem: `tools/lean/TM/DfaPairExit.lean`.
- **What a left part can destroy.** With four or more copies of `11100` to its right none of the 240,000 random left parts
  tried halts; with two copies 219 of 100,000 do, with three 19 (`c/left_parts.cpp`). The largest fall found is 127 cells for a
  left part of 98 cells, `(10)^48 10`, about 1.3 cells per cell of the left part.

- **The worst left part is `1010...10`.** A search by simulated annealing over all left parts of 20, 40, 80 and 160 cells
  (`c/left_parts.cpp climb`) ends at `(10)^m` each time, with falls of 29, 54, 104 and 204: 1.25 n + 4 for n cells. There the front
  moves 4 cells to the left per visit, turns `(10)^2` into regular-looking cells, and D loses 5. Of the 127 primitive repeating
  words of up to 9 cells (up to rotation) only six lose an amount that grows with the length: `01`, `011`, `0111` (1.25 per cell),
  `001101011` (0.56), `0011011` (0.36), `00111111` (0.28). All others lose at most 19 cells in total.
- **Large losses are rare for left parts like those of the run.** Random left parts of 200 cells with the 6-cell statistics of
  the run's own left part (`c/left_parts.cpp like`; 122,531 samples) lose at least 12 cells in 5.2% of the cases, at least 22 in
  0.7%, at least 32 in 0.03%, 37 or more in 10 cases, at most 59. That is about a factor 10 per 9 cells.
- **Window weights cannot give the bound** (`py/weights.py`). A non-negative weight for each group of k+1 neighbouring cells, and a
  number for each local situation, should pay for every loss of D. The linear program for the least loss e per entry of the head into
  the wall that stays unpaid gives e = 3 with all weights 0 and e = 2.5 with the best weights, for every k from 5 to 8, and also when
  blank tape on the left is left out. 2.5 is the full speed of the `(10)^m` left part (5 cells in 2 entries): the weights do not
  see that part being used up. The reason is in the solutions of the dual program: they join pieces of excursions that never meet
  in a run, one that uses up `1010` next to the wall and others that make `1010` far away from it. Larger windows gave no gain.

**Conclusion, a guess with a clear shape:** the machine never halts, because the left part would have to destroy a stretch several
times its own length. **What is missing** is a proof that a left part of n cells can never destroy more than 1.25 n + c cells.
It has to follow whole excursions of the head (for example what one crossing of a stretch of the left part does to it); counting
groups of neighbouring cells, however weighted, does not work up to 9 cells.

## Halting

F reading 0 halts. The 5-cell closed language puts `01110` to the left of the head; the right side is unconstrained (it allows blank tape after the head).

Closed tape language with 5-cell windows (`python3 -m bbtools.ctl M 5`, trusted Python check): a halt (F reading 0) needs `01110` to the left; the right side is unconstrained.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps (kernel) and 10^7 steps (`native_decide`).
- `lean/WallProof.lean`: a halt needs the regular stretch to run out first (see the section on the wall).
- `lean/Sweeps.lean`: 8 shift rules, kernel-checked: A, C and D cross rotations of `11100` leftward, rewriting them (e.g. D: `11100` → `01010`) (`sweep_lD_11100_1`, `sweep_lD_01110_1`, `sweep_lC_00111_0`, `sweep_lC_00111_1`, `sweep_lA_10011_1`, `sweep_lD_10011_1`, `sweep_lA_11001_1`, `sweep_lC_11001_1`). Found by trying every state and direction on one copy of each background word with `bbtools.symtm` (`_one_copy_right`, `_one_copy_left`), then `symtm.prove`.

Everything else here is observation of the run (heuristic) or a trusted computation, as marked in `status.json`. Nothing proved here decides halting.

## Evidence and how to reproduce

```sh
./tmrun 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA 1000000000 records 100000      # tapes at each new cell
./tokrun 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA 1000000000 a=10,b=110 L 100000 # the tape as words at the left end (R for the right)
python3 -m bbtools.ctl 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA 5                # (from tools/py) the closed language and its halts
```

## For later

Bound what the left part can destroy (see the section on the wall). The closed set is in Lean; the wall's answers for every D are not.

## First look

Growth class **power/sqrt** (left: power, exponent 0.163; right: sqrt,
exponent 0.572). After 1,000,000,000 steps: 24,723 cells visited (3,507 left of the
start, 14,986 right), 15,052 ones.

- left, step 625,962,203: `D>0 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0^2 1^3 0 1 0 1^2 0 1 0 1^2 0 1 0 1 0^2 1^4 0 1 0 1 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1^2 0 1 0 1 0^2 1 0 1 0^2 1 0 1 0 1^2 0 1 0 1 0 1^4 0 1 0 1 `
- left, step 918,317,465: `A>0 1^5 0 1 0 1^2 0 1 0 1 0 1 0 1 0^2 1 0 1^2 0 1 0 1^2 0 1 0 1^2 0 1 0 1 0^2 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1^3 0 1 0 1^2 0 1 0 1^2 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1^4 0 1 0 1 0 1 0 1 0 1^2 0 1 0 1 0^2 1 0 1 0 1 0 1^5 `
- right, step 972,247,123: `1 0 1 0 1 0 1 0^2 1^3 0 1 0 1 0 1^4 0 1^8 0^2 1^3 0 1^3 0 1 0 1 0 1 0^2 1^3 0 1 0 1 0 1^4 0^2 1^3 0 1^4 0^2 1^3 0 1 0 1 0 1^2 0^2 1^3 0^2 1^3 0 1^5 0^2 1^7 0 1 0 1 0 1 0 1 0^2 1^3 0 1^4 0 1 0^2 1^3 0 1 0 1 0 1^4 0^2 1^3 0 1^7 0 1^8 0^2 1^3 0 1^4 0^2 1^3 0^2 1^6 0 1 0 1 0^2 1^3 0 1^5 0^2 1^3 0 1^3 0 `
- right, step 987,901,100: `1 0 1 0 1 0 1 0^2 1^3 0 1 0 1 0 1^4 0 1^8 0^2 1^3 0 1^3 0 1 0 1 0 1 0^2 1^3 0 1 0 1 0 1^4 0^2 1^3 0 1^4 0^2 1^3 0 1 0 1 0 1^2 0^2 1^3 0^2 1^3 0 1^5 0^2 1^7 0 1 0 1 0 1 0 1 0^2 1^3 0 1^4 0 1 0^2 1^3 0 1 0 1 0 1^4 0^2 1^3 0 1^7 0 1^8 0^2 1^3 0 1^4 0^2 1^3 0^2 1^6 0 1 0 1 0^2 1^3 0 1^5 0^2 1^3 0 1^3 0 `

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 16, history 1 up to width 16, history 2 up to width 15, history 3 up to width 13, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..10; n = 11 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 0 under the head, 0 right, 0 two right.

## Pages

- [`pages/holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/explainer.html`](../../pages/holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/explainer.html)
- [`pages/holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/proof-status.html`](../../pages/holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/lean/check.sh
python3 holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/py/wall.py uniform       # also: run 1200, closure 5; seconds
python3 holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/py/exits.py              # writes lean/Wall.lean and lean/WallProof.lean
g++ -O2 -o right_end holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/c/right_end.cpp && ./right_end 3e9
g++ -O2 -o left_parts holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/c/left_parts.cpp && ./left_parts random 24 4 100000 30 4 && ./left_parts pump 7 3 && ./left_parts climb 80 50 2 && ./left_parts like 200 6 3000 5
python3 holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/py/weights.py 6                 # needs scipy; also 5, 7, 8 (4 minutes), and `6 inner`
```

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## Do the runs of ones have a limit? (25 December 2026): open

The longest inner run of ones in the real tape is 11, 13, 14, 14 and 17 in the decades ending at step 10^6 to 10^10. Bad left parts, found by a hill climb, give at most 37 with 240 cells. Among pairs of repeated words of up to 5 cells only those with `100` give growing runs. No limit is proved.
Computed with `tools/c/run_growth.cpp`; details in [WALL_SCREEN.md](../WALL_SCREEN.md).
