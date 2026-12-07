# Coin-machine residue audit (7 December 2026)

Lead 4 of the 7 December list: for every machine whose halting-odds row says "the next decision is a residue far
away", is that residue produced by a **fixed-branch affine iteration** (computable by modular exponentiation without
the huge number, so the machine could be decided now) or by an iteration whose **branch changes with fresh digits**
(no bounded-modulus computation predicts it)?

**Result: none of the nine is fixed-branch.** In every one, the core map proved in Lean is a full shift on its branch
digits: for each t up to 12 (6 for the base-10 map), the branch word of length t is a function of the start mod Q^t,
and all B^t words occur, each from the same number of residues (`audit.py`, exact over all residues, 6 s). So the
branch at step t is the t-th base-Q digit of the start, re-coded, and a decision t steps away depends on the start
mod Q^t, nothing smaller. With t from 10^770 up to 2^399,946 there is nothing to compute modularly.

| machine | core map (Lean) | Q, branches | next decision |
|---|---|---|---|
| 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | a -> (3a+7)/2, 3a/2+7 | 2, 2 | about 2^1478 rounds |
| 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE | a -> (3a+11)/2, 3a/2+6 | 2, 2 | about 2^399,946 phases |
| 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE | g(K, j) of `Macro.lean` | 2, 2 | index with 39,991 digits |
| 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA | n = 3k+3+r -> 8k+19, 29, 35 | 3, 3 | about 5·10^2901 phases |
| 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA | x -> floor(3x/2)+7 | 2, 2 | iterate number > 10^101 |
| 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC | y -> ceil(3y/2) | 2, 2 | about 10^24,684,623 steps |
| 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE | y -> ceil(3y/2) | 2, 2 | about 10^1138 steps |
| 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA | f(10a+d) = 31a+K[d/2] | 10, 5 | about 2·10^770 steps |
| 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC | event map, 107 cases (`EvState.lean`) | see below | about 3.8·10^11 events |

**1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC.** The 5 December list (item 12) said that between run-outs the branch
is fixed. It is not: `audit.py leaves 3000` runs the Lean event map itself and records which of its 107 cases fires;
after event 100, 35 different cases fire with no period below 200. The guards test n mod 4 and parities of b, c, a,
so this is the same kind of full shift (its README already shows that two states agreeing mod 2^16 end a run-out
differently). This is the one machine whose next decision is a finite exact computation of conceivable size: about
3.8·10^11 events with numbers of about 2·10^11 bits at the end. A divide-and-conquer walk (as `py/fastwalk.py` of
1RB1RA_0RC1RC does for one variable) would need several 25 GB numbers in memory, beyond the 15 GB machines here, and a
run-out halts only about 1 time in 9.

**Two machines share a map.** 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC and 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE
both count down along y -> ceil(3y/2), and in both every epoch restarts at the same y (6 and 8), so each replays one
fixed orbit and only its budget changes. That does not help: the decision is still the parity of a term whose index
has 10^1138 or more digits.

```sh
python3 tools/coin-audit/audit.py          # the nine full-shift tests, 6 s
python3 tools/coin-audit/audit.py leaves 3000
```
