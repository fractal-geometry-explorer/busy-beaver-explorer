# 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC

A zigzag rewriter: the head rewrites the tape between two encodings in many short back-and-forth moves, so it rarely reaches the ends; the left end grows in bursts whose sizes, from the second on, are multiples of 1,065 cells. Halting is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 1RD |
| C | 1LA | 1LC |
| D | 1RA | 1RE |
| E | 1RB | 0RB |
| F | --- | 0LC |

## What it does

**The two encodings.** At a left turn: blocks of ones and blocks of zeros, `0 1^13 0^5 1^4 0^5 1^4 0^5 1^4 0^2 1^12 0^4
1^16 0^2 …`. At a right turn: blocks of ones of length mostly 3k+2 separated by single 0s, `1^9 0 1^2 0 1^8 0 1^2 0
1^2 0 1^5 0 1^5 0 1^11 …`. Turns are rare: the head zigzags (the trajectory has many local extrema in the middle of
the tape), so in the first 3·10^6 steps there are only 9 left turns. The repeated crossings it makes are the shift
rules of `lean/Rules.lean`:

| rule | from | to | what it does |
|---|---|---|---|
| `c_ones` | `L (1)^n C> 1 R` | `L C> 1 (1)^n R` | Leftward: C runs over ones. |
| `b_111` | `L B> (111)^n R` | `L (110)^n B> R` | Rightward: B turns each 111 into 110. |
| `b_word` | `L B> (111100)^n R` | `L (110111)^n B> R` | Rightward: B turns each 111100 into 110111. |

**Bursts (observed).** The left end grows in bursts (`c/bursts.c`: `bursts M 1000000000 L`): by 3,410
cells at 1.3·10^6 steps, then by 1,065 (5.5·10^6), 1,065 (1.5·10^7), 1,065 (3.0·10^7), 5,325 (4.5·10^7), 5,325
(2.3·10^8), 8,520 (3.5·10^8), 2,130 (5.9·10^8): from the second on, multiples of 1,065 = 3·5·71. The tape at the left
turn after a burst begins with the same 699 cells (later 1,613) as before it, though the left end moved by thousands of
cells: a burst rebuilds the leftmost structure at the new end. Its twin in the group, 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF,
uses the same kind of tape (blocks of ones in two encodings) but sweeps cleanly; the two are not the same machine up to
renaming.

**Halting.** The only halting transition F0 is reached from `A>1 0`. In 10^9 steps A reads a 1 138,854,484 times,
always with a 1 on its right (`c/prehalt.c`).

## The exact sweep map (5 December 2026)

The "two codes" are not a translation done by single sweeps. They are a **recursion**, and in the bulk of the tape
it is now decoded exactly and proved in Lean.

**The list.** Read the tape left of the head as blocks `1^(3k+2) 0`, a list of numbers k_1 … k_n, followed by a
tail `1^(3j+1)`. That is the right-end code. A **round trip** starts with the head in D on a gap of at least three 0s
just right of the tail. The head fills three cells, runs left, does its work, and comes back in D three cells further
right, after a tail of a single 1.

**The map.** With the list written left to right (the last element is nearest the head):

    W(Q, x, 0 | j) = Q, x+2, 0^j                                              21 + 6j steps
    W(Q, x, m | j) = S_(m-1), 1, 0^j    (m ≥ 1)                               inner steps + 21 + 9m + 6j
                     where S_0 = W(Q | x+1) and S_(i+1) = W(S_i | 0)

So a round trip looks at the last element. If it is 0, it adds 2 to the element before it and stops. If it is m ≥ 1, it
erases it, recurses on the list two elements shorter with tail x+1, and then makes m−1 more full round trips on the
result. This is a nested carry, and its depth is not bounded.

**The left-end code is the call stack.** While a round trip descends, every pending call (x, m) sits on the tape as
its tail `1^(3(x+1)+1)` followed by its unfilled gap `0^(3m+2)`. That is exactly the left-end code
`1^(3a+1) 0^(3b+2)` with (a, b) = (x+1, m). When a descent reaches the left end, the whole tape is in that code. The
"rightward sweep" that turns it back into blocks is the stack unwinding: each frame makes its m−1 refills, and each
refill is itself a round trip that may carry far left again (these are the zigzags).

**What is proved** (`lean/Sweep.lean`, kernel only, no `native_decide`). `round_trip`: whenever the relation `Wrel S j S' n`
(the map above) holds, the machine goes from the first tape to the second in exactly n steps, for every tape left
and right of the part the recursion touches. The proof is by induction on the recursion. Its pieces are the descent
(`descent`, 15 + 9m + 3j steps), the finishing pass over the old tail (`finalize`), and the round trips themselves.
No halting configuration occurs in a covered round trip. 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD is this table with its states renamed, started in another state. The same theorem is proved for
1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC and 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD in their folders.

**What is checked by machine** (`../1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py`, trusted). `test` compares W with direct simulation on 2,000
random lists. The list, the tail and the step count agree in all 1,184 round trips that stay in the bulk, and
the other 816 reach the left end in both. `validate` runs an exact simulator that replaces every bulk round trip by the
map and steps the machine only where the recursion reaches the left end. After 2·10^6 steps its tape, head and state
equal a plain simulation for all three machines.

**Where the question now sits.** The map can never halt, so a halt can only come from a round trip that reaches the
left end of the tape. There the leftmost block has length 3e, and the base cases change the alignment of the cells
by one or two (a round trip can use four or five cells instead of three). Those cases are not decoded yet. They are
rare: in the first 10^8 steps of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC, 98.7% of the steps are covered by the map
(36,664 round trips jumped, 1.34·10^6 plain steps).

## For later

Decode the left end: the base cases of the recursion, where the leftmost block `1^(3e)` is consumed and rebuilt and
the cell alignment of the round trip shifts by one or two. A halt can only come from there. Useful starting points:
`py/sweepmap.py run` (in 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC) steps the machine only in those places, and the
base calls seen in the first 10^7 steps have e ∈ {1, 3, 5, …, 11} and at most one block between the leftmost block
and the call. Then prove the base cases in Lean the way `lean/Sweep.lean` proves the bulk.

## Files

| path | what it is |
|---|---|
| `lean/Rules.lean` | the sweep rules, generated by `py/rules.py` (kernel-checked) |
| `py/rules.py` | writes `lean/Rules.lean` with `tools/py/bbtools/symtm.py` |
| `py/observe.py` | the observations above: turn tapes, block lists, shifted comparisons, head path, pre-halt counts |
| `c/bursts.c` | bursts of growth of one end of the tape |
| `c/prehalt.c` | entries into the halting state over 10^9 steps |

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`; `lean/Rules.lean`: the sweep rules, kernel only; `lean/Sweep.lean`: the exact sweep map in the bulk (`round_trip`), kernel only.
C (`tools/c/triage.c`): no halt in 1,000,000,000 steps. The bulk of every sweep never halts; the left end is open.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.406; right: sqrt,
exponent 0.559). After 1,000,000,000 steps: 65,159 cells visited (26,548 left of the
start, 22,689 right), 47,299 ones.

- left, step 847,495,279: `A>0 1 0^9 1^7 0^17 1^13 0^2 1^4 0^11 1^4 0^5 1^4 0^5 1^7 0^11 1^19 0^8 1^4 0^5 1^4 0^2 1^4 0^5 1^16 0^8 1^16 0^11 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^5 1^7 0^5 1^7 0^2 1^7 0^2 1^10 0^2 1^4 0^2 1^16 0^2 1^10 0^11 1^4 0^8 1^10 0^2 1^13 0^2 1^4 0^2 1^7 0^2 1^7 0^17 1^7 0^2 1^7 0^17 1^19 0^8 1^4 0^2 1`
- left, step 937,230,700: `A>0 1 0^9 1^7 0^17 1^13 0^2 1^4 0^11 1^4 0^5 1^4 0^5 1^7 0^11 1^19 0^8 1^4 0^5 1^4 0^2 1^4 0^5 1^16 0^8 1^16 0^11 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^5 1^7 0^5 1^7 0^2 1^7 0^2 1^10 0^2 1^4 0^2 1^16 0^2 1^10 0^11 1^4 0^8 1^10 0^2 1^13 0^2 1^4 0^2 1^7 0^2 1^7 0^17 1^7 0^2 1^7 0^17 1^19 0^8 1^4 0^2 1`
- right, step 808,222,587: `1^9 0 1^2 0 1^8 0 1^2 0 1^2 0 1^5 0 1^5 0 1^11 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^2 0 1^14 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^11 0 1^5 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^8 0 1^5 0 1^2 0 1^5 0 1^14 0 1^2 0 1^8 0 1^8 0 1^8 0 1^2 0 1^5 0 1^17 0 1^11 0 1^2 0 1^2 0 1^2 0 1^5 0 1^5 0 1^2 `
- right, step 823,887,051: `1^9 0 1^2 0 1^8 0 1^2 0 1^2 0 1^5 0 1^5 0 1^11 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^2 0 1^14 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^11 0 1^5 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^8 0 1^5 0 1^2 0 1^5 0 1^14 0 1^2 0 1^8 0 1^8 0 1^8 0 1^2 0 1^5 0 1^17 0 1^11 0 1^2 0 1^2 0 1^2 0 1^5 0 1^5 0 1^2 `

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 20, history 1 up to width 20, history 2 up to width 13, history 3 up to width 12, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 0 under the head, 1 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/explainer.html`](../../pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/explainer.html)
- [`pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/proof-status.html`](../../pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/check.sh
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py test 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py validate 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC 2e6
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`](../1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD`](../1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F; it is this table started in state D

<!-- end of related machines -->
