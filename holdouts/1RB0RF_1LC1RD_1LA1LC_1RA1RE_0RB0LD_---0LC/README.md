# 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC

bbchallenge id 73584. Every sweep rewrites the whole tape between two codes for a list of numbers: at the right end it is runs 1^(3k+2) separated by single 0s, at the left end runs 1^(3a+1) separated by 0^(3b+2); the numbers look irregular.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 1RD |
| C | 1LA | 1LC |
| D | 1RA | 1RE |
| E | 0RB | 0LD |
| F | --- | 0LC |

## What it does

The right side grows like √t, the left like t^0.19. Every sweep rewrites the whole tape. With the head at the
right end, the tape is a list of runs of 1s separated by single 0s,

    step 999,951,866:  1^9 0110 1^20 0 1^11 (011111)^2 0110 1^8 (011)^3 1^9 0 1^8 …    (0110 = 0 1^2 0)

and 9,832 of its 9,834 runs have length 3k + 2. With the head at the left end, the tape is runs of 1s of length
3a + 1 separated by runs of 0s of length 3b + 2:

    step 536,523,607:  A>0 1^13 0^5 1^10 0^5 1^4 0^5 1^16 0^8 1^4 0^5 1^4 0^11 1^7 …

(2,882 of 2,884 runs of 1s and all 2,883 runs of 0s). So the tape is one list of numbers written in two codes, and
each sweep translates it: the leftward sweep in C erases runs of 1s cell by cell (`shift_l_C_1`, proved). The
numbers themselves (k up to 13, a up to 13, b up to 11) show no order. The same two codes are used by
1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD in this batch.

## The exact sweep map (5 December 2026)

The "two codes" are not a translation done by single sweeps. They are a **recursion**, and in the bulk of the tape
it is now decoded exactly and proved in Lean.

**The list.** Read the tape left of the head as blocks `1^(3k+2) 0`, a list of numbers k_1 … k_n, followed by a
tail `1^(3j+1)`. That is the right-end code. A **round trip** starts with the head in D on a gap of at least three 0s
just right of the tail. The head fills three cells, runs left, does its work, and comes back in D three cells further
right, after a tail of a single 1.

**The map.** With the list written left to right (the last element is nearest the head):

    W(Q, x, 0 | j) = Q, x+2, 0^j                                              23 + 8j steps
    W(Q, x, m | j) = S_(m-1), 1, 0^j    (m ≥ 1)                               inner steps + 23 + 9m + 8j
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
No halting configuration occurs in a covered round trip. Its table differs from the other two only in row E. The same theorem is proved for
1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC and 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD in their folders.

**What is checked by machine** (`py/sweepmap.py`, trusted). `test` compares W with direct simulation on 2,000
random lists. The list, the tail and the step count agree in all 1,184 round trips that stay in the bulk, and
the other 816 reach the left end in both. `validate` runs an exact simulator that replaces every bulk round trip by the
map and steps the machine only where the recursion reaches the left end. After 2·10^6 steps its tape, head and state
equal a plain simulation for all three machines.

**Where the question now sits.** The map can never halt, so a halt can only come from a round trip that reaches the
left end of the tape. There the leftmost block has length 3e, and the base cases change the alignment of the cells
by one or two (a round trip can use four or five cells instead of three). Those cases are not decoded yet. They are
rare: in the first 10^8 steps of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC, 98.7% of the steps are covered by the map
(36,664 round trips jumped, 1.34·10^6 plain steps).

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the leftward sweep in C turning a run of 1s into 0s (`shift_l_C_1`) (`shift_l_C_1`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

- Lean, kernel only (`lean/Sweep.lean`): the exact sweep map in the bulk (`round_trip`), see above.

Everything else above is measured on runs (heuristic), not proved.

## Open

Whether it halts. The bulk of every sweep is the proved map above, which never halts; what is open is the left end
of the tape, where the recursion bottoms out (see the section above and "For later").

## Three cells at a time (26 December 2026)

The whole machine is now a short map, left end included: between moves it stands in one state, and the next three cells decide what it does. It halts from blank tape if
and only if that map some time finds the cells `010` (`lean/Three.lean`, `halts_iff`, kernel; `100` acts as `110` and `101` as `111` here).
The table of the rules is in the [README](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC.

## Does it halt? Probably, but far out of reach (27 December 2026)

`c/fast.cpp` (trusted) runs the three-cell map at 1 to 7·10^10 machine steps a second, with a table for moves inside a small window and with jumps over
stretches that repeat, which are kept as a count. It was compared with a plain simulation of the machine: the whole tape is the same at step 5,000,000,146 here, and near step 2·10^9 for
the table's start in state C and for the three starts of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC.

**Risky moves happen here.** A halt needs a single 1 between blanks. The harmless kind is made with exactly one 1 left of the head. A *risky* one is made by
the cells `100` or `110` before a blank with more than one 1 left of the head, or by `011` on a run of three ones. `halt_needs_risky` in
`lean/Three.lean` (kernel) proves that a halt from blank tape needs one of these moves first; `halt_needs_risky_C` says the same for the start in state C. The real run has made 9 in 7.5·10^11
steps and 15 in 1.1·10^13.

**Made-up tapes halt** (`./fast G R1 1e10` and so on: a gap and 60 random frames right of the head). 489 tapes were followed, most to 10^10 steps, some to
10^13. 32 halted, after 2,198 risky moves in all, so about 1.5% of the risky moves lead to a halt. The halt of tape R61 after 42,128,222 steps was confirmed with a plain simulation.

| between | tapes followed | risky moves per tape | halts |
|---|---|---|---|
| 10^7 and 10^8 steps | 487 | 0.5 | 3 |
| 10^8 and 10^9 | 484 | 0.9 | 5 |
| 10^9 and 10^10 | 479 | 1.5 | 12 |
| 10^10 and 10^11 | 96 | 2.4 | 4 |
| 10^11 and 10^12 | 56 | 2.4 | 5 |
| 10^12 and 10^13 | 51 | 2.4 | 1 |

**Heuristic.** From 10^10 steps on, every tenfold of steps brings about the same number of risky moves, and a halt with a chance of about 5%. So the machine probably halts, but even odds need
some 14 more tenfolds, which no run reaches. This agrees with the older estimate for 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA, this table started in state C, mirrored. A first version of this
section, from tapes followed to 10^10 steps only, took the early growth for lasting and expected even odds near 10^16 steps; that was wrong.

**The real run** has not halted in its first 3.4·10^14 steps (36 risky moves), nor has the start in state C in 3.0·10^14 (16). They come in bursts: 28 by 10^14 steps, then none until 2.7·10^14.
The jobs `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC-three-cell-halt-hunt` and `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA-three-cell-halt-hunt` are stopped with their checkpoints kept.

## For later

Decode the left end: the base cases of the recursion, where the leftmost block `1^(3e)` is consumed and rebuilt and
the cell alignment of the round trip shifts by one or two. A halt can only come from there. Useful starting points:
`py/sweepmap.py run` (in 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC) steps the machine only in those places, and the
base calls seen in the first 10^7 steps have e ∈ {1, 3, 5, …, 11} and at most one block between the leftmost block
and the call. Then prove the base cases in Lean the way `lean/Sweep.lean` proves the bulk.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/lean/check.sh
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py test 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py validate 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC 2e6
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 20, history 1 up to width 16, history 2 up to width 15, history 3 up to width 15, LRU history up to width 6 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 0 under the head, 1 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/explainer.html`](../../pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/explainer.html)
- [`pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/proof-status.html`](../../pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/proof-status.html)

## The left-end base calls (14 December 2026)

Observed, not proved (`../F11_SEAS.md`, group E; `py/basecalls.py`, `py/basesim.py`). In the first 10^7 steps the
recursion of the sweep map reaches the left end 7,596 times. Every time, the leftmost block is `1^(3e)` with e odd
(1 to 11) and at most one list element m lies between it and the failing call. A base call (e, m, j) with m = 0
is the bulk rule with the leftmost block as x (e → e+2). (1, none, j) returns e = 1 and the list `[0]^(j+2)`. All
the others end 3 + δ cells to the right instead of 3, with δ in {1, 2} depending only on (e, m), never on the tail j
(table in `../F11_SEAS.md`). In the run: 4,784 aligned base calls, 2,548 with δ = 1, 264 with δ = 2. A misaligned
call leaves blocks and tails of the wrong residue mod 3, which the bulk map does not cover. Extending `W` to them is
what remains.

## The left end does not repeat (25 December 2026)

1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, whose table differs only in row E, repeats the same 436 visits at its left end. This machine
does not (`c/leftwords.cpp`). In the first 10^10 steps it reaches a new leftmost cell 25,092 times, and the 512 cells next to it are
different each time; the relative shows only 2,769 different words in 36,133 such steps (10^9 steps). The run of the same table that belongs to
1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA (start state C) does not repeat either: 26,388 different words in 26,388. Short words do
run out: only 289 different words of 32 cells occur here. So the way the relative's cycle was proved does not carry over.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA`](../1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
