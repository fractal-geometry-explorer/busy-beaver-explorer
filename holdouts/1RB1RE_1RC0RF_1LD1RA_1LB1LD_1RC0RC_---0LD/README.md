# 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD

bbchallenge id 167030. Like its neighbour 1RB0RF_1LC1RD in this batch, every sweep rewrites the whole tape between two codes for a list of numbers: at the right end it is runs 1^(3k+2) separated by single 0s, at the left end runs 1^(3a+1) separated by 0^(3b+2); the numbers look irregular.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1RC | 0RF |
| C | 1LD | 1RA |
| D | 1LB | 1LD |
| E | 1RC | 0RC |
| F | --- | 0LD |

## What it does

The right side grows almost linearly (t^0.89), the left like t^0.30. Every sweep rewrites the whole tape. With
the head at the right end, the tape is a list of runs of 1s separated by single 0s,

    step 911,093,030:  1^9 0110 1^8 (011)^3 1^3 (011111)^2 1^6 (011)^6 1^12 0110 1^14 …    (0110 = 0 1^2 0)

and 11,715 of its 11,717 runs have length 3k + 2. With the head at the left end, the tape is runs of 1s of length
3a + 1 separated by runs of 0s of length 3b + 2:

    step 989,746,492:  B>0 1^13 0^5 1^4 0^5 1^4 0^5 1^4 0^2 1^12 0^4 1^16 (001111)^2 1^6 …

(6,115 of 6,128 runs of 1s, 6,124 of the runs of 0s). So the tape is one list of numbers written in two codes, and
each sweep translates it: the leftward sweeps in D and B erase runs of 1s cell by cell (`shift_l_D_1`,
`shift_l_B_1`, proved). The numbers themselves show no order. The same two codes are used by
1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC in this batch.

## The exact sweep map (5 December 2026)

The "two codes" are not a translation done by single sweeps. They are a **recursion**, and in the bulk of the tape
it is now decoded exactly and proved in Lean.

**The list.** Read the tape left of the head as blocks `1^(3k+2) 0`, a list of numbers k_1 … k_n, followed by a
tail `1^(3j+1)`. That is the right-end code. A **round trip** starts with the head in A on a gap of at least three 0s
just right of the tail. The head fills three cells, runs left, does its work, and comes back in A three cells further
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
No halting configuration occurs in a covered round trip. This is the table of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC with its states renamed (its D is A here, its C is D), started in another state. The same theorem is proved for
1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC and 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC in their folders.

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

## The cycle at the left end (25 December 2026)

The end where a halt must happen repeats: every 436 visits the machine adds 1,065 cells there and restores the same 499 cells. It is
the cycle of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, whose table this is with the states renamed. Lean proves there, for all three machines
(`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/Cycle.lean` and `CycleTwins.lean`: `cycle_B`, `escape_B`), that the end word
always runs through the whole cycle without a halt, and that some tapes with the same end word leave the cycle afterwards. So the cycle alone does
not decide this machine. In its own run the cycle starts at step 4,442,730 and has not broken in 10^11 steps
(312 returns, no halt). Details and programs: the README of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, same section.

Coming back to the cycle after leaving it does not rule out a halt either. `form_can_halt_B` (`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/CycleHalt.lean`,
kernel) is a tape of the form the cycle starts from, with another gap and other frames, that halts after 231,116 steps. Of 93,863 sampled
ways out of the cycle none halted (the README of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC has the details).

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the leftward sweeps in D and B turning a run of 1s into 0s (`shift_l_D_1`, `shift_l_B_1`) (`shift_l_D_1`, `shift_l_B_1`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

- Lean, kernel only (`lean/Sweep.lean`): the exact sweep map in the bulk (`round_trip`), see above.

Everything else above is measured on runs (heuristic), not proved.

## Open

Whether it halts. The bulk of every sweep is the proved map above, which never halts; what is open is the left end
of the tape, where the recursion bottoms out (see the section above and "For later").

## Three cells at a time (26 December 2026)

The whole machine is now a short map, left end included: between moves it stands in one state, and the next three cells decide what it does. It halts from blank tape if
and only if that map some time finds the cells `010` (`halts_iff_D` in [`lean/Three.lean`](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/Three.lean) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, kernel, stated for that table; this machine is it with the states renamed).
The table of the rules is in the [README](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC.

## The rare moves are one list, repeated (28 December 2026)

From move 530,994 of the short map on, every return to the end where a halt must happen makes the same rare moves: 413 times `110` and 294 times `011`, then one
more `011` (5·10^9 moves, trusted). There was one break, at moves 10,249,021 to 14,004,658: two irregular blocks left over from the start were met far from that end and set off 171 moves `110` and 170 moves `011`; from move 37,595,384 on there was none. The frames in the middle of the tape do not repeat. So the many harmless single 1s of this run are one pass made again and again, not many
independent chances. Program and details: the [README](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, same section, started in state D.

## For later

Decode the left end: the base cases of the recursion, where the leftmost block `1^(3e)` is consumed and rebuilt and
the cell alignment of the round trip shifts by one or two. A halt can only come from there. Useful starting points:
`py/sweepmap.py run` (in 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC) steps the machine only in those places, and the
base calls seen in the first 10^7 steps have e ∈ {1, 3, 5, …, 11} and at most one block between the leftmost block
and the call. Then prove the base cases in Lean the way `lean/Sweep.lean` proves the bulk.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/lean/check.sh
python3 holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py test 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py validate 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD 2e6
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 22, history 2 up to width 13, history 3 up to width 14, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right, 0 two right.

## Pages

- [`pages/holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/explainer.html`](../../pages/holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/explainer.html)
- [`pages/holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/proof-status.html`](../../pages/holdouts/1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`](../1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/README.md): rename A→D, B→B, C→C, D→A, E→E, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`](../1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
