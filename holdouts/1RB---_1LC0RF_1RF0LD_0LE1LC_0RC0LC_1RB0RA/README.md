# 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA

bbchallenge id 10753, group G08 (two-sided sqrt growth). Whether it halts from blank tape is **open**. Pages:
[`explainer.html`](../../pages/holdouts/1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA/proof-status.html), both built from
[`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1LC | 0RF |
| C | 1RF | 0LD |
| D | 0LE | 1LC |
| E | 0RC | 0LC |
| F | 1RB | 0RA |

## What it does

A bouncer over a period-2 background. Both ends grow like the square root of the step count; the tape is `1010...`
cut into domains by small defects that move from sweep to sweep.

**Where it can halt.** Only in A reading a 1. A is entered only from `F>1` (0RA), so the machine halts exactly when
`F>1 1` occurs. In the first 10^8 steps A is entered 267,524 times, always onto a 0 (`c/haltwatch.c`). The background
has no two adjacent 1s, so a halt needs a defect.

**The tape** (`py/snapshots.py 1e8 L 400`):

    75183174 E>0 0 (01)^4 0000 (10)^6 1 (10)^4 000 (10)^20 000 (10)^16 000 (10)^26 1 (10)^20 (01)^17 00000 (10)^17 ...
    85674864 E>0 0 (01)^3 (10)^32 1 (10)^16 (01)^5 (10)^20 000 (10)^14 000 (10)^14 000 10 (01)^18 0000 (10)^27 ...

Domains of 3 to about 100 periods; defects `000`, `0000`, a lone extra `1`. The rules that move them are in "The run as
one recursive map" below.

## What is proved (Lean)

The recursion of the next section (`lean/Recursion.lean`), and the generated `lean/Blank.lean`: the halting configurations, no halt in 10^4 steps (kernel) and 10^7
(`native_decide`).

## Computed / observed

- No halt in 10^9 steps (`tools/c/triage.c`); density of 1s 0.501.
- The halt-entry counts (`c/haltwatch.c`) and the domain picture (`py/snapshots.py`).

## Open, and next steps

- Classify the defects (how each one is changed when the head sweeps over it in each direction, and what two
  defects produce when they meet). If the set of defect types is finite and closed, a closed-language argument with
  the background as `(10)*` could prove non-halting.
- The rules are now exact (next section). What is missing is a reason why the borders can never collide in the halting way, or a halt.

## The run as one recursive map, and the base-3 ruler (25 December 2026)

Cut the tape where two neighbouring cells are equal (a *border*, `00` or `11`). A *call* is C on a 1.
`lean/Recursion.lean` proves seven rules `Ret L e L'`, for all lengths: a call with `L` on its left comes back to the
cell on its right, in B or F, with `L'` on its left, and touches nothing further right (`Ret.sound`). From one visit to
the right end to the next there is exactly one call (`end_step`), so the run is the iteration `Z -> 0 :: L'`,
`Ret Z e L'`, from the blank tape. If every call comes back the machine never halts (`not_halts_of_orbit`).

**Where the 3 comes from.** Seen from a fixed call cell, a border is 4n+4, then 4n+5, then 4n+7 cells away, then 4n+4
again. The first two calls turn back at it and the third passes (`border_4`, `border_1`, `border_3`) and makes three calls
of its own beyond it, two from one cell and one from two cells to the right.

**The ruler (measured, `c/domains.cpp`).** Number the trips from the right end i = 9q + s and write 8q + 1 = 3^v u.
Blocks passed: s = 2, 4, 5, 7 none; s = 0, 6 one; s = 1, 8 exactly v + 1 if u = 1 mod 3, else 7 or more; s = 3 exactly
v + 2 if u = 2 mod 3, else 7 or more. 439,794 trips (8e11 steps): no exception for v <= 5 after trip 5,201. For v >= 6 about
half the trips differ: deeper blocks have not settled. The "phase shifts" seen when trip depths are measured in cells
come from the block lengths; counted in blocks there is none after trip 5,201.

**Halting.** `halts_of_third`: a call passes a border right beyond its own cell, its third inner call comes back in F, and a
1 is on its right. In a search over the first 1 to 3 blocks of length up to 7, with long blocks beyond, only triples of
tiny blocks led there. In 7e11 steps three neighbouring lengths never sum to less than
17 (two: 4). It is not impossible by the rules: random lists of 12 blocks of 6 to 16 cells, called from random cells, reach a
halting third call 11 times in 6.4 million lists (`c/recursion.cpp rand 6 16 SEED 55`, seeds 1 to 3).

**Odds of a halt (25 December 2026, heuristic).** The model says the machine halts, but only around 10^21 to 10^24 steps.
It multiplies two measured rates.

1. *Near misses.* `c/recursion.cpp near K0 K1 SEED SECONDS` takes the real tape at step K0, lengthens every block by a
   random multiple of 4 and runs on to K1. No run halted. How often three neighbouring blocks have a given sum, per run:

   | steps | runs | sum 13 | sum 15 | sum 17 | sum 21 | sum 25 |
   |---|---:|---:|---:|---:|---:|---:|
   | 10^8 to 10^9 | 2,795 | 0 | 0.0004 | 0.005 | 0.44 | 71 |
   | 10^9 to 10^10 | 3,052 | 0.002 | 0.006 | 0.034 | 1.5 | 230 |
   | 10^10 to 10^11 | 499 | 0.07 | 0.15 | 0.39 | 5.2 | 750 |
   | 10^11 to 10^12 | 107 | 0.01 | 0.06 | 0.34 | 16 | 2,300 |

   Sums 21 and 25 grow by a factor of 3 to 3.5 per tenfold of steps, like steps^0.5. Sum 13 is rare and comes in clusters
   (one hit in the last row), so its rate is uncertain by about ten.
2. *Near miss to halt.* Random lists (`rand 6 16`) halt about once per 50 triples of sum 7. In lists of 10 to 25 cells
   sums 7 and 13 come as 2 to 411, which gives about 1.5·10^-4 halts per triple of sum 13. Those lists themselves never halted.

Together: about 10^-6 to 10^-5 expected halts between 10^11 and 10^12 steps, growing like steps^0.5. The simulator makes
about 5·10^7 calls per second and steps grow like calls^1.28, so a day of one core reaches about 2·10^17 steps with a
chance of 0.1 to 1%. Brute force is not worth it. The model assumes that the real run meets tiny triples like a perturbed
one; the real run agrees so far (one sum of 17 or less in 7·10^11 steps), but a hidden rule could forbid them.

**Closed-set search that fails.** Windows of 2 to 4 blocks on the left stack, with the right side exact by the recursion,
lengths exact below 8 to 25 and mod 4 above: each setting reached a halt in the abstraction or ran out of its 100 seconds.
Any single block can shrink to length 1, and the windows lose which neighbours shrink together.

Both programs were compared with direct simulation (state and number of 1s): `domains` at its first 300,000 events, an
earlier copy at 3,000,000; `recursion` at four times up to 1e9 steps.

## The right end is a settled base-3 counter (27 December 2026)

Measured, not proved (`DUMP=1 c/domains.cpp` to 10^11 steps, 155,484 trips from the right end; `py/settle.py`). At the end of
each trip, list the blocks left of the head, nearest first (sometimes a block of length 2 stands in front and shifts the list by one):

    trip 155,476:  138220  23054  18  49  94  161  216  658  9921  599  3031  1855 ...

* **Two blocks grow.** The first gains exactly 24 cells and the second 4 cells every 27 trips (648 and 108 every 729), at
  every trip from 20,000 on.
* **Behind them, a counter with blocks of fixed size.** Block k (k = 3, 4, ...) repeats exactly, length for length, with
  period 27, 243, 729, 2,187, 6,561, 19,683, 59,049 trips for k = 3 to 9. Its length only wiggles by a few cells as the
  borders move (block 3: 18 to 30; block 4: 41 to 54; block 5: 81 to 97); it does not grow.
* **The counter settles one block at a time.** Blocks 3 to 6 repeat from the start, block 7 from trip 7,941, block 8 from
  20,700, block 9 from 83,313; blocks 10 and 11 had not settled by trip 155,484. Each new block settles at about the time
  the counter first reaches it.
* **Settled blocks are long.** The shortest settled block is 18 cells, while a halt needs three neighbouring blocks with a
  sum of 7 or so (`halts_of_third` above). Further left the tape is the old irregular heap, with blocks of 7, 11, 12 cells.

So the halting question is about the counter's frontier, where its deep trips (the ruler's "7 or more blocks") reach into
the old heap. A proof could go in two steps: the settled counter for every tape beyond it (as the driver of
[`halving-cascade`](../halving-cascade/README.md), section 6), then what a deep trip does to the heap.

## Calls depend on the block lengths mod 4 (27 December 2026)

`py/calls.py` writes the seven rules `Ret` of `lean/Recursion.lean` as a function on bit lists; `python3 calls.py check` confirms
that iterating it gives the tape of the machine at its first 300 visits of the right end. With it (`python3 calls.py mod4`):
lengthen every block of 10 or more cells of a real tape by a multiple of 4, and in 1,146 of 1,200 trials the call makes the same
rules in the same tree, only with longer zigzags; the other 54 have a short block in the way. So on long blocks a call depends only
on the lengths mod 4, which is the handle for proving the counter for blocks of any length.

It is not yet a short rule. The residues mod 4 of the first k + 1 blocks decide those of the first k at the next visit (a few
exceptions, all in the last block), but they take 10, 31, 89, 253 and 746 values for k = 2 to 6 (6,000 visits), and the
digits of the counter are not single residues: a block's residue follows a cycle of 12 visits that also moves its neighbours.
The base-3 digits have to be read off the positions of the borders, and that encoding is not found.

## The digits are the borders (27 December 2026)

Measured with the call rules (`py/digits.py`, visits 2,000 to 8,000 of the right end, every second visit). Number the borders (two
equal neighbouring cells) from the head and take each one's distance from the head mod 4. Border k repeats with period exactly 3^k
visits for k = 1 to 8 (checked to 30,000 visits). Within the period it holds one position for 3^(k-1) visits, a second one for the
next 3^(k-1), and in the third stretch it flickers between two values in the rhythm of the borders before it:

    border 1:  2 1 0
    border 2:  1 1 1  0 2 2  3 3 3
    border 3:  2 (9 times)  0 (9 times)  3 1 1 1 3 3 3 1 1

So the counter is an odometer whose k-th digit is the position of the k-th border. This fits the three positions of `border_4`,
`border_1` and `border_3` in `lean/Recursion.lean`: two calls turn back at a border and the third passes and works on the next
one; the flicker is the third stretch, where calls pass. The mod-4 residues of the blocks (previous section) mix neighbouring
digits, which is why they looked irregular. What a proof needs is that the three calls of a pass act on the deeper borders as one
step of the next digit. That is not yet shown.

## One pass per level, down to the old tape (27 December 2026)

`py/levels.py` counts the rules `pass` and `pass'` in the call tree of each visit of the right end (visits 1,000 to 4,000). Every
second visit makes a pass at the top, and of its three inner calls none, the middle one, or the first and the last pass in turn, in
strict rotation (500 times each). On average exactly one pass happens at each nesting level per visit, 1.000 to 1.03 down to level
about 50, then fewer down to level 110, about the number of blocks of the tape. So the three calls of a pass carry one step on to
the next level, which is the odometer of the previous section, but the chain does not stop inside the settled part: a visit's
calls reach deep into the old blocks, where lengths of 7 or 11 cells occur.

This is where an induction on the borders has to stop. A lemma of the form "a call into a list of long blocks returns a list of
long blocks" needs a lower bound on the lengths, and the old blocks do not satisfy it (the windowed closed-set searches above
failed for the same reason: a single block can shrink to length 1). So proving the counter part in Lean would not by itself say
anything about halting; the old blocks have to be followed too.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 16, history 1 up to width 14, history 2 up to width 13, history 3 up to width 12, LRU history up to width 2 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 1 under the head, 1 right, 1 two right; C with 0 under the head, 1 right, 1 two right.

## Exact long run (stack family "halving", December 2026)

`c/chunkrun.c` runs the machine exactly with 16-cell chunks whose transitions (state, entry side, content) are
computed once by single steps and memoised: about 1.5·10^9 steps a second, ten times `tools/c/tmrun.c`. It agrees
with its own single-step mode (`PLAIN=1`, same tape hash after 1,234,567,891 steps) on this machine and the seven
other sweeping machines of the family. **No halt in the first 240,000,000,023 steps** (trusted; 332,348 ones,
tape hash f0d8107e72b7d869). The run is registered as the longrun job `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA-chunkrun-1e13` (to 10^13 steps, checkpointed;
`python3 /mnt/project-files/tools/longrun/longrun.py run 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA-chunkrun-1e13 --who ...`).

```sh
gcc -O2 -o chunkrun holdouts/1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA/c/chunkrun.c && ./chunkrun 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA 240000000023 1e10
```

## DeepMind's stack reduction and its halting doorway (December 2026)

DeepMind's reduction (cryptids PR 58, `M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean`) reads the tape as runs of
0s separated by blocks of 1s of length 1 to 3 on the left and 1 to 2 on the right, in three modes (A and F moving
right, D moving left). Its theorem `exc2_halts` (Lean, their repository, by well-founded induction) says that
**D on a 0 with `0 1 1 1 0` to its right halts, whatever the rest of the tape** (`cfgGen .MD gL ((0, 2) :: GR)`,
a right block of three 1s next to the head). `py/exc2check.py` confirms it on 3,000 random small stacks (all halt,
within 866 steps). On the run (`c/exc2watch.c`, 10^10 steps): D reads a 0 with `0 1 0` to its right 828,267,678
times, with `0 1 1 0` 2,750,029 times, with `0 1^m 0` for m ≥ 3 never (other right contexts: 2,752,021). So the
question is whether a right block of three 1s ever reaches the head in mode D. There is no era map with large
counts here: the stack is a long list of small entries, so a sweep costs time linear in the tape, and the runs
above are plain (memoised) simulation.

## Halting reduces to one event (14 December 2026)

DeepMind's macro stepper `gstep` (above; ported in `py/gstep.py`, which agrees with the machine step for step: the first
14,827 macro configurations all occur, in order, in the first 60,000 steps) works on two stacks of items
(a, m) = `0^(a+1) 1^(m+1)`. It returns no successor only when the right stack's top item is (0, m) with m ≥ 2.

**Lemma (by inspection of `gstep`; also checked on 296,887 random configurations).** Call the right stack *good* if
every item is (a, 0) or (0, 1). From a good right stack, every `gstep` keeps it good and has a successor, except one
case: mode D with left top (0, m), m ≥ 1, and right top (0, 1). There `bump3` turns the (0, 1) into (3, 1), and a
later right move makes (1, 1) and then (0, 2), the halting doorway. A synthetic test shows that this chain does reach
the doorway: from D with left `(0,1) (0,0)^20` and right `(0,1) (0,0)^20`, after 97 macro steps. The proof of the
lemma: the only operations on the right stack are pushes of (0, 0), (0, w+1) made from (1, w), (d−2, w) made from (d, w),
and `bump3`. With w = 0 the first three keep the stack good, and `bump3` keeps it good unless the top is (0, 1).

So **the machine never halts if, whenever it is in D on a 0 with at least two 1s on its left, the right side does
not read `0 1 1 0`**. That is the single event `11 D>0 0110`. In the run it never happens: in 10^10 steps, D on a 0 with
`11` on its left sees `0101` on its right 2,735,227 times, `0100` 16,660 times and `0000` 1,857 times, and `0110` never
(`c/bumpwatch.c`). This is sharper than the doorway count above. The right block of three 1s needs this event first.

**Closed-set searches that fail.** None of these finds a closed set. An n-gram closed-position search on the stack
alphabet, with joint windows on both sides and items capped, fails for windows of 2 to 6 items. The same search with
each run of (0, 0) items compressed to one token (its length 1, 2, 3, or larger even or odd) fails for windows of 2
and 3 tokens. A backward search from the event over prefix patterns does not close: its size grows about fivefold
per item of context. Each failure is a spurious joint context, for example D with left top (1, 0) and right
`(0,0) (1,0)`. Then a pa1 turn gives F with left top (0, 1) facing a right (1, 0), and the next D step bumps a (0, 1).
In the real run two non-(0, 0) items are never adjacent on either stack, but the window abstractions lose that across
long runs of (0, 0). A proof needs a two-sided, sweep-level invariant.

## A defect gas on `10` (14 December 2026)

The G10 defect-gas toolkit (`tools/defectgas/`) runs on this machine unchanged. Its 10^9-step collision census and
the walls that can halt are in `../F11_SEAS.md`, group A.
