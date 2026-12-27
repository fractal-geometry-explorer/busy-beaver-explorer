# 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD

bbchallenge id 174142, group G08 (two-sided square-root growth). Whether it halts from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LC | 0RF |
| C | 1LD | 1RC |
| D | 1LA | 0RE |
| E | 1LB | 1RD |
| F | --- | 0RD |

## What it does

A two-sided bouncer. Each time the head reaches a fresh cell at the left end the tape is
`A>0 1 1 0` followed by blocks `1^m 0`; 99.7% of them have m = 4k+3 (in 10^8 steps), k irregular and changing from
sweep to sweep, each k about half as common as k-1. At the right end
the tape shows runs of 1s of length 1 mod 4 and stretches of `(01)^j`.

Shift rules (Lean, any n): `C> 1^n -> 1^n C>`, `1^n C>0 0 -> C>0 0 1^n`, `D> (11)^n -> (01)^n D>`,
`E> (11)^n -> (10)^n E>`.

## How it would halt

F0 is the only halting transition. F is entered only from B1 (`enter_F`). B is entered from A0 and E0
(`enter_B`); E is entered only from D1, after which B reads the 0 D wrote (`enter_E`, `via_E_safe`). So a halt needs
`A>0 1 0` (`halt_A`). `A>0 1 1 0 -> 1 0 A>0 1` in four steps (`achain`), so the halting tapes are exactly
`A>0 1 (10)^n 0` (`halt_chain`, any n). In 2*10^9 steps A reads 0 only in front of `111` or `11011` (`c/evt.c`).

## What is established

- **Kernel** (`lean/Halt.lean`): `halt_F`, `halt_B`, `halt_A`, `enter_F`, `enter_B`, `enter_E`, `enter_A`,
  `via_E_safe`, `achain`, `halt_chain`.
- **Kernel** (`lean/Rules.lean`): `cright`, `cleft`, `dright`, `eright`.
- **Kernel** (`lean/Sweep.lean`, `lean/Bulk.lean`): the round trip is a running XOR on 4-cell letters, away from the
  ends, in both modes of the leftward sweep (`block_C`, `block_D`, `pair_D`, `pair_D2`, `right_sweep`, `left_sweep`,
  `outR_eq_LT`, `outWord_running_xor`, `round_trip`, `left_sweep2`, `round_trip2`, `outWord2_running_xor`).
- **Kernel / native** (`lean/Blank.lean`): the halting configurations; no halt in 10^4 / 10^7 steps.
- **Kernel** (`lean/ListProg.lean`): the whole machine as a list program of two rules, and `halts_iff`.
- **Kernel** (`lean/FoldMany.lean`): 2^j round trips as one operation; **native** (`lean/FoldFar.lean`): no halt in 10^17 steps.
- **Trusted** (C): no halt in 1.01·10^13 steps (`c/listprog.c`); no halt in 10^11 steps (`c/longrun.c`); what A sees when it reads 0 (`c/evt.c`); the round trip is
  a running XOR on 4-cell letters (`py/xor_check.py`, 2·10^8 steps).
- **Heuristic**: the 4k+3 block form at the left end.
- **Failed**: window CTL (K <= 7), n-gram CPS (`tools/c/ngramcps.c`): plain at widths 4, 6, 8, and with LRU history (`-U`) or fixed history 2 and 4
  (`-H`) at widths 3 to 9, all UNKNOWN or over the configuration limit; also `-U` at widths 10 and 12 and `-H 2` at width 10: UNKNOWN.

## The round trip is a running XOR (5 December 2026)

Read the blocks as 4-cell letters: s = `1110` and c = `1111`, so a block `1^(4k+3) 0` is the word c^k s (s = 1,
c = 0). Then one round trip replaces the letter word z by its running XOR: the word before the trip is the XOR of
neighbouring letters after it, `z_before(i) = z_after(i+d) xor z_after(i+d-1)`, i.e. backwards in time the list
evolves by the XOR cellular automaton (rule 102). This is the same map as in the rule-102 bouncers
(`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` and its five siblings, where it is proved in Lean), on a different table.

* Found blind by a cellular-automaton fit on cells (`tools/cafit/cafit.py`; all 22 machines of the class in
  `holdouts/recent-proofs/followup/ca-fits.md`): radius 2, backwards in time, `earlier[p] = 1 xor later[p-2] xor
  later[p+2]`, the same 7-window table as the rule-102 bouncers and the Pascal bells.
* Checked letter by letter (`py/xor_check.py`): 4,608 round trips in 2·10^8 steps, 9,272,527 letters, one shift d
  per stretch between defect blocks (length not 3 mod 4; rare, seen coming from the left end), 6
  mismatches, all within eight letters of the left-end layer.
* **Proved in Lean** (kernel, `lean/Sweep.lean` written by `py/ca.py`, and `lean/Bulk.lean`). Rightward sweep: the
  head alternates between C and D from block to block, `C> 1^(4n+3) 0 -> 1^(4n+2) 0 1 D>` (`block_C`, 4n+6 steps)
  and `D> 1^(4n+3) 0 -> (0101)^n 0 1 1 1 C>` (`block_D`, 4n+8 steps), so the output records the parity of the
  blocks read so far (`right_sweep`, any list of blocks). Leftward sweep: one rule per pair of blocks,
  `0 1 1 1 1^(4a+2) 0 1 (0101)^b 0 1 1 D> 1 1 0` to `0 1 1 D> 1 1 0 1 1 (1111)^a 1 1 0 1 (1101)^b 1 1`
  (`pair_D`, 20a+8b+28 steps; inside the pair the head zigzags), and the pair comes back as
  `(1111)^(a+1) (0111)^(b+1)` (`left_sweep`, `DO_eq`). The rightward sweep leaves exactly what the leftward one
  reads (`outR_eq_LT`). As letter words, blocks `0^a 1 0^b 1 ...` (s = `1110` = 1) come back as
  `0^(a+1) 1^(b+1) ...` (t = `0111` = 1, on a grid one cell over), and `outWord ps ++ [0] = 0 :: pxor 0 (inWord ps)`
  (`outWord_running_xor`). `round_trip` puts it together: given the turn at the right end (a hypothesis), the
  round trip maps any list of blocks to the running XOR of its letter word. The other mode of the leftward sweep
  (below) is proved the same way (`pair_D2`, `left_sweep2`, `round_trip2`, `outWord2_running_xor`), so the bulk is
  covered in both modes. The two ends are not covered.

So the bulk is understood; halting is decided at the ends (A reads 0 only at the left end, in front of `1 1 1` or
`1 1 0 1 1`; a halt needs `A>0 1 (10)^n 0`).

## The two ends are coupled (5 December 2026)

The next aim was to read each end as a small machine fed by the blocks, as for the right end of
`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`. That does not work here: the ends are not decoupled from each other.

* **The leftward pass has two modes.** In mode 1 it reads the blocks as (C-block, D-block) pairs (`pair_D`). In mode 2
  it reads them as (D-block, next C-block) pairs:
  `X 0 1 (0101)^b 0 1 1 1 (1111)^a 1 1 0 D> 1 1 0` to `X 0 D> 1 1 0 1 1 0 1 (1101)^b 1 1 1 (1111)^a 1`
  (32a+8b+40 steps, `pair_D2` in `lean/Sweep.lean`). The letters that come out are the same, on a grid two cells
  over; this mode is proved in Lean too (`left_sweep2`, `round_trip2`, `outWord2_running_xor` in `lean/Bulk.lean`:
  pair (b, a) comes back as `(0111)^(b+1) (1111)^(a+1)`, and the word is the running XOR started from 1, since the
  mode starts after an odd number of blocks). The mode is set at the right end, and a pass keeps it almost always to the left end. So
  each round trip one bit goes from the right end to the left end, although in the bulk the letters only carry
  information rightwards (the running XOR starts at the left).
* **A change near the right end reaches the left end within a few round trips** (`c/endpert.c`). One letter s was
  turned into c by merging two blocks, 40, 400 or 2,000 cells from the right end, at a left visit after 3·10^7,
  6·10^7, 10^8 or 1.5·10^8 steps. In all 12 runs the leftmost 150 cells differed by the 1st to 5th left visit after the
  change.
* **The left end is not a small machine fed by one bit per round trip** (`c/leftvisits.c`, 8,301 left visits in
  2·10^9 steps). Take as key the head offset, the state and the leftmost w cells at a left visit, and count the
  different leftmost w/2 cells at the next visit. At w = 80 there are 4,527 keys. Of these, 816 have two or more
  outcomes and 89 have three to eight. So the cells within 80 of the left end receive more than one bit per trip.
  At w = 120 almost every key occurs once, so the count no longer says anything.

(Answered on 27 December, see the next section: the left end is a stack.) So a halts-iff in terms of two small end machines is not available: the left end is fed by the mode bit, whose value
depends on the whole tape (the pairing of the blocks seen from the right end), and also by more than that bit.

## The whole machine as a list program (27 December 2026)

Both ends of the tape and every turn inside it are now covered. At the stops used here A reads a 0, and the tape is two
lists of numbers, the lengths of its runs of 1s with one 0 before each run (runs of length 0 are allowed): the **stack**
on the left of the head, nearest run first, and on the right the **first block** m and the **other blocks**. A list that
runs out is read as 0, 0, 0, ... One step:

* **m = 3**: go into the stack. Take its nearest run t and the next block b, and do `pop(t, b + 4)`.
* **m ≥ 4**: put 1, 0, 0 on the stack and read the blocks m - 4, x1, x2, ... in turn. A block x in the 1st, 3rd, 5th, ...
  place leaves x/2 (rounded down) runs of length 1 on the stack. A block y in the 2nd, 4th, ... place leaves one run of
  length y + 2. The head turns at the first *even* block in an odd place (the blank tape after the last block is the block 0).
  Then take the nearest run t and the next block b, and do `pop(t, b + 1)`.
* **pop(c, n)**: take two runs d and e off the stack. If d is even, stop: e + 1 goes back on the stack and the new first block
  is n + c + d + 1. If d is odd, a finished block n + c + d - 1 goes in front of the blocks, and `pop(e, 2)` follows.

`lean/ListProg.lean` proves this from the machine table, for every stack and every list (`conf_next`; kernel, no
`native_decide`). After 20 steps from blank tape the machine is at the stop with stack 1, first block 3 and no other blocks. **The machine
halts if and only if the list program from there reaches the first block 4 with no other blocks** (`halts_iff`); the stack does
not matter. So the question is about a program of two rules, with one bit of each number deciding what happens.

This replaces the picture in the two sections above. The mode of the way back is the parity of d. The left end was not a small
machine because it is a stack: every trip leaves a few runs there, and some trips take many of them off again. The running XOR is what
the two rules do to a long list of odd blocks. Most blocks have length 3 mod 4, but the rules need nothing about the lengths.

Checks: `py/listprog.py check` (random tapes against the machine), and `c/listprog.c check`, which runs both side by side from blank tape
and compares the whole tape and the step count at every stop.

DeepMind's file for this machine (see `OUTSIDE.md`) has the single moves as rules on two lists of pairs. The list program here has them put
together into complete steps, the turns included, with the halting condition as an "if and only if".

### How likely is a halt?

A halt needs every block on the right to be used up, so the stack would have to hold the whole tape. `c/listprog.c run 1024000`
followed the machine to 1.01·10^13 steps (1,024,000 trips to the right end, 7,071,431 stops) without a halt. The tape is then 3,711,236 cells
long with 463,505 blocks, and the stack was never higher than 296 cells. The share of trips that end with a stack of at least
h cells falls by a factor of 10 for about every 55 cells:

| h | share of trips |
|---|---|
| 0 | 1 |
| 40 | 0.22 |
| 80 | 0.04 |
| 120 | 0.0073 |
| 160 | 0.0013 |
| 200 | 0.00027 |
| 240 | 5e-05 |
| 280 | 8.8e-06 |

If that goes on, a stack as long as the present tape has a chance of about 10^-68,000 per trip, and the tape grows by 3.6 cells per trip. This
is an extrapolation from 296 cells to 3,711,236, not a proof.

Small tapes do halt often. With random stacks and one block 51% halt within 300 stops, with 5 blocks 4%, with 10 blocks 0.2%
(`py/listprog.py small`). So no simple rule of parity or remainder keeps the machine from halting: it had its chance in the
first few hundred steps. A proof that it never halts would have to bound the height of the stack along this one irregular run.

### Two proof ideas that cannot work

* **"The list is too long to run out."** Take the first block 6, then any number of blocks 3, then a last block 2. Each step moves one block
  to the stack, and the machine halts, whatever the stack is (`threes_halt`, kernel). So halting tapes have lists of every length, and a
  proof has to use more about the run than how long its list is.
* **"Some quantity stays fixed and rules out the last stop."** `py/invariants.py` searches all linear combinations, modulo 2, 3, 5 and 7, of 37
  features of a stop (lengths, sums, alternating and weighted sums, counts by remainder mod 4, squares, products). None is conserved
  along the run from blank tape. This covers those features only.

### Uniform tapes halt, and this one never gets near

The row of blocks 3 of `threes_halt` can come out of a single trip. `lean/OneBlock.lean` (kernel): from first block 5 with the other
blocks 1, 4k + 4, the next stop has first block 6 and the blocks 3, ..., 3, 2 (k times 3), so **the machine halts, for every k
and every stack** (`next_one_block`, `one_block_halts`). In letters, one long block is a word of cs, and the trip turns it into a word of ss, whose blocks
3 the stack then takes in one after the other.

So a natural way to a halt is a tape that is uniform almost from end to end. `c/uniform.c` measures how close the run comes: over 243,000 trips the
longest single block or row of blocks 3 had 128 cells, on a tape of 881,566 cells (looked at every 97th trip after the
first 2,000). It grew like the longest run of equal coin tosses, not like the tape: 64 cells after 1,000 trips, 88 after 9,000, 100 after 81,000.
This is a measurement; it is not proved that a halt must come this way.

### A proved run of 10^12 steps

`lean/Far.lean` gives every step of the list program its exact number of machine steps (`nextT_sound`, for every stack and every list).
`lean/ListFar.lean` then runs the list program for 2,240,000 stops with compiled code: **no halt within the first 10^12 steps**
(`runs_1e12`, `native_decide`; before this, Lean had 10^7). The count agrees with `c/listprog.c`, whose own run of 1.01·10^13 steps
rests on a C program.

### Many round trips at once: a proved run of 10^17 steps

One round trip replaces the word of letters by its running XOR (above), and a running XOR is linear. So 2^j round trips of a long word
can be done with a short one. Cut the word into chunks of 2^j letters, leaving out some letters at each end. The two ends only ever see the XOR of
all chunks. Run the machine for 2^j trips with that XOR as the whole middle part. Then the new chunks of the long word are the
running XOR of the old ones, chunk by chunk, started from (old XOR) xor (new XOR). The short word is treated in the same way with chunks of half
the length, so the work for 2^j trips is close to 2^j trips of a word of a few hundred letters.

* `lean/Fold.lean` is the program. `lean/FoldWord.lean`, `lean/FoldTrip.lean`, `lean/FoldMany.lean` prove it for every tape of this
  shape (`trip_ok`, `run_ok`, `big_ok`; kernel): both modes of the way back, both ends of the tape, and a lower bound for the number of steps
  (at least 12 for each letter in each trip).
* A million trips take about 10 seconds, and the time grows only in proportion to the number of trips. The run of 10^12 steps of the previous section
  takes 5 seconds this way (40 minutes before).
* `lean/FoldFar.lean`: **no halt within the first 10^17 steps** (`runs_1e17`, `native_decide`, 26 minutes). The plain simulator makes the first 3,005,323
  steps; the fast run takes over with a word of 485 letters.
* At the end of that run the word has 128,917,300 letters (142,605,856 trips), and there are 88 cells left of it.
  Between the big operations these left ends never had more than 179 cells. They were looked at after each operation of 2^j trips only, not after every trip.

The method does not decide the machine: it needs the ends to be run trip by trip, and nothing in it bounds the stack.

## Open, and next steps

Open. The machine is now two rules on lists of numbers, proved in Lean with an exact halting condition. A halt is not to be expected.
A proof would need a bound on the stack: it shrinks as soon as two of its runs in the right places are odd, and what is needed is that this
happens before the blocks run out.

## Files

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | generated: the machine, its halting configurations, bounded runs from blank tape |
| `lean/Halt.lean` | how a halt comes about: the halting patterns and the ways into the halting state (kernel) |
| `lean/Rules.lean` | shift rules for any count (kernel, written by `tools/py/bbtools/symtm.py`) |
| `c/longrun.c` | the run from blank tape, with the tape's extent at powers of ten |
| `c/runhist.c` | the run lengths of the tape at every moment the head reaches a new cell |
| `c/trfreq.c` | how often each transition is used |
| `c/evt.c` | the tape around the head each time a given state reads a given symbol |
| `lean/Sweep.lean`, `py/ca.py` | the four macro rules of the round trip, both modes (kernel), generated |
| `lean/Bulk.lean` | the round trip on any list of blocks is a running XOR, in both modes (kernel) |
| `lean/ListProg.lean` | the whole machine as a list program, for every tape, and `halts_iff` (kernel) |
| `lean/OneBlock.lean` | one long block turns into a row of blocks 3 and halts (kernel) |
| `lean/Far.lean` | the list program with exact step counts (kernel) |
| `lean/ListFar.lean`, `lean/check_far.sh` | no halt within 10^12 steps (compiled code, about 40 minutes) |
| `lean/Fold.lean` | the fast run: 2^j round trips as one operation on the word |
| `lean/FoldWord.lean`, `lean/FoldTrip.lean`, `lean/FoldMany.lean` | its proof, for every tape of this shape (kernel) |
| `lean/FoldFar.lean`, `lean/check_fold.sh` | no halt within 10^17 steps (compiled code, about 25 minutes) |
| `c/uniform.c` | the longest uniform stretch of the tape along the run |
| `c/listprog.c` | the list program with exact step counts: against the machine, or alone for a long run |
| `py/invariants.py` | the search for a conserved quantity of the list program |
| `py/listprog.py` | the list program against the machine on random tapes; how often small tapes halt |
| `py/xor_check.py` | the running-XOR rule checked letter by letter on the run (uses `tools/cafit/snapturn.c`) |
| `c/endpert.c` | one letter changed near the right end: when the left end changes |
| `c/leftvisits.c` | the leftmost cells at every left visit (the determinism count) |

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 16 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..10; n = 11 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right, 0 two right.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/lean/check.sh
holdouts/1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/lean/check_far.sh      # the run of 10^12 steps, about 40 minutes
holdouts/1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/lean/check_fold.sh     # the fast run of 10^17 steps, about 25 minutes
cd holdouts/1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/c
gcc -O2 -o longrun longrun.c && ./longrun 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD 100000000000      # about 20 minutes
gcc -O2 -o runhist runhist.c && ./runhist 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD 10000000000
gcc -O2 -o trfreq trfreq.c && ./trfreq 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD 100000000
gcc -O2 -o evt evt.c && ./evt 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD 2000000000 A 0 0 6 | cut -d' ' -f4 | sort | uniq -c
```

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
