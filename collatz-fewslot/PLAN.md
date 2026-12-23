# Few-slot Collatz constants: target, measure, pilot results and search plan

Preparation for a search for more efficient constants for the fixed-width (few-slot) constructions around the draft
*A proposed L-hardness proof for Collatz prediction* (`collatz_logspace.pdf`, 19 December 2026). Nothing here
depends on the unverified growing-width argument (Sections 3 to 5 of the draft): fixed-width machines are checked
by exact integer arithmetic.

## 1. The objects

**Encoding.** Width n: records `X_i = b_i + 3^{a_i} H`, i = 0..n-1, sharing one 2-adic unknown H. Appendix B uses
`b_i = 1`, `a_i = i`; call `c = b_i` the *anchor* when all offsets are equal.

**Block** `(k, s, C)`. Substitute `H = r + 2^k m` with `r = 3^{-s} C mod 2^k` and rename `H' = beta + 3^s m`,
`beta = (3^s r - C)/2^k`. The block *realizes* the permutation g if for every slot i

    T^k(b_i + 3^{a_i} r) = b_{g(i)} + 3^{a_{g(i)}} beta,   u_k(b_i + 3^{a_i} r) = s + a_{g(i)} - a_i.

Then the encoding comes back unchanged and a token in slot i moves to slot g(i). Blocks compose
(`k` and `s` add, `C12 = 3^{s2} C1 + 2^{k1} C2`), and after the whole program the token's slot is read from the odd
count: `u = S + a_end - a_start`.

**Controlled instruction.** The packing of Section 6 needs the chunk layout `(k_j, s_j)` to be the same for every
input; only the residue may depend on an input bit. So two blocks with the **same (k, s)** form an instruction "if
bit v then sigma1 else sigma0". The two Appendix B blocks (54 and 62 steps) cannot be used this way; the shortest
controlled pair built from them is `AB` against `BA`, at 116 steps.

**Frames.** The compiler relabels slots as it goes (logical state L sits in physical slot `pi[L]`), so a source
instruction (alpha, beta) only needs a block pair whose *difference* `sigma1^{-1} o sigma0` equals
`pi o beta^{-1} o alpha o pi^{-1}`; the new frame `sigma0 o pi o alpha^{-1}` does not depend on the input.
(`groups.py`, checked in `test_frame_rule` and end to end.)

## 2. Efficiency measures

1. **Steps per controlled instruction** (primary). Every step of the program is one bit of the seed, so this is
   seed bits per instruction. For 5 slots and Barrington's theorem, the instructions that occur have a 5-cycle as
   difference, so the headline number is

       K5 = least K such that every one of the 24 five-cycles is the difference of two blocks
            sharing some (k, s) with k <= K   (one fixed encoding).

   Then every width-5 Barrington program with m instructions becomes a seed of at most `K5 m + j + 7` bits
   (j = readout chunk, 6 = prefix), whatever the frame. For other widths, the same with the conjugacy classes the
   source programs need.
2. **Compiled cost** (what a real program pays): mean steps per instruction when `compile.py` greedily compiles
   random programs; always at most K5.
3. **Generation** (Appendix B style questions): least k such that blocks of length at most k generate S_n, and the
   total length k_A + k_B of a generating pair (Appendix B: 54 + 62 = 116 for n = 12).
4. Lower bounds are only claimed where every (k, s) window was scanned completely (`window_for` proves that no C
   outside the window can work; `test_window_complete_small` checks this by brute force).

## 3. Tools (this folder)

| file | what |
|---|---|
| `ladder.py` | exact reference: `run`, `realized`, `compose`, `run_program`, the switch and prefix checks, Appendix B data |
| `scan.c` | fast scan over C for one (n, k, s, encoding): 16-step tables, mod (2^61 - 1) carry test, about 7 million C per second per core for n = 5 |
| `search.py` | driver: complete window per (k, s) (or the `--max-window` values of smallest abs(C) inside it), parallel, every hit re-checked exactly, JSONL output |
| `groups.py` | permutation products, cycle types, group order, differences, frames |
| `analyze.py` | per-k summary of the measures above; `--library` writes a compact JSONL (smallest abs(C) per (k, s, g)) |
| `compile.py` | compiles permutation branching programs onto a library with frames, builds the integer seed with the readout chunk and the six-step prefix, and evaluates F(x) directly |
| `test_fewslot.py` | validation (about 15 s) |
| `results/` | the pilot libraries for 5 slots, anchors 1 and 2 |

## 4. Validation (all in `test_fewslot.py`, all pass)

- Both Appendix B blocks are realized exactly; AB has cycle type (7, 3, 2), (AB)^21 = (10 11), and the group is S12.
- `compose` and `run_program`: 60 random words in A and B, run from packed integer seeds, read out by odd count.
- `scan.c` against exact arithmetic: 90,030 random (encoding, k, s, C) cases including non-standard offsets and
  gapped exponents (hits and the prefix histogram agree), and every complete window for n = 4, 5 at k <= 12.
- The window bound: no realizing C outside it for n = 3, 4 and k <= 8 (brute force over |C| <= 4·3^k).
- The seven-step switch (74, 75, 76 -> 17, 16, 17, three odd steps each) and all six prefix pairs.
- A controlled program (AB vs BA under input bits) run end to end.
- **F end to end:** AND of 4 bits as a 16-instruction Barrington program compiled onto the 5-slot library, packed
  into one integer x per input (406 bits), and F(x) = T^{bitlength(x)}(x) mod 2 computed directly: correct on all
  16 inputs.

## 5. Pilot results (a few CPU-minutes, not a search)

**5 slots, anchor 1** (all s for k <= 16; s within 5 of k/2 for 17 <= k <= 30; windows complete up to k = 20,
otherwise the 5·10^7 values of smallest abs(C)):

| k <= | perms realized | group generated | 5-cycles reachable as differences |
|---|---|---|---|
| 14 | 2 | order 2 | 0 |
| 19 | 5 | S5 | 0 |
| 21 | 12 | S5 | 2 |
| 24 | 23 | S5 | 12 |
| 26 | 38 | S5 | 22 |
| 27 | 44 | S5 | **24** |

So **K5 <= 27** for anchor 1 and **K5 <= 26** for anchor 2 (anchor 2: S5 generated by k = 19, all 24 five-cycles
by k = 26). Greedy compilation of random Barrington-type programs costs 24 steps per instruction on average (23.7
for anchor 2); AND of 8 bits (64 instructions) compiles to 1,565 steps and F(x) is correct on the random inputs
tried. For comparison, the cheapest controlled instruction from the draft's own fixed-width blocks costs 116 steps
on 12 slots. The identity is free at every even k (C = 0: 1 is a fixed point of T^2).

Smallest k per cycle type (anchor 1): identity 4, transposition 14, 3-cycle 19, (2,2) / 4-cycle / (3,2) 21,
5-cycle 24.

**12 slots** (anchors 1, 2; k = 30 to 60; s within 3 of k/2; 2·10^7 smallest abs(C) per (k, s)): no non-identity
block. Appendix B's A (k = 54, C ≈ -1.0·10^8) and B (k = 62, C ≈ 4.2·10^11) lie outside such small windows, so a
12-slot search needs the dedicated budget below.

**The two-record switch.** By exhaustive search, the draft's 7-step switch is the shortest in which the three
inputs x, x+1, x+2 all take the same number of odd steps (k = 7: x = 74 or 88 mod 128). If only x and x+2 must
agree (x+1 may take a different count, which Lemma 2 can absorb afterwards), a 4-step switch exists: x = 8 mod 16
(8 and 10 both reach 2 after one odd step; 9 reaches 17 after three). This only matters for the growing-width
construction, where the switch is negligible next to the O(R^2) normalisation.

## 6. Proposed searches (not run yet)

Costs assume about 7·10^6 C per second per core (n = 5; n = 12 is a little slower per C).

| # | search | why | cost |
|---|---|---|---|
| S1 | **5 slots, every s, complete windows, k <= 26**, anchors 1 and 2 | turns K5 <= 27 / 26 into exact values, and gives exact first-k for every cycle type | about 3.4 core-hours to k = 25, 10 to k = 26, per anchor |
| S2 | anchor sweep c in -16..16 for 5 slots, k <= 28, s within 5 of k/2, 5·10^7 smallest abs(C) | anchor 2 already beats 1 by a step; odd anchors other than 1 looked poor in the 16-slot work | about 1 core-hour |
| S3 | **unequal offsets** b_i and **gapped exponents** a_i for 5 slots: random offsets in [-20, 20], exponent gaps in {1, 2}, k <= 26 | more freedom per block; the scanner and checker already take `-b` and `-a` | open-ended; 1 core-hour gives about 50 encodings |
| S4 | 6 to 12 slots: least-k generating pairs and controlled libraries, windows of 10^10 smallest abs(C), k = 40 to 64 | target: beat Appendix B's 54 + 62 for 12 slots; find any controlled 12-slot instruction under 116 steps | about 0.5 core-hour per (n, k) band; 12 slots to k = 64 is tens of core-hours |

Suggested order: S1 and S2 on a multi-core machine, then S3; S4 last, since 5 slots already suffice for
Barrington and the 12-slot question is mostly about matching the draft's example. Each (k, s, C-range) job is
independent, so the work splits over any number of cores. I checked one cheap way to shrink S1: intersecting the
per-slot constraints (every source slot must reach some destination) instead of using only the top slot's
constraint. It does not help; the per-slot windows are no tighter than the top slot's (ratio 0.85 to 0.89 at
k = 20 to 26), so S1 needs the stated compute.

Every run appends JSONL with one `scan` line per (k, s) (window, complete or not, counts) and one line per hit,
so runs can be split over machines and merged; `analyze.py` only claims a lower bound where windows are complete.

## 7. Widths 2 to 8 (21 December 2026)

Encoding `X_i = 1 + 3^i H`. Every s was scanned with complete windows up to the k in the "exact through" column,
so values at or below it are exact minima. Beyond it, s within 5 of k/2 was scanned to k = 46 with the 3·10^7
values of smallest abs(C) per (k, s). Values found there are upper bounds, and "-" means not reached by k = 46.
(`widths.py`; libraries in `results/w{n}_c1_lib.jsonl`.)

| slots | exact through k | cheapest controlled move | blocks generate S_n | every permutation is a controlled difference | every 5-cycle is a controlled difference (Barrington) |
|---|---|---|---|---|---|
| 2 | 18 | **7** | **7** | **7** | n/a |
| 3 | 19 | **11** | **12** | **14** | n/a |
| 4 | 22 | **14** | **15** | **21** | n/a |
| 5 | 30 | **18** | **19** | **28** | **27** |
| 6 | 35 | **21** | **23** | **35** | **33** |
| 7 | 41 | **28** | **28** | more than 41 (5,038 of 5,040 reached by 41) | **39** |
| 8 | 34 | **28** | **29** | more than 34 (36 of 40,320) | more than 34 (8 of 1,344) |

*(Rows 5 to 8 updated 23 December 2026 from the complete lists of section 9. The first version of this table had
exact through 23 to 25, and upper bounds 28 / 27 for 5 slots and 41 / 35 for 6.)*

Bold values are exact. For 7 slots nothing but the identity exists up to k = 25, and for 8 slots up to k = 27.

Checked end to end. Width 4: random 10-instruction programs with arbitrary permutations compile at 16.3 steps
per instruction, and direct runs of the packed seeds agree. Widths 5 and 6: Barrington's AND of 4 bits (16
instructions; on 5 of the 6 slots for width 6) costs 397 and 472 steps, and F(x) is correct on all 16 inputs
(`test_widths_end_to_end`).

Widths 2 to 4 have solvable groups, so they cannot run Barrington's construction. Width 5 is the cheapest
width that can, and extra slots only raise the cost. The width-5 and width-6 values are settled in section 9.
For 7 and 8 slots the small-abs(C) windows run dry, as they do for 12 slots, so larger windows would be needed.

## 8. Making the search more flexible (21 December 2026)

Five directions, two of them suggested by the many-slot work in `tools/collatz/wide/` (PR 945). Every compiled
result below was checked by running the packed seeds with the real map.

1. **Spaced exponents** (`a_i = g·i`, as the many-slot construction spaces its slots). The windows shrink a lot,
   but moves get much rarer, because a move from slot i to j now needs g·(j − i) extra odd steps. With 5 slots and
   g = 2, the first controlled move needs 25 steps (18 with g = 1). With 7 slots and g = 2, nothing but the
   identity appears up to 37 steps. Dropped.
2. **Slot forms that change from move to move.** `scan.c` (`-B`, `-A`), `ladder.realized(..., to=)`,
   `search.py` (`--to-offsets`, `--to-exps`) and the window bound now handle a block from one form to another
   (checked by brute force and against exact arithmetic in `test_two_forms`). `compile.compile_dp` chooses the next
   form at every instruction. With anchors 1 and 2 as the two forms on 5 slots (libraries `results/w5_form*.jsonl`),
   random Barrington programs cost 22.1 steps per instruction, against 22.7 (form 1 only) and 22.5 (form 2 only).
   A small gain.
3. **Unequal offsets.** At a fixed budget (k = 20 to 24, s within 3 of k/2, 10^7 values of C), all 32 offset
   vectors in {1, 2}^5 were compared, plus 32 with larger values in the top two slots. The best is
   `b = (1, 1, 1, 2, 2)`, with 33 distinct permutations against 23 for anchor 1. Random offsets, odd anchors other
   than 1, and the negative cycles (−1; −5, −7, −10) gave nothing in that s range. Its full library
   (`results/w5_o11122_lib.jsonl`, k ≤ 30) has the first controlled move at 15 steps (anchor 1: 18), every
   5-cycle by 26 (27) and every permutation by 26 (28). Barrington programs cost 22.4 per instruction and AND of
   4 bits 358 steps. For 8 slots no mix of 1s and 2s beat uniform offsets.
4. **Exact optimal compilation.** `compile_dp` is dynamic programming over (frame, form) states (at most n! per
   form). It finds the cheapest compilation instead of greedy choices: 24.1 → 22.7 steps per instruction on 5 slots.
5. **Swap programs, compared with the many-slot method.** For the controlled adjacent swaps the many-slot
   construction runs (284 steps per swap at 8 slots in PR 945), the fixed-form libraries compile random 16-swap
   programs at **25.5** steps per swap on 6 slots, **30** on 7 and, after a wider 8-slot scan (k = 28 to 40, 5·10^8
   values of C per (k, s), 330 permutations, 18 of the 28 transpositions as differences), **36** on 8 slots. That is
   about 8 times cheaper at 8 slots. A 10-slot scan of the same size (k = 30 to 46) found 32 permutations, enough
   to generate S10 (the first non-identity move is at k = 37). But none of the differences is a transposition,
   so no single controlled swap exists there. The crossover is between 8 and 10 slots: beyond it the fixed form
   runs out of moves and the many-slot method takes over.

Summary for 5 slots (Barrington): the cheapest so far is offsets (1, 1, 1, 2, 2) or two alternating forms, at
about 22 steps per instruction with exact compilation, down from 24 at the start of this section. Nothing tried
changed the picture qualitatively. The large gains came from compiling exactly and from the comparison with the
many-slot method, not from the new encodings.

## 9. Optimality: complete lists by residue (23 December 2026)

**The method.** A block `(k, s, C)` is determined by its residue `r = 3^{-s} C mod 2^k`, and r also determines
the block: s and beta are read off the k-step trajectories of `x_i = b_i + 3^{a_i} r`, and `C = 3^s r - 2^k beta`.
So the `2^k` residues are a complete list of candidates for length k, for every s, every C and every permutation
at once. Scanning C over the windows of section 3 tries about `(3/2)^k` times as many candidates. `rscan.c` runs
through the residues sharing trajectory prefixes (r and r + 2^j agree for j steps), at about 12 ns per residue:
all 5-slot blocks up to 30 steps take one core-minute, where search S1 was costed at 10 core-hours for k = 26.
`exact.py` re-checks every block with `ladder.realized` and writes the JSONL format of `search.py`
(`results/exact/`), so `widths.py`, `analyze.py` and `compile.py` read the lists unchanged.

**Checks.** For 6 encodings and every k up to 12, three enumerations give the same blocks: `rscan.c`, the same
rule in Python integers, and every C of every complete window with `ladder.realized` (`exact.py selftest`).
Every block in the older libraries of `results/` within the scanned range is in the complete lists, with the same
smallest abs(C). Both are in `test_fewslot.py`.

**What a lower bound here means.** Each statement is for one fixed encoding and for single blocks: with
`X_i = b_i + 3^i H` and the stated offsets, no pair of blocks sharing a `(k, s)` with k below the bound has the
required difference. It is not a bound over all encodings, and not a bound on other ways of building a
controlled instruction.

**Results, encoding `X_i = 1 + 3^i H`.** The table of section 7 is now exact for 5 and 6 slots:

- 5 slots: every 5-cycle is a controlled difference at **27** steps and not at 26 (22 of the 24 at 26); every
  permutation at **28** and not at 27. The pilot's upper bounds were already optimal.
- 6 slots: every 5-cycle (on any 5 of the 6 slots) at **33**, every permutation at **35**. The earlier upper
  bounds were 35 and 41; the complete lists hold many blocks whose C is outside the small-abs(C) windows.
- 7 slots: first controlled move and first generating set both at exactly **28**. Every 5-cycle (on any 5 of
  the 7 slots) is a controlled difference at exactly **39** steps (488 of 504 at 38). Complete through 41 steps:
  5,038 of the 5,040 permutations are controlled differences (5,023 at 40), so that constant is at least 42. The
  older windowed search had reached neither by 46. (Long-run job `collatz-fewslot-7slots-exact` for k = 38 on.)
- 8 slots: first controlled move at exactly **28**, S8 generated at **29**. Complete through 34: 8 of 1,344
  five-cycles.

**Results, 5 slots, other offsets.** All 32 offset vectors in {1, 2}^5, complete through 28 steps
(`results/exact/offsets12_5slots.json`; three of them through 30):

| offsets | cheapest controlled move | blocks generate S5 | every permutation | every 5-cycle (Barrington) |
|---|---|---|---|---|
| 1,1,1,1,1 | 18 | 19 | 28 | 27 |
| 2,2,2,2,2 | 16 | 19 | 28 | 26 |
| 1,1,1,2,2 | 15 | 20 | 26 | 26 |
| 1,1,1,1,2 | 14 | 19 | 26 | 26 |
| 2,2,1,2,2 and 2,2,2,1,2 | 19 | 22, 21 | more than 28 | 27 |
| 1,1,2,1,2 | **12** | 21 | more than 28 | 28 |
| the other 25 | 16 to 24 | 18 to 25 | more than 28 | 28 (three of them) or more than 28 |

So **26 steps per Barrington instruction is optimal among offsets in {1, 2}^5** with exponents 0 to 4: three
encodings reach it and none has every 5-cycle at 25. The same holds for "every permutation": 26 is the least.
The cheapest single controlled move among them is 12 steps, with offsets (1, 1, 2, 1, 2).

The exact compiler gives the same cost on the complete lists as on the older libraries (24.1 greedy steps per
instruction for anchor 1 and 22.9 for offsets (1, 1, 1, 2, 2) on the same 20 random programs), so the complete
lists change the optimality statements and the 6-slot constants, not the compiled cost on 5 slots.

**Not done.** A bound over all offset vectors, not only those in {1, 2}^5, would need an argument that
limits the offsets; none is known here. Two-form blocks (section 8, item 2) are supported by `rscan.c` and
`exact.py` (`--to-offsets`, `--to-exps`) but were not scanned.

## 10. The searches of section 6, run completely (23 December 2026)

The window scans of section 6 were started and then stopped: the residue method of section 9 lists every block
of a length at once, so S1 to S3 were rerun as complete lists (`sweep.py`, `multiform.py`; data in
`results/sweep/`). Every statement below is for exponents `a_i = i` on 5 slots and is complete up to the stated
length; every block was re-checked with `ladder.realized`.

**S1** is settled by section 9: 27 steps for anchor 1, 26 for anchor 2.

**S2, uniform anchors.** All anchors c from -20 to 20, complete through 28 steps (`uniform_k28.jsonl`): only
c = 1 and c = 2 have any block other than the identity. The anchors on a cycle of T (0, -1, -5, -7, -10, -17)
have identity blocks only, and every other anchor has no block at all.

**S3, unequal offsets.** 3,000 random offset vectors in [-12, 12]^5, complete through 21 steps: no block, except
identity blocks for one vector that lies on the cycle (-5, -7, -10). Offsets taken from the small cycles of T do
work, and mix: all 16,807 vectors in {0, -1, 1, 2, -5, -7, -10}^5 were scanned (`cycles7_k25.jsonl` keeps the
429 with any block). A vector was dropped when fewer than 2 distinct permutations had appeared by 21 steps (23 for
the first 476); the 93 survivors are complete through 25 steps. Three of them have every 5-cycle as a controlled
difference at **25** steps, one better than the best of {1, 2}^5, and none reaches 24:

| offsets | cheapest controlled move | blocks generate S5 | every permutation | every 5-cycle (Barrington) |
|---|---|---|---|---|
| 0, 2, -1, -5, -10 | 19 | 19 | 26 | **25** |
| 0, 2, 2, 2, -1 | 20 | 20 | 27 | **25** |
| 0, 1, -1, -1, -10 | 18 | 20 | more than 27 | **25** |

(complete lists through 27 steps in `results/sweep/w5_o*.jsonl`). Their compiled cost is no better than before:
22.2 to 23.5 steps per instruction on the 20 random programs of section 8, against 22.4 for (1, 1, 1, 2, 2).
Barrington's AND of 4 bits costs 357 to 378 steps and F(x) is correct on all 16 inputs.

**Changing the form at every instruction** (section 8, item 2, now complete). `multiform.py` lists every block
from one offset vector to another and computes the least K for which a set S of forms is closed: from every form
of S, every 5-cycle is the difference of two blocks of at most K steps, sharing a (k, s), that land in one form
of S.

- Offsets in {1, 2}^5, all 1,024 ordered pairs, complete through 26 steps (`forms12_pairs.jsonl`): **25** steps
  with a closed set of 17 forms, against 26 for any single one. For all permutations it stays at 26.
- The 93 forms above, all 8,649 ordered pairs, complete through 24 steps (`forms93_pairs_k24.jsonl`, 5-cycle
  differences only): **24** steps, and not 23. A closed set of two forms suffices:
  `(0, 2, -1, -5, -10)` and `(1, 1, 1, 1, 2)`. With the four libraries cut at 24 steps
  (`w5_formAtoB.jsonl`, `w5_formBtoA.jsonl` and the two single-form lists), the exact compiler runs the 20 random
  programs at 21.8 steps per instruction with no chunk over 24, and AND of 4 bits in 351 steps with F(x) correct
  on all 16 inputs (`test_section10`).

So the worst-case cost of a Barrington instruction on 5 slots went 27 (anchor 1) to 26 (offsets in {1, 2}) to
**25** (one form with offsets from several cycles) to **24** (two alternating forms). The average compiled cost
moved less, from 22.4 to 21.8.

**Is 23 reachable?** No, within everything that could be scanned. `rscan_any.c` leaves the target offsets open:
for each residue whose exponents fit, the slot that lands on exponent 0 fixes beta for each choice of its offset,
and the other target offsets follow. One run per source form then lists the blocks to every target form, so all
ordered pairs of a large family cost one scan per form (`allpairs.py`; it reproduces the closed set of 77 forms
at 24 steps on the 93 forms above).

- All 16,807 forms with offsets in {0, -1, 1, 2, -5, -7, -10}^5, every ordered pair, complete through 23 steps:
  **no closed set at 23**. 14,164 of the forms have every 5-cycle as a difference by 23 steps into *some* target,
  but the targets do not close up: deleting forms that lack a 5-cycle inside the surviving set empties it in four
  rounds (16,665, 14,124, 10,724, 3,122, 0).
- Targets widened to the 18 values of the four cycles (adding -17, -25, -37, -55, -82, -41, -61, -91, -136, -68,
  -34), and every new form reached as the target of a 5-cycle pair scanned as a source in turn, until no new form
  appears: 19,108 forms, 2,301 of them with offsets from the long cycle. Again **no closed set at 23** (the
  deletion takes ten rounds; `results/sweep/closed23_summary.json`). Since the forms reachable from a member of
  a closed set are themselves a closed set, this shows: no closed set at 23 steps with offsets from these four
  cycles contains any of the 19,108 forms, in particular any form with all offsets in the three short cycles.

So **24 is the floor** for exponents 0 to 4 and offsets from the cycles 0, -1, (1, 2), (-5, -7, -10), under the
worst-case measure. The pair lists behind this are about 340 MB and are not stored; `allpairs.py scan` rebuilds
them in about 6 core-hours.

**Limits of these statements.** Not covered: closed sets made only of forms that use the long negative cycle
and are not reachable from the short-cycle forms; offsets that are not on a cycle (none gave any block in the
samples, which is an observation, not a proof); exponents with gaps; and compilers that avoid bad frames instead
of handling every 5-cycle from every form (the measure here is the worst case).

**S4** (12 slots) was not run. A 12-slot block needs more than 40 steps, and 2^k residues are out of reach
there, while the C windows of section 6 miss most blocks (section 9). Exact 7-slot constants are being computed by
the long-run job `collatz-fewslot-7slots-exact` of the lower-bounds work.
