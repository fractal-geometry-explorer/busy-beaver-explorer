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
| 5 | 23 | **18** | **19** | ≤ 28 | ≤ 27 |
| 6 | 24 | **21** | **23** | ≤ 41 | ≤ 35 |
| 7 | 25 | 26 to 28 | 26 to 28 | - (2,945 of 5,040 reached by 46) | - (392 of 504) |
| 8 | 25 | 26 to 28 | 26 to 29 | - (941 of 40,320) | - (64 of 1,344) |

Bold values are exact. For 7 and 8 slots, nothing but the identity exists up to k = 25.

Checked end to end. Width 4: random 10-instruction programs with arbitrary permutations compile at 16.3 steps
per instruction, and direct runs of the packed seeds agree. Widths 5 and 6: Barrington's AND of 4 bits (16
instructions; on 5 of the 6 slots for width 6) costs 397 and 472 steps, and F(x) is correct on all 16 inputs
(`test_widths_end_to_end`).

Widths 2 to 4 have solvable groups, so they cannot run Barrington's construction. Width 5 is the cheapest
width that can, and extra slots only raise the cost. Settling the open width-5 and width-6 values is search S1.
For 7 and 8 slots the small-abs(C) windows run dry, as they do for 12 slots, so larger windows would be needed.
