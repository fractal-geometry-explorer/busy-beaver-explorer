# Many-slot Collatz machines by search

The draft *A proposed L-hardness proof for Collatz prediction* (19 December 2026,
`collatz_logspace.pdf` in the project files) simulates controlled adjacent swaps on a
growing number of labels ("slots") inside the trajectory of one number. It proves that
the needed constants (the advice: steering residues, Lemma 2 bits, switch residues,
merge block, readout residue) exist, using probabilistic arguments at astronomically
large scales (chunks of length L = w^O(1), spacing D = R^30, a merge block of R^35 bits).

This directory replaces those existence arguments by **search at small practical
scales** and checks every result on real numbers. It is an exploration of how the
advice can be found for many slots; it does not check the draft's proof.

## Result

| slots | spacing S | swaps compiled | steps (= advice bits) per swap | seed bits | inputs checked | compile time |
|---|---|---|---|---|---|---|
| 8 | 8 | 16 | 284 | 4,553 | 16 | 0.4 s |
| 16 | 8 | 16 | 599 | 9,592 | 16 | 1.5 s |
| 32 | 10 | 16 | 1,431 | 22,897 | 16 | 7 s |
| 64 | 12 | 12 | 3,557 | 42,694 | 8 | 26 s |
| 128 | 16 | 8 | 9,645 | 77,168 | 4 | 100 s |
| 256 | 24 | 3 | 25,916 | 77,754 | 2 | 194 s |

Each row is a random program of controlled adjacent swaps (`bench.py`). "Inputs checked"
are random settings of the control bits with a random starting slot: for each, the seed x
is packed and the real map T is run on it, and at every instruction boundary the actual
value must agree with the record of the slot holding the token
(`check_run`, modulo 2^(remaining steps)). A tampering test confirms the check notices a
wrong control bit.

For comparison, the fixed-encoding search of the draft's Appendix B (every slot returns
to 1 + 3^i H after each move) found no 16-slot move in 38 billion candidates; the best
handled 13 of 16 slots.

**ORD end to end** (`ord_demo.py`): the draft's Section 6 program (token walk over labels
(v, d, f), flag toggle at b, undo) compiled once per n, then for every ORD instance the
seed x is packed from the instance's control bits and F(x) = T^bitlength(x)(x) mod 2 is
computed directly.

| n | labels | merges, slot order, spacing | adjacent swaps | seed bits | instances | F(x) correct |
|---|---|---|---|---|---|---|
| 2 | 8 | per swap, fixed, 8 | 84 | 25,092 | 8 (all) | 8 |
| 2 | 8 | per transposition, annealed, 8 | 68 | 13,752 | 8 (all) | 8 |
| 3 | 12 | per transposition, annealed, 8 | 309 | **76,934** | 54 (all) | 54 |
| 4 | 16 | per transposition, annealed, 8 | 1,048 | **301,731** | 24 of 384, random | 24 |
| 5 | 20 | per transposition, annealed, 10 | 2,625 | **944,045** | 8 of 3,000, random | 8 |
| 3 | 12 | per swap, fixed, 10 | 491 | 263,261 | 54 (all) | 54 |
| 3 | 12 | per swap, annealed, 10 | 309 | 165,728 | 54 (all) | 54 |
| 3 | 12 | per swap, annealed, 8 | 309 | 139,362 | 54 (all) | 54 |
| 3 | 12 | per swap, annealed, 6 | 309 | 159,642 | 54 (all) | 54 |
| 4 | 16 | per swap, fixed, 10 | 1,496 | 1,081,380 | 24 of 384, random | 24 |
| 4 | 16 | per swap, annealed, 10 | 1,048 | 754,113 | 24 of 384, random | 24 |
| 4 | 16 | per swap, annealed, 8 | 1,048 | 634,181 | 24 of 384, random | 24 |

**Per transposition** (`--mode walk`, the default) is the main saving: every adjacent
swap in the walk that makes up one transposition is controlled by the same input bit, so
there are only two settings for the whole walk. The compiler keeps one record list per
setting (`Compiler.sets`), lets spectators carry their two records through all the
switches of the walk, and merges once at the end. Before each switch only the two slots
it touches must have merged, and they sit next to the previous switch, so that local
merge is short. Together with the annealed order this makes the seeds 3.4× (n = 3) and
3.6× (n = 4) shorter than the first version. At n = 5 (20 slots) spacing 8 ran into
repeated collisions during the switches; spacing 10 works.

"Per swap" merges after every adjacent swap. "Fixed" is the best of five simple slot orders (by number of swaps). "Annealed"
(`--layout anneal`, the default) searches the initial slot order by simulated annealing
against the cost model below. That cuts the predicted cost by 1.59× for n = 3 and 1.44×
for n = 4, and the real seeds shrink by about as much. Almost all of the gain comes from
shorter walks (fewer adjacent swaps per transposition), not from moving busy swaps up the
stack. Spacing 8 is the best of 6, 8 and 10 at these widths: at 6 the steering needs more
retries and the seed grows again.

## How the search works

The representation follows Section 2 of the draft: a record b + 3^a H with b = n / 3^e
kept exactly, a chunk H = r + 2^k 3^-s H'. The shift s is chosen to keep the smallest
exponent at 0, which keeps every offset a few thousand bits long however long the
program is. One controlled swap of slots i, i+1:

1. **Approach.** Steer until the two active exponents are within about 6 of each other.
2. **Lemma 2.** Forced single bits bring the pair to equal exponents with offsets b, b+1
   (about 20 steps), including the draft's (1,1) detour.
3. **Switch.** The 7-step block 74, 75, 76 → 17, 16, 17 with r1 = r0 + 3^-a kept exactly
   in Z[1/3]. Every spectator gets one copy per setting.
4. **Launch.** The record holding b + 1 is made even at every step, which sends (d, -1)
   to (d+1, -1): the pair opens one unit per step, symmetrically. (The lower output offset
   is assigned to the upper slot so that this symmetric version of the draft's launch
   applies.)
5. **Merge.** Steer until every spectator's two copies coincide exactly, and the layout
   is restored.

Steering picks, for a 12-step chunk, the residue r < 4096 minimising a cost over the
records' new exponents (tracking error to the layout, a barrier keeping neighbouring
slots at least `margin` apart, and, in the optional band mode, a pull between copies).
The odd counts for all 4096 candidates come from one table lookup per record. A
candidate that would make two different slots coincide is refused, and an instruction
that runs into an unavoidable collision is rolled back and searched again after a few
random chunks (`retries`).

## What sets the cost

Almost all of the cost is the merge. After the switch, a spectator's copies differ by
3^(a_i - a), where a is the active exponent. A spectator *above* the active pair has an
integer displacement of 1.585·(a_i - a) bits, which shrinks by about 0.2 bits per step
(E log2(3^x/2) = -0.21): about 8 steps per exponent unit. A spectator *below* has a
denominator 3^(a - a_i), cleared by one odd step each: about 2 steps per unit. So

    merge steps ≈ S · max(8 · (slots above), 2 · (slots below)),

which matches the measured merges, usually to within 10–20% (16 random swaps at 32
slots, and the three swaps at 256 slots). Averaged over positions this is about 4.2 · w · S.

The spacing S has to grow too. Steering gets one bit of control per step, shared by all
records, while every gap random-walks; holding 2w gaps inside a band needs a band width
of order √w. S = 8–12 holds up to 64 slots, 16 at 128 and 24 at 256. So a swap costs
about 6 w^1.5 steps, and the seed for a program of P swaps has about 6 P w^1.5 bits, far
below the draft's bounds.

## Ideas not tried yet

- **Put busy slots high.** Tried for ORD (the annealed layout above): it saves 1.4–1.7×,
  mostly by shortening the transposition walks.
- **Batch transpositions with different bits.** Done for the swaps of one transposition,
  which share a bit (above). Batching transpositions controlled by different bits would
  need 2^m record lists during the merge.
- **Lookahead steering** (beam search over chunks) to allow a smaller S.

## Files

| file | what |
|---|---|
| `wide.py` | records, chunks, steering, Lemma 2, switch, launch, merge, packing, the six-step prefix, `check_run` |
| `bench.py` | compile a random program and check it: `python3 bench.py --slots 64 --swaps 8 --spacing 12` |
| `ord_demo.py` | compile ORD for n vertices and evaluate F on every instance: `python3 ord_demo.py --n 3` |
| `test_wide.py` | quick checks (about 5 s): `python3 test_wide.py` |
