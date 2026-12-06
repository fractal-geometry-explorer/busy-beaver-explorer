# Morphic-tape detector (5 December 2026)

Item 26 of the 5 December leads list: look for a substitution σ on short blocks with tape(k+1) = σ(tape(k)) at phase
boundaries, or for a tape that is a fixed point of σ, and then check closure of the D0L language exactly. A morphism
would be a finite certificate that a sweep can find.

**Result: no open holdout has a morphic tape in the window searched.** No closure check was needed, because no
substitution survived validation. Decides nothing. Data in [`morphic-sweep.tsv`](morphic-sweep.tsv); tools in
[`tools/morphic/`](../../../tools/morphic/).

## Method

1. **Snapshots.** `msnap.c` runs each machine from blank tape and writes the whole tape (outer blanks stripped) every
   time the head enters a cell it never visited before, keyed by state and side. These record moments are where a
   phase of a growing tape ends. Each run stops at 2·10^9 steps or at a span of 4,000 cells.
2. **Filter: is the tape uniformly recurrent?** A non-periodic fixed point of a primitive substitution is uniformly
   recurrent: every factor of length n occurs in every window of about C·n cells. `rec.uprof` counts the factors of
   length 4, 8, 16 and 32 that occur in every window of 30·n cells. For a Thue-Morse prefix this gives 10, 22, 46, 94.
   For Fibonacci it gives 5, 9, 17, 33, and for period doubling 6, 12, 24, 48. For a periodic tape with defects
   (bouncers) it gives a constant, the period. For counters and chaotic tapes it gives 0 at n = 16. A machine is a
   candidate if any of its last snapshots has growth of at least 20 between n = 16 and n = 32. A plain factor count
   cannot do this job, because periodic tapes with recurring defect types also have linear factor complexity.
3. **Substitution search** (`solve.py`, `detect.py`), on five views of each tape: letters, aligned pairs at both
   offsets, and the run-length tokens 1^k 0 read in both directions (lossless; an earlier version capped long runs and
   produced false chains).
   - *Fixed point:* a σ (images 1 to 8 letters long) with P·σ(w[:k]) a prefix of w. It is accepted only if the prefix
     relation, extended letter by letter, covers at least 90% of the final tape.
   - *Phase pairs:* for source snapshots u spaced by a factor of 1.3 in length, and every later snapshot v of the same
     key with |v|/|u| between 1.2 and 8, a σ with v = P·σ(u)·Q, where |P| and |Q| are at most 4 and each image is 1 to
     6 symbols. Depth-first search with a node budget.
4. **Validation** (`validate.py`). A pair is kept only if σ iterates: σ(v), up to junk at the ends, is again a later
   snapshot. A σ that fixes a letter making up more than half of u is rejected. Such a σ just copies a periodic bulk
   and inserts a few defects.
5. **Positive controls** (`selftest.py`): synthetic snapshot streams of Thue-Morse and Fibonacci words with end junk.
   Both fixed points are found, and the Fibonacci phases are found as a chain.

## Numbers

| | machines |
|---|---|
| open holdouts swept (`decision` not halts or nonhalting) | 491 |
| reached the 4,000-cell span | 408 |
| stopped at 2·10^9 steps with a shorter tape | 83 (tape length grows like log of time: counters, not morphic) |
| candidates after the recurrence filter | 47 |
| with any raw pair or fixed-point hit | 22 (all fixed-point hits failed the 90% cover test) |
| with a non-trivial chain (σ applied twice) | **0** |

All three raw chains fixed the bulk token, for example 1 → 2 2 2 2 2 3, 2 → 2, 3 → 2 on
1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA. They describe a list of 2s that gains entries, not a substitution system.

## Why the premise fails for the named classes

- **Halving cascades (G10).** These are maps on the *lengths* of blocks (n → n/2, n/2; B, B/4, B/4, B/8, ...), not on a
  finite alphabet. A D0L system can't produce them, and their tapes fail the recurrence filter (scores 0 to 38).
- **Fractal-in-bouncer.** The one holdout decided by busycoq's FIB method, 1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD,
  was run through the same pipeline. At record moments its tape is a periodic bulk with a growing end (profile 1, 1, 1,
  36). The fractal is in the space-time history of the end, not in any one tape. So this detector is the wrong tool
  for FIB, and item 25's recipe is the right one.
- **The highest-scoring candidates** are the defect-sea pair 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC and
  1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD (profiles 6, 12, 36, 198 and 6, 12, 36, 168). Their bulk is division by
  1 + z over GF(2), proved in Lean, so it is Pascal-like and rich in recurrent factors. But the end zone keeps
  injecting new bits, so no phase is a substitution image of an earlier one. Item 22 (is the end zone affine over
  GF(2)?) is the way in.

## Limits

- Phase boundaries are the record moments only. A tape that is σ of an earlier tape only at, say, left-end turns
  that are not records would be missed when only one side grows.
- The images are short (at most 8 letters for a fixed point, 6 symbols for a pair), blocks are at most 2 cells, and
  P and Q are at most 4 symbols. A substitution on 3- or 4-cell blocks with long images is outside the search.
- The filter needs at least 960 cells (1,920 for n = 32). A machine whose morphic growth only shows after a 4,000-cell
  span, or after more than 2·10^9 steps, is not covered. A morphism of ratio λ > 1 per phase reaches 4,000 cells in
  polynomial time, so this misses only slow ones.
- Non-primitive substitutions (polynomial growth, such as 0 → 0 1, 1 → 1) fail the recurrence filter by design.
  Those are bouncers with counters, which the run-length tools (`rleaccel`, `globcycle`, `levgram`) already cover.

## Reproduce

```
cd tools/morphic && gcc -O2 -o msnap msnap.c
python3 selftest.py
python3 sweep.py OPEN_LIST all.jsonl             # 491 machines, about 15 min on 4 cores
python3 upass.py upass.json                       # recurrence profiles of the stored snapshots
python3 drun.py CANDIDATES det.jsonl              # substitution search, about 20 min for 47 machines
python3 validate.py det.jsonl                     # chains
```

## Widened search (item 28 of the 6 December leads, 6 December 2026)

Item 28 asked to turn each morphic hit into a closure proof. There were no hits to prove, so this pass instead widened
the search on the same 47 candidates to cover the main limits listed above (`tools/morphic/wide.py`):

- views: single cells and blocks of 2, 3 and 4 cells at every offset, read in both directions (18 views, up from 5);
- images up to 12 letters (single cells) or 8 blocks, P and Q up to about 8 cells, length ratio 1.15 to 10;
- a hit must be a **primitive** substitution (the letter graph a → letters of σ(a) is strongly connected, so it is
  not a bulk-copy with defects) and must **iterate**: σ applied to the target snapshot is again a later snapshot of
  the same record key, up to 16 cells of end junk.

Snapshots: `msnap` to 2·10^9 steps or a 4,000-cell span, as before. Each machine tried up to 150 source/target pairs
per phase (40 for the five slowest: 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA,
1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB, 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF,
1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF, 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD).

**Result: 0 of 47 machines have a primitive substitution that iterates.** Without the primitivity test the search
returns many chains, all of the kind "periodic bulk (10)* plus a defect block whose image is a longer stretch of
bulk" (for example 00 → 0101011001010101, 01 → 10, 10 → 10 on 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---). Those are
bouncers with growing defects, not D0L systems, and belong to the run-length tools. Positive controls (`ctl.py`):
Thue-Morse is found as 01 → 0110, 10 → 1001 on 2-blocks and Fibonacci as 0 → 01, 1 → 0, both with chains of 5 or
more. So item 28 has nothing to prove: no machine in this set is morphic at record moments under these bounds.

```
python3 ctl.py /tmp/ctl && MORPH_SNAPS=/tmp/ctl python3 wide.py CTLTM     # positive controls
MORPH_SNAPS=SNAPDIR python3 wide.py MACHINE                                # about 1 to 15 min per machine
```
