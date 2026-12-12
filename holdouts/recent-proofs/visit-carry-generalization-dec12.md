# Generalizing the visit counter of busycoq #152 to #155 (12 December 2026)

FireflySentinel's proofs (see [`upstream-prs-150-155-dec12.md`](upstream-prs-150-155-dec12.md)) rest on one
observation. A visit to a half-tape acts on fixed-width letters by rules of the form V(c X) = c' V^k(X). So V^a
applied to a whole word can be computed by passing one integer through the word. This note makes that observation
into a general tool and runs it on every open holdout. Tools are in [`tools/visit-carry/`](tools/visit-carry/).

## Result

- **Detector.** `ratios.py` checks every machine, every pair of entry and exit states, both sides, and letter widths
  2 to 6. It looks for letters whose visit orbit stays inside the rules. Each letter gets a ratio: calls passed on per
  visit received, averaged over its orbit's cycle. An "amplifier" has ratio > 1 (like D = 1100, ratio 2) and a "digit"
  has ratio < 1 (binary digits, ratio 1/2). The nested-counter mechanism needs both. **12 open machines have both**:
  the four #152 to #155 machines and 8 others. The 8 form two families, with digits in base 4 (ratio 1/4) and
  amplifiers of ratio 2 or 4.
- **Lazy simulator.** `lazy3.py` is a two-sided simulator in which each letter of a side's tail stores a count of
  pending visits. One visit costs O(1), and pending visits are applied by the letter's orbit arithmetic only when the
  head needs to read that letter. A side whose blank letter has no rule can *overflow*: a call chain reaches the blank
  end and returns in a different state. The simulator tracks the side's capacity (visits it can absorb before an
  overflow). At an overflow it rebuilds the exact raw tape as a stack of frames, each letter holding its cells at the
  moment of its overflowing call, and continues raw. It also counts raw steps exactly.
- **Validation.** On all 12 machines, every lazy configuration (head position, state, and 24 cells on each side)
  occurs, in order, in a raw run from blank tape. The raw-step counts agree exactly with the raw run at the checked
  snapshots (`validate3.py`).
- **Speed (60 s of Python per machine, `bench60.jsonl`):**

| machine | raw-equivalent steps | speedup over raw |
|---|---|---|
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` (#155) | 6.3·10^11 | 576,000x |
| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` (#154) | 6.0·10^11 | 600,000x |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` (#152) | 6.4·10^14 | 5,430,000x |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` (#153) | 6.0·10^14 | 5,428,000x |
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | 9.9·10^7 | 1x |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 9.8·10^7 | 1x |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 4.9·10^8 | 5x |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 1.1·10^8 | 1x |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 1.6·10^8 | 2x |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 1.8·10^8 | 2x |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | 1.5·10^9 | 17x |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | 9.6·10^7 | 1x |

**No machine is decided.** The tool works where the #152 to #155 structure is real: about 10^6 times faster there.
On the 8 new machines the letter systems exist and are used, since overflows happen and are handled exactly. But most
of the work happens in a region the fixed-width letters do not cover. In those runs that region is a word over
*variable-width* blocks such as `10`, `110` and `1110`. In our status pages these machines are described as "clock
and word map" (G11), "two-level counter on odd blocks" and "word with two counters" (G12). They are the same
mechanism, but the letters are not all the same width.

## What the generalization needs next

1. **Variable-width letters (a prefix code).** Allow letter sets like {10, 110, 1110, ...}, with c' of another width.
   Visit rules are found the same way, and only the parser and the tail bookkeeping change. This should cover the
   concrete regions of the 8 new machines. It is the step most likely to give them the same 10^6 speedup.
2. **Batching top-level rounds.** Even on the #152 to #155 machines, every top-level round is still simulated: one
   visit per round, 256,000 rounds per epoch for #154 and #155. The PRs batch rounds with an evaluator (`evRn`) and then
   with the word map `advance`. A general version: hash the configuration *without* the pending counts. When it repeats,
   and only the pending counts have changed, jump many periods at once up to the next capacity or carry event.
3. **Invariant search.** With epoch maps in hand, the #152 to #155 closing argument (a fixed prefix, a fixed suffix and
   one linear inequality read by a small integer automaton) can be searched for mechanically: fit the automaton
   registers to the epoch words, then check closure.

## Files

- `visit_screen.py`: the `visit()` primitive (calls on the opaque rest of the tape).
- `letters.py`: closed letter systems containing the blank letter.
- `ratios.py` and `ratios.jsonl`: amplifier and digit letters for every open machine (12 machines, 24 systems).
- `lazy3.py`: the two-sided lazy simulator with overflow frames and exact raw-step counts.
- `validate3.py`: checks a lazy run against a raw run. Usage: `validate3.py TM F,B,l|- F,B,l|- SNAPSHOTS EVERY [MAXRAW]`.
  The two specs are the left and right letter systems.
- `bench.py` and `bench60.jsonl`: the speed table above.

## Follow-up, same day: variable-width letters, batching, and a shared scheme

All three steps above were tried. **Still no machine is decided**, but 7 of the 8 new machines now run to 10^44 to
10^60 raw-equivalent steps in 45 s of Python (before: 10^8 to 10^9), and they turn out to share one two-sided letter
scheme.

1. **Variable-width letters** (`lazy4.py`, `lazy5.py`, `vcode.py`). A side spec with width 0 means a prefix code: all
   minimal words up to length 7 whose visit orbit has a rule (no proper prefix has one). The tail is re-encoded
   greedily, and anything left over is kept as one opaque item with capacity 0. Checks: `validate5.py` (80 of 80
   snapshots of `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` appear in order in a raw run to 4·10^7 steps) and
   `difftest.py` (every lazy configuration, with 60 cells each side, found in the raw run: 6,000 iterations with lazy4, 4,000 with lazy5 on `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`).
2. **Round batching** (`Batched` in `lazy5.py`). The configuration is hashed without the pending counts. When it
   repeats with every count only grown, and only on items not forced in between (tracked by object identity), the
   period is jumped N times, with N the largest value every tail can absorb (binary search on exact orbit capacity).
   With `verify=True` every jump is replayed unbatched on a copy and the first 200 cells compared: 3,038 jumps,
   0 mismatches.
3. **Batched runs** (`bench2.py`, `bench2_45.jsonl`, 45 s per machine):

| machine | log10 raw-equivalent steps | jumps |
|---|---|---|
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | 56.0 | 698 |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 49.4 | 1,102 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 54.1 | 1,183 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 49.9 | 657 |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 44.1 | 1,037 |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 51.1 | 960 |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | 60.1 | 666 |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | 7.5 | 0 |

   The four #152 to #155 machines reach 10^28 to 10^30 with the same settings (their rounds do not repeat
   exactly, so no jumps fire; `lazy3.py` alone is the better tool for them).
4. **The shared scheme** (`tailstats.py`, `tailstats7v.jsonl`, both sides variable width, `cfg7v.txt`). On all 7
   fast machines one side's tail uses only the letters `11`, `1010` and `1011` (a doubler and a binary digit, the
   #152 to #155 scheme with a 2-cell doubler), with 9 to 15 distinct adjacent pairs. The other side uses only `00`
   and `01`, plus a few `1010` or `110000` near its end, with 8 to 13 distinct pairs. With fixed width 4 on that
   side (`tailstats7.jsonl`) it needed 7 or 8 letters and 32 to 42 pairs, so the variable-width code is the right one.
   Following the maintainer's style (one counter model shared by related machines), these 7 should get one Visit
   model, not 7.

5. **The boundary stretch was a parser artifact** (`closed.py`, `gaps.py`). The concrete region that kept growing
   in steps 1 to 4 parses fully once the letter set is every word of length up to 8 whose visit orbit is closed, and
   the parse is a shortest-gap dynamic program instead of greedy prefix matching. The missing letter was mainly the
   doubler `0110` (V(0110 X) = 0110 V^2(X)), which the prefix code could not use because `01` is already a letter.
   On all 7 machines, after 10 s and after 40 s, at most 8 cells of either side stay uncovered, as short separators
   (mostly one cell) between letter blocks, and that count does not grow.
6. **Simulator with that parser** (`lazy6.py`). Uncovered runs become opaque items of capacity 0, so a visit that
   reaches one is an overflow and is simulated raw. Checks: `difftest6.py` (3,000 iterations each on
   `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` and `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`, every lazy
   configuration found in the raw run) and `verify6.py` (35,073 batched jumps on three machines, each replayed
   unbatched, 0 mismatches). Batched runs, 60 s each (`bench6_60.jsonl`):

| machine | log10 raw-equivalent steps |
|---|---|
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | 256 |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 306 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 243 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 195 |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 311 |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 285 |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | 265 |

   None halted. (Jumps whose N exceeds the verification cap are checked only by the capacity arithmetic.)

**Canonical form and overflow shapes** (`canon.py`, `shapes.py`, `trans.py`, `smallside.py`, `shapes7.jsonl`). `canon.py` letters each side with
the fewest uncovered cells and then the most (shortest) letters, and prints run lengths. On
`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` this gives a clear picture. One side is a word over the doubler `0110`
and the binary digit {`00`, `01`}, the #152 to #155 counter with a 4-cell doubler. Its blank letter `00` has a rule, so
it never overflows and absorbs every carry. The other side is a short word over `11`, `1011`, `1000` and `1010` with
one-cell separators. It overflows again and again, and each overflow's raw phase writes new letters onto the first
side. The halting transition can only be reached in those raw phases.

`shapes.py` tested whether those overflows fall into a few recurring types. Each overflow is abstracted to: which
side overflowed, the state and head cell, and the first 5 letters of each side, with run lengths of 2 or more replaced
by `+`. Over 75 s per machine (138 to 1,112 overflows), almost every overflow had a new shape: 97 to 1,047 shapes,
and 25 to 49% of them first seen in the second half of the run. So a 5-letter window is not a closed model. The
small side carries nested counts (runs such as `1011^a 11 1011^b`), and the epoch map has to track those counts as
numbers, as #152 to #155 do with their 3-register automaton.

**Overflow-to-overflow counts** (`trans.py`, `trans_bb.jsonl`, `smallside.py`, `smallside7.jsonl`). On
`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` the small side at each overflow has the form
`P 1011^a [1][0][1] 1000 1011^b`, with P one of a few short words (`11`, `11 [0] 11`, ...). But a and b (1 to 8)
and the run lengths at the front of the counter side (`0110^n` with n from 1 to 14) do not follow a visible rule.
This holds even when only overflows in one fixed state and head symbol are compared (32 snapshots up to 10^311
steps). So the overflow-to-overflow map is not a simple affine rewrite on run lengths. It looks more like a finite
controller reading digits off the counter word, a Collatz-like regime, than like #152 to #155's deterministic
counter.

Size of each side at every overflow, 75 s per machine (`smallside7.jsonl`):

- **Bounded overflowing side (2 machines).** On `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` (141 overflows, all on
  one side) the overflowing side stays at 50 to 58 cells while the counter side grows to 10,231 cells (10^311
  steps). On `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` it stays at 66 to 94 cells after an early 220. For these
  two the model class is clear: a bounded word (finitely many states) acting on a doubler-binary counter word.
  Non-halting then reduces to the controller never reaching the halting transition for any counter word that can
  occur. That needs either an invariant on the counter word or a probabilistic argument, which is the cryptid
  situation.
- **Both sides grow (5 machines).** On the others both sides reach thousands of cells, or overflows switch sides.
  These need a nested model, with a counter on each side.

**What blocks a proof now.** No simple count rewrite exists. A proof for the two bounded machines would start from
the finite controller: list its reachable states with the counter word abstracted (for example by its first few
letters and the carries they produce) and look for a closed set that avoids the halt. Whether such a set exists, or
the behaviour is genuinely Collatz-like, is the open question.

More files: `lazy4.py`, `lazy5.py` (variable width, batching), `lazy6.py`, `closed.py`, `gaps.py`, `difftest6.py`, `validate6.py`, `verify6.py`, `bench6.py`, `epochs6.py`, `canon.py`, `shapes.py`, `trans.py`, `smallside.py`, `vcode.py` (prefix-code rule finder),
`validate5.py`, `difftest.py`, `bench2.py`, `epochs.py`, `tailstats.py`, and the configurations `cfg12.txt`,
`cfg7.txt`, `cfg7v.txt`. Run with `PYTHONPATH=.` from `tools/visit-carry/`.
