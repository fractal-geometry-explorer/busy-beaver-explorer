# Embedding screen: is one holdout running inside another machine? (8 December 2026)

Busycoq PR 137 decided `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` without simulating it: its run is a run of
another, already decided machine. The same-table screen of `related.py` (720 renamings, both orientations, 10^7
steps from blank) has no such pair left among the open holdouts. This screen looks for the wider kinds of embedding.

## What was searched

Tools: `tools/embed/` (README there). Every one of the 608 holdouts, and the 66 five-state machines named in the
bbchallenge wiki (Skelet machines, finned machines, champions), was run for 10^9 steps or to a tape of 30,000 cells.
At every step where the head enters a cell never visited before, the trimmed tape and head offset were hashed
(30.2 million fingerprints):

1. **Later phases, other tables, mirror images.** The raw fingerprint and its mirror image, matched across all
   machines at any times (not only from blank and not only within 10^7 steps).
2. **Block encodings.** The tape cut into k-cell blocks (k = 2 to 8) aligned at the head; if every block is `0^k` or
   one fixed word `w`, the decoded binary tape is hashed. A match of a decoded tape of M with a raw tape of N says M
   may run N with each cell written as a k-cell block (a slowed, encoded copy). A match with M's own earlier tape
   would be a *self-emulation*: if it held for every transition the run uses, the run from the earlier
   configuration would replay itself at a larger scale forever, a non-halting proof of a kind no bbchallenge decider
   uses.
3. **Exact check.** Each encoded match was tested by a finite block-simulation check (`emu.py`): for every reachable
   (state, entry side) and symbol, the machine M run inside the block `h(s)` must leave on the side N moves to,
   having written `h(N's symbol)`, in a consistent state. If this holds, M from the encoded configuration simulates
   N step by step, and non-halting (or halting) transfers.

## Results

- **No block emulation.** 8,606 (machine, machine, k, w) pairs share at least one encoded tape. None passes the
  exact check (3,875 leave a block on the wrong side, 3,383 write the wrong block, the rest halt or are
  inconsistent), and only two pairs share more than ten encoded tapes. The matches are coincidences of simple tapes
  (long runs of 1s scale to long runs of 1s). No holdout runs another machine, or itself, under a uniform k-cell
  code with k ≤ 8 in 10^9 steps.
- **No decided machine inside an open one.** Raw matches at any time, across tables and mirror images: 4,561 pairs.
  The sustained ones (thousands of shared tapes through the whole run) are the known relations of `related.json`
  and the known families (F05 and its five-state core, the PR 82/93 chaotic Bell cluster, the 1RB0LC_0RC0RB
  group). With a decided never-halting machine, every shared stretch is short (at most a few hundred tapes, then the
  runs part). With halting machines, the pairs of the PR 82/93 cluster share tapes all the way, but the halts do
  not transfer: from 600 perturbed copies of the shared tape, `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` and the
  halting `1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---` never halt together (111 halts, all in one machine only).
- **The BB(5) machines.** The closest is Finned #3 (`1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA`), which shares 403 tapes
  (mirrored) with `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` up to 10^9 steps; they are all tapes
  `1^n 0 1^(2n)`, met by both machines in unrelated states. No embedding.
- **One new link: G05's `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` runs the orbit of G07's carry-wave pair**
  (`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` and its twin `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`). The tables
  are 6 to 8 transitions apart up to renaming, so no table screen links them; the three runs share 15,000 tapes at
  right-end visits from step 148 (79 for the pair) to 4.7·10^8. Evidence that they share one halting question:
  * Both have a kernel Lean reduction to a carry chain: the G05 machine halts iff a sweep brings a power of two
    to the left end (`halts_iff`, `mstep_halt_iff`); the G07 pair halts iff the value carried onto the leftmost
    digit is `2^t − 1` (`halts_iff` in `lean/Wave.lean`).
  * The left-end visits coincide. The G05 block machine (`c/sweeps.c`, 10^9 sweeps) and the G07 digit map
    (`py/obstruction.py`) visit the left end at nearly the same step counts (96,580 and 90,509; 7.08·10^6 and
    7.02·10^6; ...; 6.8815·10^17 both), and the G05 value is `a + 1` or `2(a + 1)` for the G07 value `a`
    (106 ↔ 52, 1,292 ↔ 645, 7,148 ↔ 7,147, 94,000 ↔ 46,999, 281,084 ↔ 140,541, 6,578,056 ↔ 3,289,027,
    283,561,618 ↔ 141,780,808): one is a power of two exactly when the other is `2^t − 1`, at all 7 visits compared.
  * Perturbed starts (`tools/embed/synthpair.py`): the shared tape of step 148/79 with 1 to 3 random blocks of 1s
    added on the left, run to 2–3·10^6 steps: against `1RB1RA_...` 2,300 starts, against the twin 1,000 starts; the
    G05 machine and its partner halt or run on together every time (111 and 59 halts, all common, at nearly the same
    step). Blocks added on the right (the counter's low end, which the real run never perturbs) do break the
    agreement.

  **Proved (kernel only):** `H141594.halts_iff_iter` in
  `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean`: the G05 machine halts iff the G07 map `iter`
  reaches `none`, which is the right-hand side of both G07 machines' `halts_iff` (definitions copied verbatim,
  checked by `tools/embed/same_defs.py`). A G07 cycle start `S0 ds` is the G05 gap `gap 2 ([4, 6, 7, 14] ++ ds) []`;
  68 G05 macro steps reach the wave; the G05 block at the gap is the G07 wave value plus one. So three holdouts in
  two groups are one question, and the G07 map's exact run (no `none` in 4.6·10^24 cycles) gives the G05 machine
  no halt in its first 3·10^26 steps (it had 2.2·10^14 in Lean and 1.95·10^22 by simulation).

## Affine block-length screen (second pass)

A third fingerprint catches tapes that agree up to a stretch of the 1-blocks: at each record event the 0-run
lengths are kept exactly and the 1-run lengths l_i become (l_i - l_0)/g, with g the gcd of the differences, so two
tapes whose blocks satisfy l -> a*l + b hash alike (`tools/embed/aff.c`, joined by `tools/embed/affjoin.py`). Over
the 608 holdouts and the 66 BB5 machines at 10^9 steps it hashed 23.7 million events and found 5,661 matching pairs,
3,435 of them with a real stretch (a, b) != (1, 0); 134 distinct pairs match at 20 or more events.

- The best match (2,593 events) is `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` against
  `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`, blocks doubled. Lean already proves these two halt together
  (EQUIVALENCES.md), so the screen finds a known link.
- Every other pair matches only on tapes made of one repeated block, `(10)^k` or `(110)^k` with a short word at
  each end (checked by rebuilding the tape at the last match of each pair; at most two 1-run lengths occur more
  than once). Many Collatz-like holdouts grow such tapes through every k, so they meet at the same k at unrelated
  times (the matched step counts differ by factors up to 500). The stretch only maps a block of 1 to a block of 2
  or 3. These are coincidences, not links.

So the stretched screen adds no new link. It confirms one known equivalence and finds nothing else.

## Rerun against the machines decided since 4 December (21 December 2026)

Item 11 of `notes/brainstorm-30-dec21.md`. Since the first screens ran, 34 holdouts were decided (25 never halt,
9 halt; listed in `tools/embed/decided_since_dec04.txt`), almost all by upstream busycoq proofs. An open holdout
that runs, or is run by, one of them could fall for free. Everything was redone with today's statuses, and the
fingerprints were taken ten times deeper.

**What was run.** All 608 holdouts to 10^10 steps (was 10^9), width cap 30,000 cells as before. The 195 machines
whose tape was still under 30,000 cells at 10^9 steps (133 open, 15 of the newly decided) are the ones the deeper run
reaches further; the others stop at the cap as before. Raw and mirrored tapes and block codes k = 2..8 (`rec.c`,
28.6 million fingerprints), the stretched 1-run fingerprint (`aff.c`, 22.7 million), and the turning-point
sequences of the reduced-system screen (`recseq.c`, 10^10 steps for the 152 slow-growing open or newly decided
machines). `decided_pairs.py` keeps the pairs of one open and one decided machine.

**Result: no open holdout is tied to a newly decided machine.**

- **Raw tapes, any time, mirrored or not:** 795 open × decided pairs share a tape, 186 of them with a newly decided
  machine. With a newly decided machine the most shared tapes is 50, for the GoodPair twins
  `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` and `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` (the second
  halts by busycoq PR 159), a relation already known and settled the other way: GoodPair is false and the open twin's halt does not
  follow from the other's. Next come 16 tapes (`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` with the vampire-family
  `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`, at steps 2.1·10^9 and 6.3·10^6, unrelated times) and 10 or fewer for
  every other pair. The sustained matches (hundreds to 60,000 tapes) are all the known ones of the first pass, with
  decisions older than 4 December: the PR 82/93 chaotic-bell cluster and the `1RB0LB_0RC0LD_1LD1RE` same-tapes
  group, whose halts do not transfer.
- **Block codes:** 6,277 encoded matches; none passes the exact block-simulation check (`emu.py`: 3,958 leave the
  block on the wrong side, 3,454 write the wrong block, 33 halt inside or are inconsistent). Still no uniform
  k-cell emulation, k ≤ 8, at 10^10 steps, between any two holdouts or of a holdout by itself.
- **Stretched 1-runs:** 147 open × decided pairs with a real stretch, at most 148 shared events. At the last shared
  event no pair has three or more repeated 1-run lengths: all are tapes of one repeated block like `(10)^k`, the
  coincidence of the first pass. The largest ones pair open machines with the vampire-family halters
  (`1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`, `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`), whose tapes are long
  runs of `10`.
- **Known relations** (`related.json`, `reductions.json`, busycoq equivalence classes, `EQUIVALENCES.md`): the only
  links from an open machine to a newly decided one are same table, other start state, and they are already worked
  out: `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` with the R15 machine `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`,
  `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` with `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` and
  `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` (distinct orbits of the vampire map, `bb6-vampire-family/README.md`),
  and the GoodPair twins.
- **Reduced systems** (`REDUCED_EQUIVALENCE_SCREEN.md`): see the section of the same date there; no new relation.

So the 34 new decisions give no free decisions by embedding or equivalence. Outputs (pair lists, turning-point
sequences, chunk lists) are in the project folder `embed-rerun-20261221/`.

Reproduce (about 2.5 h on 4 cores):

    gcc -O2 -o rec rec.c && gcc -O2 -o aff aff.c && gcc -O2 -o tapeat tapeat.c
    awk '{print $2, $1}' ../../holdouts/negative_results/BB6_holdouts_608.txt | xargs -P4 -n2 sh -c './rec $0 $1 10000000000 30000 ev/$1.bin'
    awk '{print $2, $1}' ../../holdouts/negative_results/BB6_holdouts_608.txt | xargs -P4 -n2 sh -c './aff $0 $1 10000000000 30000 av/$1.bin'
    python3 join.py ev j10 && python3 verify.py j10_dec.json good.json ../../holdouts/negative_results/BB6_holdouts_608.txt
    python3 decided_pairs.py raw j10_raw.json raw_od.json
    python3 affjoin.py av aff10.json && python3 decided_pairs.py aff aff10.json aff_od.json ./tapeat

## What this leaves

- Uniform k-cell codes are ruled out as a source of decisions for k ≤ 8 at these depths (10^10 steps since the 21 December rerun). Untested: codes with
  blocks of different lengths for 0 and 1, codes that hold only on the transitions the run uses (the exact check
  demands every transition of every reachable state), and embeddings that start after 10^9 steps.
- Closed families of decided machines entered by a different table's run need each proof's family as an
  executable predicate; only the sibling proof of section 4 of the upstream note has one (`tools/sibling-fam/`).
