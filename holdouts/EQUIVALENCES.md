# Machines whose halting questions are the same

Can the 552 holdouts open when this search was made be grouped so that one proof settles several of them? This page reports a search for
pairs that provably halt together, beyond the relations already found by `related.py` (`related.json`: the same table
with another start, the same run, slowed copies, the same tapes up to a shift or mirror). **The result is negative.
No new pair could be proved cheaply, so 552 distinct open questions remain.** The tools stay in `tools/` for later
use.

The [equivalence map](https://fractal-geometry-explorer.github.io/busy-beaver-explorer/holdouts/equivalence-map.html)
draws every tie on this page as a graph and keeps the count current (`holdouts/equiv_map.py`, from `holdouts/equivalences.json`;
edit that file too when a tie is added here).

**Update.** A later proof, not a cheap one, does link one pair: `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` halts
from blank tape if and only if `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` does (`F10.halts_iff`, kernel only, in
[`F10-doubling/`](F10-doubling/README.md)). The first runs the second's run with every block of ones doubled; the
proof gives both round trips as one map on lists of block lengths, since no local re-sync exists.

**Update (5 December 2026).** A second pair is linked: `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` halts from blank
tape if and only if `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` does (`R04.halts_iff`, kernel only, in
[`R04-pair/`](R04-pair/README.md)). The tapes differ by unbounded amounts during the right sweeps, so there is no re-sync
on equal tapes; the proof runs both on one tape with a third symbol (a mark where the first has 1 and the second 0), and
a 3-cell closed tape language shows a mark is read only where the two agree.

**Update (8 December 2026).** Three machines are linked: `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`, its twin
`1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` and `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` each halt from blank tape
if and only if the G07 carry-wave map on digit lists reaches `none` (Lean, kernel only: `halts_iff` in the pair's
`lean/Wave.lean`, `H141594.halts_iff_iter` in
[`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean`](1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/README.md);
Coq on busycoq: `CarryWave.eqv12` in that folder's `coq/Eqv_CarryWave.v`, `CarryWave3.eqv13` in `coq/Eqv_CarryWave3.v`). The tables are 6 to 8
transitions apart, so no table screen links them; the embedding screen ([EMBEDDING_SCREEN.md](EMBEDDING_SCREEN.md))
found the shared tapes. The pair zigzags a carry wave through the digits; the third machine runs the same orbit with a
moving gap whose block holds the wave value plus one.

**Update (9 December 2026).** The F11 insertion pair is linked with no condition left: `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` halts from blank
tape if and only if `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` does (`halts_iff_partner`, kernel only, in
[`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/Shield.lean`](1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/README.md)). The part of the tape that holds the extra word, cut off at a fixed cell, is
a finite *shield*: whatever the rest of the tape does, both runs answer every visit the same way (section "The F11 pair
without GoodPair" below).

**Update (25 December 2026).** The ray pair: `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` halts from blank tape if and only if
`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` does (`RayPair.halts_iff`, kernel only, in [`ray-pair/`](ray-pair/README.md)). One table, two
starts. The tapes become equal except at the left end, and nine pairs of words cover every way the two ends can differ, once the cells they come
to share are handed to the common part (`tools/lean/TM/MovingShield.lean`). The pair was found by the shadowing screen of
`tools/endscreen`.

**Update (25 December 2026).** Nine holdouts contain one core of seven transitions, halt on the same pattern, and differ only
when a sweep runs into four 0s ([`halving-cascade/README.md`](halving-cascade/README.md), section 7; Lean `Core.halt_together`).
This is not an equivalence from blank tape: the runs part at the far end of the tape.

## Method

**Re-sync bisimulation (`tools/lean/TM/Sync.lean`, `tools/py/syncpair.py`).** X and Y run on one tape. A *pair* (p, q)
means both runs have the same tape and head, X is in state p and Y in state q. A closed tape language (the windows
of `bbtools.ctl`, or two DFAs found by SAT) covers every configuration of X's run from blank tape. For each pair and
each abstract configuration of X in state p, the checker expands cells next to the head as needed. It must find
either n ≥ 1 steps of X and m ≥ 1 steps of Y after which the tape and head agree again (a new pair), or a halt of
both. When every pair reachable from (A, A) closes, `TM.Sync.halts_iff` proves `Halts X ↔ Halts Y` with one
`decide` per certificate. `tools/lean/Test/Sync.lean` is a small worked example: BB(2) against a copy that takes a
three-step detour.

With `--sat`, the SAT search is a loop. Each context where the bisimulation fails is added as a forbidden
(state, left word, right word) to satctl's encoding, without its no-halt clauses, and the search runs again for
DFAs that exclude every forbidden context.

**Configuration hashes (`tools/c/cfghash.c`).** For candidates beyond `related.json`, this tool hashes each
configuration's tape relative to the head, forward and mirrored. It samples a configuration when its hash is
divisible by a modulus, so the sample depends only on the tape and not on the history. Every holdout was run for
3·10⁸ steps. Whenever two machines shared a sampled hash, the pair was aligned and run together.

## Results

**The known relations.** The 51 pairs already in `related.json` were all run through the re-sync checker,
unrestricted, over window languages of 2 to 14 cells, and over SAT DFAs of up to 8 + 8 states. None of them closes.
Siblings that differ in one transition part exactly at the rare events that decide halting. Typical cases:

- **F05 F-row variants.** Examples are `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` and
  `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`. They part only at F events, about 2 per 2·10⁶ steps. Re-syncing then
  takes 21 steps of one against 1 of the other, and needs about 17 cells of left context that no small regular
  language pins down.
- **F03.** `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` and `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` re-sync only
  when a counter at F entry is in one residue class. There were 4 F events in 10⁹ steps.
  **Update, 5 December 2026.** This pair halts together. DeepMind's word-run reductions of the two machines
  (cryptids PR 61) are the same text: the same modes, tokens, invariant, start and macro step `stepMacro`; only the
  machine, the F0 transition and one step count (6 against 8) in one soundness case differ. Each proof shows that its
  machine halts exactly when the orbit of `stepMacro` from the start reaches `none`, so both questions are one.
  Lean proves it (`halts_iff_pair`, kernel, on DeepMind's library with Mathlib; standard axioms only): see
  [`tools/deepmind/wordrun/f03/`](../tools/deepmind/wordrun/f03/README.md).
- **G12 1a/1b.** `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` and `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` halt
  together. Coq showed it first (`halts_iff_corner`, one model map for both tables, in the machine's `coq/` folder).
  **6 December 2026:** also in Lean on DeepMind's library. DeepMind's segmented reductions of the two (cryptids PRs 71
  and 72) are the same text apart from F0; their case analysis, written out as one map `next`, gives
  `halts_iff_pair` and `halts_iff_next`: see
  [`tools/deepmind/segmented/pair-1RB1LA/`](../tools/deepmind/segmented/pair-1RB1LA/README.md).
- **F02.** `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` and `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` need "F reads 0
  only with a 1 to its left". That holds for 10⁸ steps, but no DFA invariant up to 8 × 8 states rules out the
  opposite.
- **Same table, different start (F05).** `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` and
  `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` have the same F-event counts out to 10²⁰⁰ steps (block level), but
  their configurations never coincide within 3·10⁹ steps. At 7.29·10⁸ steps the interior blocks agree
  ([465, 135, 1171, 1776, 8606]), while the first block (2 against 10) and the tail differ. An equivalence would
  need a proof at the level of blocks, not a local re-sync.

**New candidates from the hash screen.** The screen found 23 pairs that share sampled tapes and are not in
`related.json`. The table shows a combined run of 3·10⁵ steps from blank tape with `syncpair.py resync`:

- **ok:** every time the runs parted, they re-synced within 40 + 40 steps. The table gives the number of breaks.
- **fail:** at the step shown, in the state pair shown, they never re-sync locally.
- **fail at step 0 or 1:** the shared tapes are in different frames or at other times, so the runs do not start out
  together.

| kind | X | Y | 3·10⁵ steps together | breaks |
|---|---|---|---|---|
| F | `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | ok | 1131 |
| F | `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` | ok | 2 |
| F | `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | fail at 1 (BB) | 0 |
| F | `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` | `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | fail at 1 (BB) | 0 |
| F | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | fail at 49250 (EA) | 326 |
| F | `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | ok | 1110 |
| F | `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | ok | 1111 |
| F | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` | ok | 2 |
| F | `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---` | `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | ok | 136 |
| F | `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---` | `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` | ok | 25030 |
| F | `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | ok | 31213 |
| F | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | fail at 59376 (AE) | 5063 |
| F | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | ok | 25565 |
| F | `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | fail at 680 (CD) | 34 |
| F | `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC` | `1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---` | fail at 2412 (BB) | 182 |
| F | `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | fail at 13 (CE) | 1 |
| F | `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | fail at 17 (DE) | 1 |
| F | `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | fail at 35 (CD) | 3 |
| F | `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | fail at 7 (BB) | 1 |
| F | `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` | `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | fail at 44 (AB) | 1 |
| F | `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | fail at 92914 (CB) | 10 |
| M | `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | fail at 0 (AA) | 0 |
| M | `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | fail at 3 (CB) | 1 |

(F: same tapes; M: mirror image, Y run with its directions reversed.)

The ten "ok" pairs travel together for 3·10⁵ steps. All of them still part at rare events where a local
re-sync needs context that no window or SAT-DFA language of the tried sizes can supply, so the symbolic closure stays
open. In every case where it was measured, the rare events are the F-row or end-of-tape events, the same events
the holdouts' own halting questions depend on.

One near miss is worth recording; the next section settles it as far as it can be settled.

## The mirror pair: no proof from the tables

The tables of `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` (X) and the mirror image of
`1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` (Y), with D and E swapped, agree except in the direction of A0, and
both halt only on the same transition. **Result: no argument about the two tables can prove that they halt together,
and none can prove that they do not.** Whether they do is a question about their particular runs from blank tape.

**How the runs differ.** Both machines have exact pass maps: Y's `next` (proved in Lean, `lean/Phases.lean` in Y's
folder) and X's `step` (`py/model.py` in X's folder). X's right-end visit `T(none, c, a)` is the mirror image of Y's
pass start `PS a c = B> 0 0 (10)^a 1^c`, so the two maps act on the same states. They agree at every pass start with
c even (checked at all 39,800 with a < 200, c < 400). The tables differ only where a pass ends at the tape end with a
single 1 left. That happens only in an *odd event*, when c is odd, and odd events are the only places where either
machine can halt. There the maps part: Y rebounds
off the end, while X leaves a *bracket* `(01)^k 1` behind and its right part restarts from a small seed.
`py/partner.py lag` in Y's folder follows both runs. In the first 2·10⁵ passes the pattern is always the same. The
runs part at an odd event. Later, after X's bracket has been absorbed, X's run is Y's run again, delayed by a few
passes (0, then 2, then 4). The odd events out to 3·10⁸ passes show the same thing, with delays of 4 and 6. The
pass map is two-to-one, so different runs keep falling together.

| pass | event |
|---|---|
| 0–2 | the same run |
| 3 | they part (Y `PS 0 12`, X `T(none, 13, 0)`) |
| 49–82 | the same run again |
| 83 | they part |
| 153 | X is Y delayed by 2 passes |
| 495 | they part |
| 581 | X is Y delayed by 4 passes |
| … | the same pattern: seven partings and seven rejoinings in 2·10⁵ passes |

The halting tests are not the same, though. An odd stretch that starts at `PS 0 A`, or at X's odd pool A, halts iff
A = 2^(k+2) − 2k − 3 for some k. That is the same test for both machines, but it is applied to different lists
(`py/partner.py events`, 3·10⁸ passes):

- Y's odd stretches start at A = 5, 61, 165, 253, 989, 1021, 1853, 13309, 26333, 44669, 67581, 19855861, 169438117,
  213734333, 283866789;
- X's odd pools without a bracket are A = 5, 13, 165, 989, 1853, 13309, 26333, 44669, 49909, 19855861, 169438117,
  283866789. Its pools behind a bracket cannot halt.

Most values are shared, but 61, 253, 1021, 67581 and 213734333 occur only in Y, and 13 and 49909 only in X. No value
on either list is a halting value. A future halting value could fall on the list of one machine only.

**Lean: halting together is not a property of the tables** (`lean/Partner.lean` in Y's folder). The file takes two
pass-start tapes c of Y and X's mirror images `mirror c` of them:

- from `PS 0 39`, Y reaches its own run from blank tape (phase 83, `ps_0_39_iff`), but X halts from
  `mirror (PS 0 39)` after 44,274 steps (`partner_halts_39`);
- from `PS 22 3`, Y halts (`ps_22_3_halts`), but X, from `mirror (PS 22 3)`, reaches the configuration of its own
  blank-tape run at step 730,147 after 1,499,945 steps (`partner_iff_22_3`, by `native_decide`).

`together_forces_halts` then says that if the two machines halted together on these two pairs of tapes, both would
halt from blank tape. Both are open holdouts that run 10⁸ phases or more without halting. So an equivalence proof
cannot be uniform over tapes: it has to use the runs from blank tape themselves. A non-equivalence proof would have
to show that one of the machines halts. `py/partner.py local` lists many more such tapes (for example `PS 0 37`,
`PS 0 42` and `PS 1 24`).

## Pairs whose runs differ by one inserted word (17 November 2026)

The F09 pair 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE / 1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC was settled by a
relation the re-sync search above cannot see: the two runs are not step-aligned, but one tape is the other with one
word more. A new search looked for that kind of relation everywhere.

**Screen.** `tools/c/extev.c` recorded the new-extreme events of all 608 holdouts to 10^9 steps; `tools/py/evfp.py`
ranked pairs by shared k-grams of (side, change in the number of 1s), plain and mirrored; `tools/c/evdiff.c` compared
the tapes of candidate pairs at matching tape-end events and kept those whose difference stays one short word. Then
`tools/c/inslock.c` was run on all 287 pairs of open holdouts with one table (`related.json`): it finds a moment where
one configuration is the other with a word inserted, then follows the shorter run step by step. When the head crosses
the place of the word, the longer run must cross the word in the state it entered (a *transparent crossing*), or the
word may move one cell along a matching cell (a *shift*). Every 10^8 steps the longer run is simulated to the matching
step and compared cell by cell.

**Result.** 10 pairs stay related in this way for 3·10^9 steps (with `NOEXC=1`, exactly the rules of the Lean file
below). Four are the known T63 group of F09 (1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB--- and its three partners). The
other four pairs are new, and each was checked from the exact starting relation of its Lean file to 10^10 steps
(`tools/c/inscheck.c`):

| pair | word, where | crossings in 10^10 steps | what it means |
|---|---|---|---|
| 1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE / 1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA (F01) | one copy of the period-10 block `1011011011`, 5 cells from the left end | 94,671, all in state A going left or D going right | the regular left part has one copy more; the irregular region that decides halting is the same in both |
| 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE / 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE (F11) | `01010101` in the background, about 440 cells from the right end | 210,678 | one block of the second machine's sweep counter is 4 longer (same parity) |
| 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- / 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- (F08) | `0101`, about 250 cells from the left end | 377 | the word sits in the tail of the second machine's pair counter. Both halt (shok-ing/bb6, 1 Dec 2026), at different bounces: `GoodPair` fails at tail visit 101 (bounce 2.674·10^14), where the word reaches the tail's active end |
| 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- / 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- (F06) | `0101` near the right end | 64 | the second item list is the first with one item 2 longer (all 2·10^7 sweeps checked on the item model of the first machine); that item drifts into the far-end items where a halt would be decided, so this coupling probably breaks before it matters |

**Lean.** `tools/lean/TM/Insert.lean` proves the general statement `halts_iff_of_good`: if `c'` is `c` with a word
inserted and the followed run of `c` never reaches a bad moment (`Good`), then `c` halts if and only if `c'` does.
`holdouts/insert_pair.py` writes a file `lean/Insert_<partner>.lean` for each pair (state renaming or mirror, the two
starting configurations by `decide`, the starting relation), with **`halt_together`: if `GoodPair` holds, the two
machines halt from blank tape together.** `GoodPair` is not proved for any of the four. A local window argument like
the one that settled the F09 pair (`RightEnd.lean`) does not close here: with the rest of the tape left free, the head
can come back to the word in states that the real runs never use (a search over windows of 15 to 45 cells at the left
end of the F01 pair, not kept in the repository, always reached bad configurations). Proving `GoodPair` needs a fact about the whole run, for example for
the F01 pair that the head reaches the left part only in state A after a full pass.

```sh
gcc -O2 -o inslock tools/c/inslock.c && NOEXC=1 ./inslock 1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE D 3000000000 100000000 q 44 4 3000
gcc -O2 -o inscheck tools/c/inscheck.c && NOEXC=1 ./inscheck 1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE D 1 A 85 r 1 1011011011 10000000000
python3 holdouts/insert_pair.py 1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE 1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA Y 1 85
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE/lean/check.sh
```

The other starting relations: `inscheck 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE E 3 A 26 r 1 01010101`,
`inscheck 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- D 0 A 15 r 1 0101`,
`inscheck 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- A 11 C 18 r 1 0101`.

No pair here is a proved equivalence, so the count of distinct open questions does not change, but four pairs of
questions are now reduced to one condition each.

## Trying to prove GoodPair (17 November 2026)

**Result: `GoodPair` is not proved for any of the four pairs, and for the first three it cannot be proved without
understanding the irregular part of the machine.** For the fourth pair the coupling itself fails: `GoodPair` is
false there (by the item model, not in Lean), at sweep 72,734,792,369, about 1.0·10^22 steps.

**F01** (1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE / 1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA). At each pass the
tape is `0 (011)^4 (1011011011)^k I`. To 10^10 steps (47,331 passes, `c/engine.c` in the first machine's folder):
k grows by one block about every 7 passes and shrank only once (pass 255); the rest I, the *engine*, stays between
126 and 520 cells and never repeats; its first 33 to 70 cells are a 7-periodic *emitter* that hands one block to the
left part per period; 20 cells inside the blocks every pass crosses right once in D and left once in A. The engine
never sees k, so the partner (one block more) runs the same engine, and `GoodPair` says exactly that the engine
never eats back through all the blocks. A proof from the left part alone is impossible: with the boundary at the end
of the blocks or 30 cells into the emitter, an adversary that may send the head across in any state reaches more
than 3,000 contents, about 200 irregular visits to the left end and over 1,000 halts (`py/shield.py`). So
`GoodPair` needs a description of the engine, the same thing the halting question needs.

**F11 and F08.** The same test (`tools/py/shield.py`, any machine, any end) on the region holding the extra word
(460 cells from the right end of 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE, 260 from the left end of
1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---) also grows past 3,000 contents with over 900 halting visits. The word sits
next to the defect region in the first and in the left counter in the second, both of which are not understood.

**F06** (1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- / 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---). The partner is the
first table run from state C. In the item model of the first machine (its README) the partner's first item list is
[(2,0),(5,1)] against [(2,0),(3,1)]: one item 2 longer. `c/items_pair.c` runs both item lists in step and checks
after every sweep that the partner's tape is the first one with four cells more. The extra length always sits in
one of the last three items, the far-end leftovers; at the rare sweeps that reach them it moves between them, and
the item holding it shrinks (value 64 at sweep 395, 12 at 10^8, 9 at 2.2·10^9, 3 at 2.2·10^10, 1 at 4.5·10^10). Twice early on (sweeps 11 and 12)
the item lists differ in shape but the tapes still differ by four cells only. At sweep 64,144,857,777 the lists part
in shape again (a merge in the first run, a plain sweep in the partner) with the tapes still four cells apart. Then
at sweep 72,734,792,369 (step 1.016·10^22 of the first run) the first run's sweep reaches the end of its list and
does an end reset, which turns every separator into a 1 and puts a new item (2,0) in front, while in the partner the
same sweep stops at an earlier item. Afterwards the lists are

    first:    (2,0) (53885261825,1) (19134581049,1) ... (145,1) (55,1) (1,1)
    partner:  (53885261828,0) (19134581049,0) ... (145,0) (53,0) (1,0) (0,1)

The tapes already differ in the sixth cell and again near the right end, so the partner's tape is no longer the
first one with a word inserted, and `GoodPair` fails (`Good` would keep `Rel` true at every sweep start). This
rests on the item model, which is exact against the machine wherever it was compared (its README) but is not
proved in Lean; checking the break cell by cell is out of reach at 10^22 steps. It does **not** show that the two
machines differ on halting: after the break their halting questions are simply not tied by this coupling.

**The map pair** 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE / 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE, which the
map sweep flagged as running in step. Both phase maps are proved in Lean (`lean/Phases.lean` in each folder). With
phi: e(x, z) -> e(x, z), r(x, y) -> a(x, y - 1), q(m, k, t) -> q(m, k/2, t), the maps commute (up to a skipped
phase) on every phase with parameters below 14 except the all-ones phases r(0, y) and the phases q(0, k, 0)
(`py/partner.py check` and `orbits` in the second folder). The runs therefore travel together and part only at
all-ones tapes: in the first 2·10^5 phases of the first machine they part 4 times, each time just after a shared
all-ones tape (lengths 5, 279, 5882, 12114 in the first, 4, 278, 5881, 12113 in the second), and rejoin each time
after a few hundred to a few thousand phases. The first machine's other all-ones tapes (10, 71, 466, 763, ...) fall
in stretches where the runs are apart. But the all-ones tapes are exactly where both machines
decide halting, and there the tests disagree. By the fatal lists proved in each folder's `lean/Phases.lean`
(`fatal_list`, all n < 10^5), the first halts from the all-ones tape r(0, n) exactly for n = 0, 6 and
32·2^k − 2k − 12, the second from a(0, n − 1) exactly for n − 1 = 3 and 28·2^j − 2j − 13. These never meet:
32·2^k − 2k − 13 = 28·2^j − 2j − 13 would need 2^(j+2)·(2^(k−j+3) − 7) = 2(k − j), which has no solution. So at a shared all-ones moment (below 10^5, and at every length if the formulas hold beyond) at most one of them halts: the maps cannot show that the two
machines halt together, and they are two questions, like the mirror pair above.

## Running the GoodPair pairs far (7 December 2026)

`tools/c/pairrun.cpp` follows a pair with the exact accelerator of `tools/c/rleaccel.cpp` instead of cell by cell.
Both runs use the one table (from blank tape in the two start states of the `inscheck` lines above), with blocks of 4
cells and a back symbol; the short run's blocks are aligned so that, while the coupling holds, both runs have the
same blocks on each side of the word (4 divides the word length). At every 16th visit of the short run's head to a
blank end, the long run is advanced to its visit with the same side, state and width plus the word length, and the
two tapes are compared cell for cell through polynomial hashes of their run lists: the coupling holds there exactly
when the long tape is the short one with the word's cells inserted somewhere (`Rel` of `tools/lean/TM/Insert.lean`;
`Good` keeps `Rel` true, so a failed comparison would show `GoodPair` false). A passed comparison is evidence, not a
proof: `Good` also asks how the head crosses the word in between. Feeding it a wrong word length (4 for the F11 pair,
8 for the F06 pair) finds no match, as it should.

| pair | reached (short run's steps) | comparisons | end visits | where the word sits |
|---|---|---|---|---|
| F11 (1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE / 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE) | 2.3·10^16 | 3,345,359 | 53,525,731 | among the sparse defects of the background near the right end, 762 to 771 cells from the right end at the end; it moves away from the end slowly (59 cells at the start, 400 at 1.4·10^8 steps, 502 at 1.6·10^12, 610 at 1.6·10^14, 660 at 10^15, 760 at 4·10^15) |
| F06 (1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- / 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---) | 1.0·10^17 | 14,436,137 | 230,978,182 | within 100 cells of the right end (where the far-end items are); it is crossed only at the rare sweeps that reach those items: the long run's lead grows from 7 steps to 703 in 29 jumps, the last at step 6.65·10^16 |

**F11.** Coupled at every comparison up to 2.3·10^16 steps of the short run (tape width 2.14·10^8 cells), 10^5 times
further than the cell-level check of 10^10 and past the bounce (2.67·10^14) where the F08 pair broke. The long run's
lead grows steadily (7·10^8 steps at the end), so the head does cross the word on many sweeps and every crossing so
far leaves it in place. Most of the run is plain sweeping, but there are rare long stretches in which the head stays within the last 700 cells
(the defect region, just short of the word) and visits no end: about 2 minutes of the run near 2.6·10^14 and
1.6·10^15 steps, and about 4·10^10 steps (an hour of the accelerator, which crawls there at 3·10^7 steps a second)
near 4.04·10^15. A direct cell-level run from that checkpoint (blank padding, 10^8 steps a second) came out of it
into an ordinary sweep to the left end, and the comparison after it passed. Another such stretch came near 1.23·10^16 steps and also ended in ordinary sweeps. The job was paused at
2.3·10^16 steps (its checkpoint resumes with `longrun.py retry` and `run`). By the lead's own
yardstick (survival to 10^15) a proof attempt of `GoodPair` for this pair is now worth making; what it needs is still a
description of the defect region near the right end, in which the word sits (previous section).

**F06.** Coupled at every comparison to 10^17 steps, a cell-exact check that agrees with the item model of
`c/items_pair.c` over that whole range (the model's coupling holds until sweep 72,734,792,369, step 1.016·10^22).
The break of the previous section, at 10^22, is beyond this accelerator (its speed falls as the counter's items
grow), so it still rests on the item model alone. On the board (`one_lemma_away.json`) the F06 pair now leaves the
GoodPair entry: `GoodPair` is false for it on the item model, so proving it is not a route.

    g++ -O2 -o pairrun tools/c/pairrun.cpp
    ./pairrun 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE E 3 A 26 8 4 1e15 --every 16    # about 75 minutes
    ./pairrun 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- A 11 C 18 4 4 1e17 --every 16    # about 35 minutes

The long runs were longrun jobs `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE-goodpair-run` and
`1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA----goodpair-run` (project files, `jobs/`; their `log.txt` lists every check
at a power of two and once a minute).

## The F11 pair without GoodPair (9 December 2026)

**Result: `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` and `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` halt together (Lean, kernel only, no conditions).** `GoodPair`
was not proved; a stronger and simpler fact was. The proof is in `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/Shield.lean`
(`halts_iff_partner`), with the general step in `tools/lean/TM/Shield.lean` (`halts_iff_of_shield`).

What the region near the word looks like. In the table's own frame (run from E for the partner, from A for the first
machine) the defects of the background stay at fixed cells for the whole run (checked to 2·10^9 steps: the first ones
sit at cells 1, 10, 35, then about 88, 105, ...). The tape grows only on the left, where every round adds one pair to a
long block `(10)^m`. Between that block and the defects there is one short block of background, of 2 or 3 gaps in the
run from E and 6 or 7 in the run from A: the extra word. The blocks after it are periodic too: the first 1, 2, ..., 9 blocks repeat with periods 4, 8, 16, 64, 128,
256, 512, 2048, 4096 rounds, and the defect region beyond looks irregular.

Why that region does not matter. A head moving left across background has only one mode (E on 0, F on 1, two cells per
two steps), so it brings back almost nothing from the right. Cut at cell 13 (run from E) and cell 20 (run from A), just
past the short block. Left of the cut each tape is `(10)^m t` with a tail `t` of 10 to 20 cells. Let the head enter the
left part in any state a left move can enter (B, E, F), at any time, with any tape right of the cut. Treat a step onto
the long block in E as one move (`gadget`: the head sweeps to the left end, adds one pair, and comes back in A if m is
even and F if odd, after 4m+3 steps; any other state takes the block's last pair into the tail). Starting from the pair
of tails at step 73 (from E) and 152 (from A), the pairs reachable this way close at 26 (`pairs`, found by
`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/py/shield.py`), and for every pair and entry state the two runs leave in the same state. So the rest of the tape
gets the same visits from both runs and the two halt together or not at all. The block length needs a lower bound of
2 pairs (tails that begin with 0) or 1 (tails that begin with 1); every visit keeps it.

The kernel checks the 26·3 visits with an abstract run (`asim`), proved sound for every block length (`asim_sound`).
`py/shield.py` also checks that all 6,359 crossings of the cut in the real runs to 2·10^7 steps land in the set, with the
same entry state in both.

## F05 twins: ten pairs with one question each (18 November 2026)

Twenty F05 machines come in pairs whose exact block-list runs (`f05_run.py`) have the same block list at every
recorded left-end event and the same number of F-events to 10^200 steps. The two machines of a pair are the core in
the same frame with the same start state, and their frame-A tables differ only in D1 and F0. Since F is entered only by
D1, the two runs are identical until D reads a 1. The re-sync search at the top of this page failed on these F-row
variants because it needed a re-sync in every context a tape language allows. Here the contexts where the re-sync fails
are allowed: they become the shared question. A symbolic simulation of both machines from D reading 1, with every
other cell unknown, finds the window that makes them meet again (`holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_twins.py`):

- if the cell left of D is 1, F reads it and both machines halt;
- if the window holds (`0 0 D>1` for seven pairs, `1 0 0 0 D>1 1` for the three pairs where one machine has F0 = 0LE),
  the machines meet again in the same configuration after the step counts shown, for every tape around;
- otherwise the configuration is *bad*, and the two machines may part there.

**Lean.** `tools/lean/TM/Resync.lean` proves the general statement `TM.halt_together`. If two machines agree at every
synchronised configuration that is not a segment start, never halt there, and every segment start that is not bad
either re-synchronises or makes both halt, then their runs from a common start meet a bad configuration together, and
if they never do, the machines halt together. Each pair has a generated file `lean/Twin.lean` in the folder of its
first machine. It checks the three hypotheses for every configuration (`resync`; the window cases by computation)
and states **`halt_together`: the two frame-A runs from blank tape reach a bad configuration together, and if they
never do, the two machines halt from blank tape together** (through each machine's `halts_iff`). All ten compile in
the kernel with no `sorry`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.

| machine | twin | frame, start | frame A: D1 / F0 | window | steps to meet |
|---|---|---|---|---|---|
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE--- | 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- | A, A | 0LF / 0RE vs 0LF / 1LB | `0 0 D>1` | 2 / 4 |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE--- | 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA--- | A, A | 0LF / 0LE vs 0LF / 1LA | `1 0 0 0 D>1 1` | 22 / 2 |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- | 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB--- | A, A | 1LF / 0RE vs 1LF / 1LB | `0 0 D>1` | 2 / 4 |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB--- | 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD--- | A, A | 1LF / 0LB vs 1LF / 1LD | `0 0 D>1` | 4 / 2 |
| 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD--- | B, C | 0LF / 1LB vs 1LF / 1RA | `0 0 D>1` | 3 / 3 |
| 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA--- | B, C | 0LF / 0LE vs 1LF / 0RC | `1 0 0 0 D>1 1` | 16 / 2 |
| 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB--- | B, C | 1LF / 0LB vs 1LF / 1LD | `0 0 D>1` | 4 / 2 |
| 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA--- | 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD--- | G, E | 0LF / 0LE vs 1LF / 0RC | `1 0 0 0 D>1 1` | 16 / 2 |
| 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA--- | 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC--- | G, E | 0LF / 0RE vs 0LF / 1LB | `0 0 D>1` | 2 / 4 |
| 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC--- | 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE--- | G, E | 1LF / 0LB vs 1LF / 1LD | `0 0 D>1` | 4 / 2 |

**What it means.** Every F-event in the family's runs (all 39 run machines, to 10^200 steps) has the tape
`1 0 0 0 D>1 1` around the head, which is inside both windows. That is the context `fevent` in `Family.lean` proves
harmless. So no observed run reaches a bad configuration, and any non-halting proof along the F05 plan (show that every
F-entry is of the proved kind) covers both machines of a pair at once. These are not unconditional equivalences:
`Halts X ↔ Halts Y` is proved only under the shared condition, which is itself open. In the strict count below the
number of distinct open questions does not change, but for planning, these twenty machines are **ten questions**.

The other near-identical F05 runs are pairs with the same frame-A table and a different start; they are the next
section.

```sh
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_twins.py --check   # pairs, windows, step counts
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_twins.py --records # writes lean/Twin.lean and records
. /etc/profile.d/lean.sh && holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/check.sh   # (or any pair's folder)
```

## F05 start twins: one table, two starts (18 November 2026)

Fourteen F05 machines come in seven pairs that are one frame-A table started in state A and in state C. From the
fourth left-end event on, the two block lists agree except that the first block of the start-C run is 16 longer:

| left-end event | step from A | block list | step from C | block list |
|---|---|---|---|---|
| 4 | 284 | [16] | 1,241 | [32] |
| 5 | 537 | [16, 8] | 1,574 | [32, 8] |
| 6 | 4,658 | [12, 16, 44] | 5,775 | [28, 16, 44] |
| 7 | 221,839 | [8, 114, 368, 104] | 223,036 | [24, 114, 368, 104] |

(the pair 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- / 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---; the first rounds are
the same for all seven). At a left-end event nothing is written left of the head, so the start-C tape is the start-A
tape with 32 more alternating cells, the word `(10)^16`, inside the first block. That is the inserted-word relation of
`TM/Insert.lean`, and here it can be followed: each round crosses the word twice in the state it entered, once when
the first block is spread into `(1000)^q` and once when it is folded back, and in between the head stays further right
(it only touches the last cells of the spread block). The start-C run is exactly 80 steps slower per round.

**Lean.** `tools/lean/TM/Rounds.lean` proves `TM.good_of_rounds`: the condition `Good` of `TM.halts_iff_of_good`
(the followed run never reaches a bad moment) splits into one statement per round, if each round ends with the word in
one of a set of allowed places. Each pair has a generated file `lean/StartTwin.lean` in the folder of its start-A
machine (`holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_starttwins.py`). A left-end event `E m X` is the
head in state A at the left end, nothing on its left, `m` alternating cells `0 1 0 1 ...` and then any tape `X` (for
the block list [b1, ..., bk], m = 2 b1 + 2). The file proves:

- **`event_rel`, the lemma about block lists:** for every m, every place n inside the run and every tape X,
  `E (m + 32) X` is `E m X` with the word inserted after n cells;
- the two runs reach `E 34 blank` (the list [16], step 284 from A) and `E 66 blank` (the list [32], step 1,241 from
  C), by `decide`;
- **`halt_together`:** if `RoundGood m X` holds at every left-end event `E m X` of the start-A run, the two machines
  halt from blank tape together. `RoundGood m X` says that one round from `E m X`, with the word anywhere inside the
  alternating run, never reaches a bad moment, or reaches the next left-end event with the word inside its alternating
  run again.

All seven compile in the kernel with no `sorry` (Lean 4.34.0); the axioms are `propext`, `Classical.choice` and
`Quot.sound`.

**The condition.** `RoundGood` fails when a round uses up the first block of the start-A run: then the head of that
run reaches the place of the word in a state that does not cross it, and the start-C run, with 16 more, goes on
differently. On 3,000 random block lists (first block 0 to 30, up to five more blocks of 1 to 120;
`period.c`-style runs of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- from `E l` and from `E l` with the first block 16
longer, to the next left-end event) the two rounds ended differently in 496 cases. In 307 of them the start-A first
block had run down to 3 or less, in 187 it had merged with the next block, and in the other two (first blocks 1 and 2)
the start-C round was still running at 10^8 steps. With a first block of 6 or more, only 18 of 2,379 rounds ended
differently. In the real runs:

| start A | start C | left-end events to 10^200 steps | F-events | lists agree |
|---|---|---|---|---|
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD--- | 505 | 278 | all |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE--- | 524 | 200 | all |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE--- | 520 | 292 | all |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA--- | 577 | 192 | all, but they part at event 983 (about 2.3·10^335 steps; see below) |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD--- | 566 | 240 | all |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE--- | 546 | 193 | all |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB--- | 58 (to 10^22 steps, `hybrid2.py`) | 21 | all |

(`py/start_twins_check.py`; both runs have the same numbers. From the 15th left-end event on, the first block of the
start-A run is at least 6 in the first, third and fifth pair, at least 10 in the second and at least 304 in the sixth;
in the fourth it is 4 from the seventh event on, and that pair parts later, see below.)

The coupling itself (`tools/c/inscheck.c`, the rules of `TM.tnext` exactly) holds cell by cell for 10^10 steps for all
seven pairs, and `gen_starttwins.py --check` checks `RoundGood` for every place of the word on the first three rounds.
Four more A/C pairs of the family have the same first rounds but part later, each time when the start-A run's first
block runs out:
1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC--- / 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA--- at the seventh left-end
event (step 90,636; the start-A list goes [12, 16, 44] → [3, 116, 50, 176]),
1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE--- / 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC--- at event 23 (step
1.1·10^11; [4, 8, 4078, ...] → [4042, 121952, ...], the first block merges), and
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB--- / 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE--- and
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD--- / 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB--- at event 168 (step
2.1·10^69; [4, 18, 10822, ...] → [3, 10728, ...]). For these the condition is false and `StartTwin.lean` is not
generated.

**Deeper (6 December 2026): the condition is global, and one pair parts.** At the left-end events the start-A
run's first block is even and stays fixed while the rest of the list counts down (block i loses 18·5^(i-2) per
event). It changes only when block 2 runs out before block 3 (8 → 6 at event 13 of
1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---), or when such a run-out merges it with the blocks behind it (6 → 758 at
event 32 of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---). Block 2 runs out first when its drift b3 − 5·b2 is positive;
drifts and the residue of b2 mod 18 change only at merges, where they are made from deeper blocks. Whether a run-out
of block 2 keeps the pair together depends on the first block b1 and on the value r (2 to 18) that block 2 has at the
start of the round in which it runs out, i.e. on b2 mod 18. Started by hand from a real list with only b1 and r
changed (`f05-roundgood/resid.py` and `residues.txt` in the project files; one tail, three rounds):

| b1 | r that part the pair (the six tables tried; not 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---) |
|---|---|
| 4 | 6, 8, 12, 14, 18 |
| 6 | 8, 12, 14 for 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---, 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---, 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---, 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---; 8, 14 for 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA--- and 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB--- |
| 8 | 12 for 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- and 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---; none for the others |
| 10 to 14 | none |

So `RoundGood` at every event says that block 2 never runs out with (b1, b2 mod 18) in this small set: a statement
about the residues and drift signs made at merges, of the same Collatz-like kind as the halting condition itself
(compare the danger sets of `py/f05_danger.py`), and not something a local invariant on one round can give. It can
fail: in the random-drift picture block 2 runs out again and again, and with b1 at 4 or 6 a bad residue comes up
sooner or later. Comparing the block lists of both runs at every left-end event with `py/fast.py` (`f05-roundgood/cmp.py` in the project files):

| start A | start C | left-end events compared | result |
|---|---|---|---|
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD--- | 1,513 (10^600 steps) | agree; first block 6 |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE--- | 1,570 (10^600 steps) | agree; first block 9,074 or more after event 22 |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE--- | 1,499 (10^600 steps) | agree; first block 758 after event 32 |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA--- | 1,064 (10^360 steps) | **part at event 983** |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA--- | 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD--- | 1,748 (10^600 steps), then on to event 2,939 (10^990) | agree; first block 4 from event 1,386, 73,256,598 from event 2,913 |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE--- | 1,657 (10^600 steps) | agree |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD--- | 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB--- | (hybrid2, slow) | agree to 10^22 as before |

The parting: in 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- the first block is 4 from event 7 on. At event 983
(start-A step about 2.28·10^335) the list is [4, 8, 223624, 2351242, ...]; block 2 runs out during that round and
the next list is [223588, 2351026, 202007938, ...], while the start-C run goes from [20, 8, 223624, 2351242, ...] to
[16, 223572, 2350954, 202007578, ...]. From there the two runs differ, so `RoundGood` is false at that event and
1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- and 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA--- are **two separate
questions**. `halt_together` stays a true theorem; its condition just does not hold. (Block 2 ran out at r = 8 with
b1 = 4, a bad pair in the table above; `py/hybrid.py` run from the list at event 983 gives the same two next lists.)

The 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA--- pair came close: its first block dropped from 6 to 4 at event
1,386 (about 10^474 steps), and block 2 ran out again in the round from event 2,912 (about 10^983 steps), this time
with r = 4, which is safe: the first blocks merge with block 3 and become 73,256,598 and 73,256,614, still 16 apart, and the lists
agree afterwards (the start-A run computed separately to event 2,821, then both runs on past the run-out from the
shared list of event 2,898; `f05-roundgood/fwd2.py`; event numbers count the first left-end event as 1). With a
first block of 73 million that pair is safe for a very long time. The six pairs other than the 1LC--- one remain
conditional, and their condition is open in the sense above.

**The start-A runs alone to 10^1000 (6 December 2026).** A second, independent pass ran each of the six start-A
machines with the exact block-list map (`py/hybrid.py`, through the resumable driver `py/firstblock.py`) to the first
left-end event at or after 10^1000 steps, logging the first block and every round in which block 2 runs out
(`data/firstblock_1e1000.json` in the 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- folder, `py/firstblock_summary.py`).
None halts, and every F-event reads 0 in one of the two proved contexts (953 to 1,583 F-events per machine). Block 2
runs out with a first block of 8 or less only at the events already listed above (counting the first event as 1):

| start A | events to 10^1000 | first block (from event 15) | run-outs of block 2 with b1 ≤ 8 after event 15 |
|---|---|---|---|
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- | 2,557 | 6 throughout | none |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB--- | 2,623 | 9,078, then 9,074 from event 387 (10^141) | none |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- | 2,503 | 6, then 758 from event 33 | event 32 (b1 = 6, b2 = 4, merges) |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- | 2,872 | 4, then 223,588 from event 984 | event 983 (b1 = 4, b2 = 8: the parting) |
| 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA--- | 2,973 | 6, 4 from event 1,386, 73,256,598 from event 2,913 | events 1,385 (b1 = 6, b2 = 18) and 2,912 (b1 = 4, b2 = 4) |
| 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB--- | 2,782 | 310, 306 from event 41, 304 from event 163 | none |

The two passes agree on every event named here (the event numbers, the lists at the parting, the 73,256,598). So to
10^1000 the margin is: two pairs (0RA---, 1RA---) spend long stretches at a first block of 6 or 4, and in 10^1000
steps block 2 ran out at such a small first block only four times in all six runs; the next one decides, by the
residue table above.

**How the first block moves (7 December 2026).** The first block of a start-A run changes only in a round in which
block 2 runs out, and what it does then depends only on r, the value of block 2 at the start of that round (b2 mod 18,
from 2 to 18), not on the first block itself (for even b1 of 8 or more) nor on the deeper blocks. Started by hand
from real lists with b1 and r changed (`f05-roundgood/b1law.py`, `b1law.txt`, `b1law2.txt` in the project files; two
different tails, four to six tables):

| r | new first block |
|---|---|
| 2 | b1 + 2 |
| 4, 10, 16 | the first block merges with block 3: b3 − 22, b3 − 52, b3 − 82 (the old b1 is forgotten) |
| 6, 18 | b1 − 2 |
| 8, 14 | b1 − 4 |
| 12 | b1 − 4 (0RA---, 0RB---, 1LC---), b1 − 2 (1RA---, 0LE1LF..1LB---); irregular for 1LB--- |

At b1 = 6 and b1 = 4 the steps that would go below 4 are exactly the partings of the residue table above. So the
first block is a walk that moves down by 2 or 4, rarely up by 2, and is reset to a huge value about one time in three
(1RA--- at event 2,912, 1LB--- at event 32, 1LC--- right after its parting). That is the whole dependence on the
merge history: `RoundGood` fails if and only if the walk reaches the bottom before a reset, and the walk only moves
when block 2 runs out, which needs a positive drift b3 − 5·b2 made at a merge. If the residues r were uniform, the
chance of ever parting would be about 0.51 from b1 = 6, 0.27 from 10, 0.06 from 20, 6·10^-4 from 50 and 3·10^-7 from
100, and about 10^-20 or less for the first blocks 304, 758, 9,074 and 73,256,598 that four of the pairs now have.
So 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- (first block 6, no block-2 run-out since event 14) is the one pair
with a real chance of parting; for the other five it is negligible but not excluded. The parted 1LC--- pair does not
come back together under a shifted relation either: after the parting the start-C run keeps the 16 as a block of
its own, so its later blocks sit one counter level deeper and count down five times faster than the start-A run's
(400 more events, `f05-roundgood/pA.log`, `pC.log`). A proof would need either the
F05 drift invariant itself (no positive drift at the wrong moment) or this law in Lean plus a bound on how often
block 2 can run out; neither is local to one round.

**The 0LD--- pair checked far, and why the condition stays open (9 December 2026).** The pair
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD--- / 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB--- had only been compared to
10^22: past that the simulator spent ~10^10 iterations of one bounce loop inside an unclean visit (next to a long
`(0010)^n` run left by the F0 = 0LD gadget), one iteration at a time. `py/accel.py` jumps over such loops exactly:
at two moments with the same signature (state, every run's word, its length clamped at 256 and its parity), with no
nested visit or F-event in between, one iteration is an affine map on the run lengths; three equal difference
vectors make the difference a fixed vector of that map, so later iterations repeat it while every shrinking length
stays at least 512 and the head stays off the visit's left exit. It gives the same left-end events and F-events as
the plain simulator (0LD--- to 10^22 with jumps firing; 0RA---, 1RA---, 0LD--- start C to 10^60) and reproduces the
residue table above for 0RA---; 10^22 takes 0.9 s instead of 62 s. With it (`py/start_twins_accel.py`, then two
longrun jobs logging a hash of every list) the two block lists agree at all **1,490 left-end events to 10^545**.
Its first block went from 10 to 6 at event 238 (a block-2 run-out with b2 = 8), and for this table a run-out at
first block 6 parts the pair when b2 mod 18 is 8 or 14 (4: 6, 8, 12, 14, 18; 8 or more: none). So, with
1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- (first block 6, run on from 10^1000 to 10^1077 with no block-2 run-out),
it is one of the two pairs with a real chance of parting.

No pair of the six is proved. `RoundGood` at every event is the statement that the first-block walk never reaches
the bottom before a reset; its steps are set by b2 mod 18 and by the signs of the drifts b3 − 5·b2 when block 2
runs out, and both are made at merges from the deep blocks, the same data that decides whether the start-A
machine halts. Bad residues do occur in the real runs (the 1LC--- parting, the 1RA--- near miss), so no invariant
of the list map rules them out, and a proof would need control of the whole orbit: at least as much as a
non-halting proof of the start-A machine. No busycoq port is prepared for the same reason.

**What it means.** Like the ten twins above, these are conditional: `Halts X ↔ Halts Y` is proved under a condition on
one run that is itself open. But the condition says only that the start-A run's first block never runs out during a
round, a fact any non-halting proof along the F05 plan has to establish anyway. Two of the pairs join twin classes
of the previous section: 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB--- links the twins 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---
and 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE--- into one class of four (with 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---),
and 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE--- joins the twins 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- /
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---. Together the twins and start twins put **29 machines into 13 questions**
(31 into 14 before the 1LC--- pair was found to part on 6 December 2026).

**A thirtieth machine (27 December 2026).** 1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF has another table, but Lean proves that it halts
if and only if the table of 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---, started in C, does (`two-starts/lean/WallsA.lean`). So it is a start twin
of 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- too: `halt_together` in `two-starts/lean/WallsATwin.lean` (kernel), under the same condition.
The block lists agree, first block 16 longer, at every left-end event from the 4th to the 2,500th (about 10^904 steps,
`fastdeep.py`), and the first block stays at 10 or more. It joins the class of 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---,
1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB--- and 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---: **30 machines in 13 questions**.
1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA--- runs the same table from state E in this frame; its lists differ, so it stays apart.

```sh
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_starttwins.py --check    # start relation, first rounds
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/gen_starttwins.py --records  # writes lean/StartTwin.lean and records
python3 holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py/start_twins_check.py 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---
gcc -O2 -o inscheck tools/c/inscheck.c && NOEXC=1 ./inscheck 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- A 284 C 1241 r 1 10101010101010101010101010101010 10000000000
. /etc/profile.d/lean.sh && holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/check.sh
```

## Shift-overflow pair proved in Coq (9 December 2026)

`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` and `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` (family G12, 1a and 1b) differ only in F0, and their runs differ at 12 of the first 10^7 steps
(one cell, then re-sync). They halt together. Both follow one closed shift-overflow counter model whose step `f` does
not depend on the machine; a halt needs the model orbit from `cfgL 2 0 5` to reach a corner `cfgL L 0 (2^L)`, and every
corner halts in both machines. Coq proves `SOC23Pair.eqv : halts tm_a c0 <-> halts tm_b c0` on busycoq's own
definitions, in one self-contained file
[`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/coq/Eqv_SOC23Pair.v`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/coq/Eqv_SOC23Pair.v) (Coq 8.20.1, busycoq BB6 33209bc, 28 s, closed, coqchk clean),
staged as [fractal-geometry-explorer/busycoq PR 6](https://github.com/fractal-geometry-explorer/busycoq/pull/6) for
submission upstream. Lean proves the same independently on DeepMind's library (`halts_iff_pair`,
`tools/deepmind/segmented/pair-1RB1LA/`). DeepMind's segmented reductions of the two machines (cryptids PRs 71 and 72)
prove closure for each machine, not the equivalence.

## The 1010-sea mirror pair under GoodPair (9 December 2026)

**Result: `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` and `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` (G05) halt together if `GoodPair` holds (Lean, kernel), and `GoodPair` holds for the
first 10^11 steps (C).** The second is the first table mirrored and started in state F; after its first step it is
the first machine's blank start with one 1 inserted right of the head. `halt_together` is in
[`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/lean/Insert_1RB0RA1LC0RA0.lean`](1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/lean/Insert_1RB0RA1LC0RA0.lean) (written by `insert_pair.py X Y X 0 1`).
`inscheck` follows the inserted 1 for 10^11 steps: 84 crossings (B-runs to the right end, each undone by the C-fill
that follows) and 74 slides along the last block.

The brainstorm of 9 December hoped for an unconditional tie. It is not available locally. For a last block of at
least 3 cells every arrival of the head at the right end keeps the twin's block one longer (`py/lastblock.py` in the
first folder), but in the run B reaches the separator of a last block of 2 and then 1 cells, at steps 46,929 and
46,939 and again at 2,160,641 and 2,160,651, and there the runs rejoin only because of the wall cells left of the
block. With the rest of the tape free (`tools/py/shield.py ... R 12..40 9e6 3000`) the end part grows past 3,000
contents with over 1,200 halting visits. So, as for the F01 and F08 pairs, `GoodPair` needs a description of what the
particle counter delivers to the wall, the same description the halting question needs. The wall trips to 10^11 steps
(three clusters, each started by a right-walking particle that crosses the sea to the wall) are in the first
machine's README.

## The Long45 / Long63 pair (13 December 2026)

`1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` halts from blank tape exactly when `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` does. busycoq's maintainer proved it in [`verify/Eqv_Long45.v`](https://github.com/ccz181078/busycoq/blob/1db1e73/verify/Eqv_Long45.v) (BB6 1db1e73): both machines (the second mirrored) run one common stack machine whose frames are complementary, 0 followed by n+1 ones in one and 1 followed by n+1 zeros in the other, with the right side shared. Compiled here with Coq 8.20.1 (7 s, closed under the global context, coqchk OK). Neither machine is decided.

## The stage pair (24 December 2026)

`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` halts from blank tape exactly when `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` does, provided that the first never reads a 1 in state D with three 0s on its left. Lean kernel, [`stage-pair`](stage-pair/README.md) (`StagePair.halts_iff_of_not_exit`). The tables differ in most entries, but the runs keep meeting: a joint machine with 31 rules runs both on a tape with four symbols, and a closed tape language with 1,160 windows leaves it only two places to stop, the common halt and the shape in the condition. The shape did not occur in 3·10^9 steps. Excluding it is open, so this is a conditional tie, and neither machine is decided.

## Count

Of the 552 holdouts then open, none are newly proved equivalent here. The one-way implication
`1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---` ⇒ `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---` was already known, and
both machines are claimed halting upstream. **The 552 remained 552 distinct open questions.** Ten F05 twin pairs and six F05
start-twin pairs (above; a seventh parts), and the G05 1010-sea mirror pair (above), now share questions under proved conditions: 31 machines in 14 classes, so
for planning purposes they count as 14 questions, not 31. The relations in `related.json`
still say which questions are likely to have the same answer and should be attacked together, but none of them is a
proved equivalence.

## Reproducing

```sh
python3 tools/py/syncpair.py find X Y out.json --window 4     # or --sat; prints CLOSED or OPEN with the failing context
python3 tools/py/syncpair.py lean out.json Namespace > P.lean # a closed certificate as a Lean proof
python3 tools/py/syncpair.py resync X Y 3e5                   # the combined run and its breaks
python3 holdouts/1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD/py/partner.py lag 40000   # the mirror pair, pass by pass
gcc -O2 -o cfghash tools/c/cfghash.c && ./cfghash X 300000000 4096
gcc -O2 -o engine holdouts/1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE/c/engine.c && ./engine 1e10 20
python3 holdouts/1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE/py/shield.py 30 3e7 3000
python3 tools/py/shield.py 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- L 260 2e7 3000
gcc -O2 -o items_pair holdouts/1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---/c/items_pair.c && ./items_pair 1e11
python3 holdouts/1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE/py/partner.py check 14
```

## Two token counters, linked up to one condition (25 December 2026)

`1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` and `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` share a table (up to renaming) and, after fewer
than 200 steps, a tape up to two extra 1s at the right end. They halt together unless some arrival at the right end is bad
(`halts_iff_of_never_bad`, kernel only, in the first machine's `lean/Link.lean`). The first 26 arrivals are good (`native_decide`; 14 by
the kernel). For other left words bad arrivals exist and the runs part, so this is not yet an equivalence; see the first
machine's README, "The link". Later the same day: both follow one explicit map
from epoch to epoch, and neither halts if it can always be applied (`epoch_sound`, `never_halts`, `lean/Reset.lean`; 40 epochs checked).

## One wall counter, two starts (25 December 2026)

`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` is, up to renaming states, the table of
`1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` started in state E instead of A. The tables differ in one move, which
costs the second machine two extra steps before both have the same tape and state (Lean, kernel: `halts_iff_blank`,
`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/lean/Twin.lean`). The two runs have no sample tape in common in their first
450,000 sweeps, so this is a shared set of rules and not a tie: the count of open questions stays the same.

## Tables that differ but follow the same rules (25 December 2026)

A screen of all pairs of the 608 holdouts, under every renaming and mirror, found 25 pairs whose tables differ in one or two moves while the machines
still follow the same rules, from different starts. None had an exception in 10^8 steps, and six pairs are proved in Lean, four of them new. The runs of a
pair did not meet in 5·10^8 steps, so no two open questions become one. No open machine is paired with a decided one. The
list and the proofs are in [`two-starts`](two-starts/README.md).

## Two tables in step: three pairs of open machines (27 December 2026)

All 448 machines that were open on 27 December were screened for pairs whose tapes at the ends of the tape are equal,
or differ by one inserted word, at any time in the run (tapes of 300 to 430 cells, 164 machines gave none of that
length). Most of the hits are pairs recorded above. Six machines, in three pairs, were not listed here. They have only two tables between
them, W (`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`, `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`, `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`) and H (`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`, `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`, `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`), each started in three states, and
the starts go in pairs: `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` with `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`; `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` with `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`; `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` with `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`.

**What is proved** ([`StepPairs.lean`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/StepPairs.lean), no hypothesis). In all three pairs the two runs
come again and again to a position where the tapes are the same except for one extra cell next to a head. There are 11
kinds of position, and from each the next is a few steps away, whatever stands farther out, unless the cells next to
the heads show one of three events:

| event | table W | table H | what follows |
|---|---|---|---|
| 0 | C on `0 1` | C on `0 0 1` | W halts within two steps |
| 1 | C on `1 0` | C on `0 1 0` | H halts within three steps |
| 2 | C on `1 1 1` | C on `0 1 1 1` | both go on and can part |

(States of W as in `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`, states of H as in `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`.) So in each pair either neither machine halts, or the two are
in step until an event comes up (`PairI.in_step`, `PairJ.in_step`, `PairK.in_step`). The events can be read off table H
alone: if every 0 that its state C reads starts `000` or `0110`, neither machine of the pair halts (`neither_halts`).

**The events are real, in all three pairs.** A stricter copy of table H halts as soon as an event comes up
([`CalmMachine.lean`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmMachine.lean)). Every rule of the two proved macro engines of table H
([`Engine.lean`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Engine.lean), [`Fast.lean`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Fast.lean)) holds for the copy with the same proof, so no rule can hide an event, and while the
copy runs, table H runs, and table W runs for a third as many steps ([`CalmPair.lean`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmPair.lean)). The copy halts in all three runs, each
time at event 2 (computation):

| pair (W / H) | event 2 after | tape there | W does not halt before | H does not halt before |
|---|---|---|---|---|
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` / `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | 2,174,898 rules | about 2^241 cells | 10^601 steps | 10^588 steps |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` / `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` | 74,886,931 rules | about 2^1400 cells | 10^1102 steps | 10^1131 steps |
| `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` / `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | 13,475,309 rules | about 2^602 cells | 10^621 steps | 10^647 steps |

The bounds are Lean theorems by `native_decide` (`FastLong.lean` for H, `PartnerLong.lean` for W; `CalmLong.lean` has the runs up to the event). For the second pair Lean's kernel alone gives 2^25 and 2^27 steps (`CalmRun.lean`). The second pair takes longest to reach its event: 11,000,000
moves of the older engine (2^874 cells) do not get there. A different program had
met the same place before: busycoq PR 93's engine sees the configuration where its own machine halts at a tape of about 2^1400 cells
(README of `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`).

The events look alike: ones to the left of the head and `0111 01` from the head on. A direct run of 1.2·10<sup>10</sup> steps
sees none of this. So the hope of ruling out the events is gone for all three pairs, and from the event on the two
machines of a pair can part. On 24 made-up tapes of the same shape the two tables did not come back to a near-equal
position within 2·10<sup>6</sup> steps.

**Table W past an event.** At event 2 table W is in C on 1<sup>u+3</sup> 0. It walks over these ones and is then in F on the 0 with `0 0` to the
left, which is again one of the 11 positions, for a *new* tape of table H. So the stopped copy of table H, given that new tape at each event 2,
follows table W for as long as event 0 (where W halts) or event 1 does not come. [`Partner.lean`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Partner.lean) proves this for every tape, and the fast engine of table H thus
serves table W too. In the first 100,000,000 rules the event comes up 3 times for the first pair's W, once for the second's and 6 times
for the third's (counts from a run). Put another way, table W is table H with one repair: where table H can part from it, it starts again from the repaired tape.

**What this is not.** This is not one halting question. Started at event 0 on made-up tapes, H halted within 4,000
steps in 675 of 1,200 cases; started at event 1, W halted in 533 of 1,200; from event 2, one halted without the other
in 608. Nor does a small closed set of tapes keep the events out: lists of the cells near the head do not (9 cells on both
sides, or 12 on one side and 5 on the other), and two automata of up to 6 states each for the two halves of the tape do
not exist for any of the three starts (SAT; the computation above says that there is none of any size).

One more hit was not followed: `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` with
`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` (tapes that differ by one inserted word).
