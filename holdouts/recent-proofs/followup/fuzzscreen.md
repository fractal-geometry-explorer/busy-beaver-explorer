# Random structured tapes as a screen for candidate invariants (4 December 2026)

Item 6 of `notes/next-30-20261204.md`. The mod-3 lattice of the defect-sea machine
`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` was found by running it on random tapes: defects anywhere halted in
most trials, defects on one lattice of period 3 never did. This note does the same for every open machine. A family
of tapes that never halts while a matched family does names a candidate invariant. It is a screen, not a decider:
nothing here is a proof.

**Result.** 16 open machines show a confirmed residue lattice (defects on a lattice mod Q never halt, the same
defects with the same spacing at arbitrary residues do). Two of them are the defect-sea pair, found blind. The other
14 are new candidates, listed below. Other signals (minimum gap between defects, block-language and Markov
resamples) are common and also show up on halting machines, so they rank weakly.

## Tool

`tools/c/fuzzscreen.c MACHINE [TRIALS] [SEED] [W]`, with the drivers in `tools/py/fuzzscreen/`.

1. Run from blank until the visited tape is W cells wide (or 2·10^8 steps). That tape, with its head and state, is
   the template.
2. The bulk is the tape left and right of the head, keeping 10 cells at each end and around the head. Each side is
   cut into blocks of a period p ≤ 8, aligned from the outer end; p is the smallest period whose most frequent block
   (the sea) is within 3% of the best. Other blocks are defects.
3. Families, each run N = 30·W² steps (between 2·10^6 and 3·10^7), counting halts:

| family | bulk |
|---|---|
| `real` | the template (control) |
| `flip1`, `flip3` | one or three random cells flipped |
| `unif` | uniform random bits |
| `iid`, `markov` | blocks redrawn i.i.d., or by the first-order Markov chain, from the bulk's own blocks |
| `latQ` (Q = 1..6) | sea, with defects (types drawn from the bulk's own) only at block indices ≡ r mod Q, each lattice point a defect with probability uniform in [0.1, 0.6] |
| `ctlQ` (confirm stage only) | sea, with defects at least Q blocks apart and the same mean gap as `latQ`, at any residue |

Confirmed signals (`tools/py/fuzzscreen/score.py`), with 200 trials at W = 650:

- **lattice Q**: `latQ` 0 halts, `ctlQ` at least 10%, `lat1` at least 10%. The residue is what matters.
- **mingap Q**: `latQ` and `ctlQ` both 0 halts. Only the spacing matters ("no two defects within Q blocks").
- **iid / markov**: that resample 0 halts while `unif` halts at least 30%.

## A pitfall found on the way

The first pass (50 trials at W = 500) flagged 168 of the 498 open machines with a "lattice" zero. Most were not
congruences: `latQ` for Q ≥ 2 also forbids adjacent defects, and for many machines it is two defects side by side
that halt. A first control (defects anywhere at density divided by Q) confirmed lattices on 17 of 44 benchmark
machines, all with the same pattern of zeros at Q = 2, 3, 5. The control now matches the spacing (gaps of at least
Q, any residue). With it, the defect-sea machine still shows `lat3` 0/100 against `ctl3` 26/100.

## Calibration on the benchmark (`benchmark/`, 127 decided holdouts)

Run before reading the open results. Confirmed signals by verdict (`fuzzscreen-benchmark.tsv`):

| | machines | any confirmed signal | residue lattice |
|---|---|---|---|
| never halts | 76 | 19 (N2: 14, N4: 3, N1: 1, N5: 1) | 0 |
| halts | 51 | 5 (H1: 4, H2: 1) | 2 (both H1, lat2) |

So a signal is about 2.5 times more frequent on non-halting machines, but it is not evidence of non-halting: a
halting machine can keep a lattice in the bulk and halt at an end or after a phase change the template never
reaches. No decided non-halting machine in the benchmark shows a residue lattice; the class (a defect-sea N2 proof)
has no decided member yet. Its first members would be the defect-sea pair.

## Open machines (`fuzzscreen-sweep.tsv`, `fuzzscreen-confirm.tsv`)

The 498 machines of the 515 list not marked decided here were screened; 259 had a raw signal and went to the confirm stage;
134 kept one: 71 mingap, 56 markov, 32 iid, 16 lattice (a machine can have several).

### Residue lattices

| machine | sides (p : sea) | lattice | `latQ` | `ctlQ` | `lat1` |
|---|---|---|---|---|---|
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | 2:10 / 2:10 | mod 3 | 0/200 | 28% | 44% |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | 2:01 / 2:01 | mod 3 | 0/200 | 22% | 44% |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | 1:1 / 8:10010100 | mod 2 | 0/200 | 28% | 42% |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | 1:1 / 8:10010100 | mod 2 | 0/200 | 22% | 32% |
| `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | 1:1 / 6:101110 | mod 2 | 0/200 | 38% | 28% |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | 1:1 / 6:101111 | mod 2 | 0/200 | 12% | 23% |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` | 1:1 / 6:110101 | mod 2 | 0/200 | 32% | 56% |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | 1:1 / 6:101011 | mod 2 | 0/200 | 26% | 68% |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | 6:101011 / 1:1 | mod 2 | 0/200 | 22% | 56% |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | 2:10 / 1:1 | mod 2 | 0/200 | 32% | 34% |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | 2:10 / 1:1 | mod 2 | 0/200 | 50% | 50% |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | 2:10 / 1:1 | mod 2 | 0/200 | 15% | 14% |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 1:1 / 1:1 | mod 2 | 0/200 | 15% | 99% |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF` | 1:1 / 1:0 | mod 2 | 0/200 | 12% | 28% |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | 1:1 / 1:0 | mod 2 | 0/200 | 10% | 70% |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` | 1:1 / 1:1 | mod 6 | 0/200 | 12% | 97% |

Groups worth taking together: the three `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA…` siblings (sea `10` on the left); the four
machines with a period-6 sea on one side (`1RB0RB_…`, `1RB0LE_0RC0RA_…`, `1RB1RD_1LC0LC_1RD1LB_…`); the two with
the period-8 sea `10010100` (`1RB---_0RC1RA_…`, `1RB0LD_0RC1RA_…`). The lattice is applied to both sides at once,
so the next step for each is to find which side carries it (rerun with one side templated), then check the real
run's defect gaps against it (the `gapdiv` field of the raw output) as was done for the defect sea, and then write
the sweep's transducer, as in `closedsets/defectsea/NOTES.md`.

### Caveats

- 200 trials of up to 3·10^7 steps: a family that halts rarely, or only late, reads as 0.
- One template per machine, at width 500 (650 in the confirm stage). Machines whose tape grows logarithmically
  (counters) reach small widths and give little to randomize; they appear as `tiny` or with no signal.
- The template's ends are kept as they are, so a signal says nothing about the end zones, which is where the
  defect-sea machine's remaining difficulty lies.

## Files

- `fuzzscreen-sweep.tsv`: raw stage, 498 machines, halts per family, raw signals.
- `fuzzscreen-confirm.tsv`: confirm stage, 259 machines, with the `ctlQ` controls and the confirmed signals.
- `fuzzscreen-benchmark.tsv`: confirm stage on the 50 benchmark machines with raw signals.
- Full JSON outputs: project folder `fuzz-screen/` (raw stage `W500/`, `bench-W500/`, `bench-confirm2/`) and the
  longrun jobs `fuzz-screen-confirm-0..3`.

## Follow-up (4 December, afternoon): which side, and one closed-set attempt

**Which side carries the lattice.** `fuzzscreen` now takes `SIDES=1` or `SIDES=2` (randomize the left or the right bulk
only). For 12 of the 14 new candidates, the lattice is on one side made of single 0s between runs of 1s of odd length
(read with period 1: every gap between 0s is even, in 100% of the template's gaps), that is, aligned pairs `10`/`11`.
Randomizing the other side gives no halt at all, lattice or not. Every off-lattice halt in the confirm stage is in
the bulk (`mid`), not at the kept ends.

**What is already known.** For 11 of the 14 the machine's own page already places the halt at an end zone or at a
far-end contact (the three `1RB1RC_1LC0RE_…` siblings, the three `1RB0RB_…`, `1RB1RD_1LC0LC_1RD1LB_…`,
`1RB0LE_0RC0RA_…`, `1RB0LD_0RC1RA_…`, `1RB---_0RC1RA_…`, `1RB1RF_1LC1RE_…`). There the lattice is the known block
structure of the bulk, and proving it would not touch the open part. The candidate where the bulk itself is the open
part is `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`, whose page says the odd blocks of its right half are "rewritten
every round trip, without visible order", and that the halt needs `B>0 1` somewhere in them.

**An exact candidate invariant for `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`.** Sampled 1,800 times over
2·10^9 steps (`c/oddruns_sample.c` in its folder), every maximal run of equal cells (0s or 1s) has odd length,
except the left block `1^n`, runs within 8 cells of the head, and runs within 30 cells of the right end: 16,437,778
runs, no exception. With the head window at 0 cells there are 169 exceptions in 10^8 steps, all next to the head.
So the garden is odd runs of 1s separated by odd runs of 0s, at all times, not only at left turns; the sweeps
change it only near the head.

**Closed-set search: does not close yet.** `tools/c/oddruns_ctl.cpp MACHINE K M [MAXCFG] [ZONEWORDS] [T]`: an exact
window of 2K+1 cells, and on each side a DFA that accepts the blank tape followed by runs of odd length (the run at
the window boundary is free); on the right, the last cells before the blank are either any word of up to M cells
or exactly one of a list of observed end words (`c/rightend_words.c`). It can start from the real configuration
after T steps. A halt reachable in the abstraction or an even run pushed out of the window means the set is not
closed; otherwise it prints `result NONHALT`. Results for this machine:

| right end | K | start | outcome |
|---|---|---|---|
| any word of up to 10 or 30 cells | 4-8 | blank | halt reachable (the free end zone builds a `B>0 1`) |
| observed end words, 10-14 cells | 6-10 | blank | even run pushed out within 124 configurations: the early tape is too short for the end-word list |
| observed end words, 10-14 cells | 6-11 | step 10^6 | halt reachable (up to 1.5 million configurations) |

Every halting path ends at the right end: the window holds the right-end words (which do contain even runs, such as
`1001`) next to a long run of 1s, a pairing the fixed-length word list does not exclude. So the bulk part of the
language looks right, and the right end has to be modelled better: the end words together with what is next to
them, or the end's own rebuild rule. That is the next step for this machine. No verdict changes.

## Second follow-up (4 December, evening): the right end of `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`

**The end does not have a finite list of words.** Distinct right-end words (last L cells before the blank, head far
away; `c/rightend_words.c`): L = 14: 87, 97, 102 after 5·10^7, 2·10^8, 8·10^8 steps; L = 30: 1,243 and 1,966 after
5·10^7 and 2·10^8. The end zone carries garden content that keeps changing, so a fixed-length list cannot close.

**What the end looks like** (`c/endtail.c`, 15 million samples): the shortest tail beyond which all runs are odd
is up to about 40 cells. In it the 0s are still single (with rare exceptions `00`), but they fall into a few
stretches shifted by one cell against each other, so some 1-runs are even (typical tails, as run lengths from left to
right with a = 1s and b = 0s: `a2`; `a2 b1 a2`; `a6 b1 a1`; `a10 b1 a1 b1 a1 b1 a6 b1 a2`).

**A second exact fact: right of the head every 0 is single.** Sampled in every state (`c/zeroruns_by_side.c`,
10^8 steps, more than 8 million 0-runs right of the head, away from the head by 8 cells and from the ends): no 0-run
of length 2 or more. Left of the head about half of the 0-runs are long (odd lengths 3, 5, ...: the F sweep erases
the 1s of `(01)^n`). So the language depends on the side: right of the head, odd runs of 1s between single 0s; left
of it, odd runs of both symbols.

**Closed-set searches, none closes** (all from the real configuration after 10^6 steps unless said):

| language | outcome |
|---|---|
| odd runs on both sides, right end any word of up to 20-60 cells with single 0s (`oddruns_ctl … nd`) | halt reachable |
| the same, plus single 0s everywhere right of the window (`RSINGLE=1`) | halt reachable: an F sweep erases a stretch `(01)^n` taken from the end zone, then `B>0 1` |
| learned k-grams (k = 6, 8, 10) plus odd runs, right end zone of 30 cells (`tools/c/kgram_parity_ctl.cpp`) | the set leaves its own language within 0.5 to 6 million abstract configurations |

So the bulk is understood (odd runs; single 0s on the right) and every failure comes from the right end, where the
sweeps turn and rebuild a stretch of up to about 40 cells. Closing it needs the end's own rule: what a turn at the
right end does to the tail, as a map on run-length words (a macro step), not more cells of window. No verdict
changes.

## Third follow-up (4 December, night): two tape forms, and where the abstraction loses

**The head is not a plain bouncer.** Most turns are zigzags of 10 to 40 cells inside the
garden; a visit to the right end takes 350 to 1,400 steps. Ahead of a head moving right the garden is in the form
seen above (odd 1-runs, single 0s: call it R-form); behind it the garden has odd runs of both symbols, with long
0-runs (L-form). A head moving left turns L-form back into R-form.

**Synthetic tapes say the R-form is the right invariant, ends included** (`c/synth_garden.c`; big block, a random
R-form garden of 400 cells, a tail, head at the left end in state D as at a real left turn, 5·10^6 steps):

| garden | tail | halts |
|---|---|---|
| odd 1-runs, single 0s | `(10)^m 1` with m up to 11 | 0 / 200 |
| odd 1-runs, single 0s | `11` | 0 / 200 |
| odd 1-runs, single 0s | `1^L`, L = 1..8 (even L included) | 0 / 200 |
| 1-runs of any length 1-8 | `11` | 8 / 200 |
| odd 1-runs, an occasional `00` | `11` | 14 / 200 |

So the tail at the right end does not need its own rule: random tails never lead to a halt when the garden is
R-form, and breaking R-form does. The earlier closed-set failures at the right end are a precision problem, not a
missing end rule.

**But L-form is narrower than "odd runs".** With the head at the boundary of a random L-form stretch (odd runs of both
symbols, up to 9) and a random R-form stretch (`c/synth_twoform.c`, head in state D, 3·10^6 steps), 6 of 1,200 trials halt (seeds 1, 3, 4, 5), all
late (4·10^5 to 6·10^5 steps) and at the right end after the tape has grown. So not every odd-run word can stand
behind a rightward head: L-form is the image of R-form under the rightward zigzags, a narrower language. That is
what the closed-set searches lose. When they pop cells from the left side they may produce any odd-run word.

**L-form, measured** (`c/lform_pairs.c`, 2·10^8 steps, about 36 million pairs left of the head): every 0-run
has odd length, and every 1-run after a 0-run has odd length **at least 3** (two exceptions, next to the head).
With that narrower left form the synthetic tapes still halt at the junction in 5 of 1,800 trials
(`c/synth_twoform2.c`, `ONE3=1`), but a garden entirely in L-form with the head in state D at its right end gives
0 of 1,200: the conversion of L-form back to R-form is safe, and what is left is how the two forms meet at the head.
`oddruns_ctl` with `LMIN3=1 RSINGLE=1 … nd` (left 1-runs at least 3, single 0s on the right) still reaches a halt for
K = 8 to 16: the path keeps a `000` a few cells right of the head, produced by an earlier zigzag inside the window,
and then erases a stretch `(10)^n` up to it.

**What would close it.** The rightward pass, as a map from R-form to L-form on run lengths: which L-form words occur.
With that image language on the left, and R-form on the right, the search above (`oddruns_ctl` with a third DFA)
is the natural next attempt (`oddruns_ctl` now takes windows up to 63 cells; K = 10 to 24 with `RSINGLE=1 … nd` still reach a halt, up to 39 million configurations). No verdict changes.

## Fourth follow-up (4 December, night): the back-and-forth moves, by hand

The table is A: `1RB 0RF`, B: `1RC 1RE`, C: `0LD ---`, D: `1LE 1LD`, E: `1RF 0RF`, F: `0RA 0LB`. Followed step by step:

- **Leftward pass (D).** D crosses 1s. At a 0 whose left neighbour is 1, it goes D, E, F, B, C, D and leaves every
  cell as it was: D crosses single 0s too. At the first `00` (reading leftwards) it writes `11` and turns: F starts
  right of them. So a 0-run of length L becomes L - 2, and its parity is kept.
- **Rightward pass (F).** F crosses a 1 whose left neighbour is 1 (F, B, E, F; nothing changes). At a 0, F goes to
  A on the next cell; A erases a 1 there and F goes on (this is "F erases the 1s of `(01)^n`"). F on a 1 whose left
  neighbour is 0 bounces: `0 1` becomes `1 0`, and D runs back left. So `F> 0 1^a` with a ≥ 2 becomes
  `0 1 0 1^(a-2)` and the head goes back left to the nearest `00`.
- **The halt.** C reads a 1 only after A reads 0 and B reads 0, with A entered from F reading 0: the halt is exactly
  `F> 0 0 0 1`. So a halt needs a `00` followed by a 1 to the right of the head.
- **Where a `00` right of the head comes from.** Zeros are written to the right of the head only by C (`0LD`) and
  by F (`0LB`). The F case is the bounce. It leaves a lasting `00` (then a 1) only if it bounces on a 1-run of
  **even** length (`0 11 0 1` becomes `0 1 0 0 1`). With odd 1-runs and single 0s right of the head (the R-form), a
  bounce cannot make one, and the D pass keeps it (it crosses only single 0s). This is why the R-form is the invariant
  and why even runs halt in the synthetic tapes.

**The closed-set search, corrected.** `oddruns_ctl` treated the run that straddles the end zone's inner boundary as
exempt, and that exemption also switched off the single-0 rule of `RSINGLE`. So a long run of 0s could be popped from
there, which is how every earlier abstract halt got its `000` right of the head. With that fixed (the single-0 rule
now holds in exempt runs too), `LMIN3=1 RSINGLE=1 … nd` reaches **no halt** for K = 8 to 16 and end zones of 2 to 40
cells. It stops instead because the language is broken: a 1-run of even length is pushed out of the window on the
right (end zones of 2 to 10 cells), or a 0-run of even length on the left (larger zones, where the abstraction
erases a `(10)^n` stretch that holds an even 1-run).

**What is left.** Real tapes do have even 1-runs right of the head, but only near the right end (end tails such as
`a10 b1 a1 b1 a1 b1 a6 b1 a2`, up to about 40 cells; see above). There, bounces on even runs make `00`s, and the D
passes turn them back into `11`s in a carry-like ripple, without reaching `F> 0001` in the real run. The proof
needs that end zone as an exact finite system (which even-run tails occur and how a visit of the head rewrites them),
in place of the free zone of `nd`. With the bulk now closed in the abstraction, that is the one remaining piece.
No verdict changes.

## Fifth follow-up (5 December): explicit side automata for `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`

**Tool.** `tools/c/dfa_ctl.cpp` is a closed-set search in which each side of the window is an explicit DFA, read from
the far end towards the head. The search starts from the real configuration at step T, a push into a dead state is a
violation, and a pop ranges over all predecessors. If the set closes, it writes the whole set as a certificate. The
side automata come from `holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/py/sidelangs.py`, which builds them
from the facts measured so far:

- **Right side:** blank, then one of the 36 stable end tails (`data/rightend_endings.txt`), then the R-form.
- **Left side:** blank, then the big block, then the L-form.
- **Exact run lengths:** every run is counted exactly up to M = 24 cells, and after that by parity only.
- **Block length:** the block is at least 24 cells long and even.
- **A coupled length counter (MC = 40):** each side counts its middle region (R-form or L-form), so a pop lowers one
  counter by exactly one while the push raises the other. This stops the abstraction from bringing the block and the
  end tail next to the head at the same time.
- **Measured end-zone words:** when the head works at the right end, the end tail lies partly left of the head and
  the right side leaves the R-form. These words were collected from 10⁹ steps of the real run (151 left words, 640
  right words; `c/endzone_*_words.c`, `data/endzone_*_words.txt`) and added as tries.

**What each refinement fixed.**

| Version | K | Result |
|---|---|---|
| R-form and L-form only | 6 to 12 | violations: the big block shrinks to a few cells (left end) and the end tail leaks left of the head (right end) |
| plus run counters and the block minimum | 6, 8 | the block is kept; the abstraction still brings the end tail next to the block |
| plus the coupled length counter | 6 to 10 | the block-to-tail leak is gone; what remains are violations at the right end |
| plus the measured end-zone words (with R-form allowed after them) | 6 | **abstract halt**: a stable-looking tail followed by free R-form lets an F pass end on `F> 0 0 1` |
| plus the words, nothing after them | 6 | violation: an F pass erases a long `(01)ⁿ` stretch next to end tail 30, then a D pass writes a `00` in front of that tail |

**Where it stands.** The bulk of the tape is now handled exactly. Every remaining failure happens when the head
reaches the right end after erasing a long `(01)ⁿ` stretch. Such stretches are real: right of the head there are up
to 19 consecutive 1-runs of length 1 in 5·10⁸ steps, and the number seems to grow. Next to the end tail they produce
tail shapes that the finite word lists do not cover. To close the proof, the end zone has to be modelled as a
rewriting system on (tail, length of the `(01)ⁿ` stretch in front of it) and not as a finite list. That is the next step.

`c/ctl_observe.cpp` replays the real run and reports which configurations on an abstract violation path ever occur.
It helps find where a model first goes wrong, but only roughly: harmless guesses made while popping also count as
"unseen". No verdict changes.

## Sixth follow-up (4 December, afternoon): parked

- **Per-tail caps.** For each tail, the number of 1-runs of length 1 right in front of it was capped at its measured maximum, plus up to 3 extra (`CAPS`, `CAPMARGIN` in `sidelangs.py`). The search then fails at K = 6 within about 2·10⁶ configurations. The abstraction builds the stretch by bounces next to the tail, and in the real run it keeps growing: 17 in front of `01111011` after 1.5·10⁹ steps.
- **An exact end tail inside the search.** Exact end tails were also tried directly in the search, with R-form starting at a listed junction. That version is unsound when the tail/R-form split is ambiguous, so it was dropped and not committed.
- **Near misses.** Over 10⁹ steps, F never reads `0` with `00` and then a `1` further right inside the tape (that would be the halt `F> 0001`). The pattern `F> 001` occurs 778 times, always within 21 cells of the right end.
- **Why it is parked.** The abstract failures build tails the real run has not shown, so a measured tail list cannot be closed. A proof needs a regular description of the tails together with the stretches in front of them.

No verdict changes.

## End zones (5 December): `endfuzz`, keeping the bulk and fuzzing the ends

Item 24 of `notes/leads-50-20261205`. The screen above kept the tape ends fixed, but for 11 of the 14 lattice machines
(and for the defect-sea pair) the open part is an end zone. `tools/c/endfuzz.c` keeps the bulk and replaces the outer
L = 10, 20, 40 or 60 cells of one end. It is a screen, not a decider: nothing here is a proof. No verdict changes.

**Method.** `endfuzz MACHINE [TRIALS] [SEED] [W] [TC]`; drivers `tools/py/fuzzscreen/endfuzz_*.py`.

1. Run from blank for TC steps, sampling the end words (the L + 6 cells inward from the outermost 1 of a side,
   whenever the head is far from that end) about every 1,000 steps.
2. One template per side: the tape just before the head's first deep visit to that end (within 3 cells of the
   visited extreme) after the width reaches W, or before the last deep visit if there is none after W. The head
   starts 100 cells from the end, moving outward, so the real run reaches the zone at once even on machines that
   touch an end only at rare events. (A first version with one bulk-centred template never reached the far end of
   half the machines within the trial.)
3. Families, each run up to 3·10^7 steps: `obs` (an observed end word, spliced where its 6 inner cells match the
   template, moving the end by at most 8 cells, smallest shift first), `obsu` (the same, distinct words uniformly),
   `mut1`/`mut3` (an observed word with 1 or 3 cells flipped), `mk` (a new word from the order-6 Markov chain of the
   observed words: every 7-cell window occurs in some observed end word), `mkp` (the same chain, also conditioned on
   the distance from the end), `unif` (random cells).

Runs: screen with 100 trials at W = 650 and TC = 10^9 (`endfuzz-screen.tsv`; its `mk` still filled unseen contexts at
random, and it has no `mkp`), confirm with 200 trials at W = 3000 and TC = 4·10^9 on every side that halted at all in
the screen (`endfuzz-confirm.tsv`). Raw JSON: project folder `endfuzz-20261205/`. About 1.5 core-hours in all.

**Result 1: observed end words do not halt in place.** In the confirm stage `obs` halts nowhere with the end left
where it was (column `obs0`). Every observed-word halt in either stage needs the end moved by 2 to 8 cells, which
changes the tape length, or comes from a far end that the machine touches only at rare events, where the template
comes from an early event and the words from later ones (the `1RB1RC_1LC0RE_…` siblings, right end; one zero-shift
case: `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`, L = 20, 28 of 49, template at width 206). So the end words seen in
the real run are not dangerous on their own; a halt needs a pairing of end and bulk that the run has not produced.

**Result 2: the position-aware 7-gram language of the end words never halts** (`mkp`, 0 halts in 200 trials) on every
regularly visited end, at L = 10 to 60, while one flipped cell halts in 5% to 50% of the trials:

| machine | end | `mut1` | `mk` | `mkp` | `unif` |
|---|---|---|---|---|---|
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | right | 37-48% | **0** | 0 | 74-100% |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | right | 30-33% | **0** | 0 | 38-100% |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | right | 4-11% | **0** (L ≤ 40) | 0 | 39-89% |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | right | 30-36% | **0** | 0 | 53-99% |
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | left | 30-37% | 0.5-3% | 0 | 40-97% |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | right | 5-11% | 0-3% | 0 | 16-41% |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` | left | 0-8% | 0-6% | 0 | 18-67% |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | left | 30-38% | 15-25% | 0 | 25-42% |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | right | 21-47% | 4-23% | 0 | 18-56% |

The bold rows are the strongest: there even the position-free 7-gram closure of the end words (`mk`) is safe, so
"every 7-cell window of the end zone is one seen in the real run" is a candidate regular end language, which is the
piece the closed-set searches for these machines lack (compare the defect-sea notes, where the zone states were found
to close only up to 302 copy bits). `1RB1RF_1LC1RE_…` has 32,770 distinct 40-cell right-end words, close to 2^15:
its right end is a binary counter, and the 7-gram language holds every value. Where `mk` halts but `mkp` does not, the
dangerous words put a window seen deep in the zone next to the end.

`mkp` does halt in three places: `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` left, L = 60 (15 of 200),
`1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` left, L = 60 (7 of 200), and the event-only right end of
`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` (L ≥ 20, 70-85%). For the first two the left end is the counter zone
where the halt is expected, and the L = 60 zone holds most of the counter, so "every window seen at its distance"
is too loose there; those halting words are the "end words that do halt" this lead asked for, and they are in the
raw JSON (`halt_words`).

**Result 3: inert ends.** On these sides no fuzzing halts at all, uniform random cells included, in 100 trials at
every L: left ends of the three `1RB1RC_1LC0RE_…` siblings and of `1RB1RD_1LC0LC_1RD1LB_…`; right ends of the three
`1RB0RB_…` and of `1RB0LE_0RC0RA_…`. The outer 60 cells of these ends cannot cause a halt whatever they hold (within
the trial length), which agrees with every one of these machines' pages putting the halt at the other end. On the
defect-sea pair's right ends, uniform cells halt (10-45%) but every structured family is safe.

**Limits.** Trials stop after 3·10^7 steps; a family that halts late reads as 0. On the event-only far ends of the
`1RB1RC_1LC0RE_…` siblings the template is an early event (width 206 to 2,986), and the words come from few events,
so most of the observed set fails to splice (`n` well below 200). The `obs` placement can move the end; read `obs0`
for the unshifted rate.

**Next step.** For the four bold machines, give the closed-set searches (`dfa_ctl`, `oddruns_ctl`) the end zone as
the 7-gram language of the observed end words, in place of a free zone or a finite word list.
