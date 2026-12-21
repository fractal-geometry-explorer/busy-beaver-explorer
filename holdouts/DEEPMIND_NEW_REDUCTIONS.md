# What DeepMind's newer reductions show (6 December 2026)

Sources: Google DeepMind's [cryptids](https://github.com/google-deepmind/cryptids) repository, PRs 60 (odometer
reductions), 61 (word-run), 68 (one-sided word-stack) and 70 to 74 (segmented), at `6718bbb`, with
`SegmentedReduction/README.md` and `BusyBeaver/Defs/Segmented.lean`. All reductions, their structure and their names
are DeepMind's work; this note only reads them. The per-machine data is in
[`dm_new_reductions.json`](dm_new_reductions.json) and the scripts are in
[`tools/deepmind/reduced/`](../tools/deepmind/reduced/README.md). The older stack reductions (PRs 55 to 58) have their
own note, [`STACK_REDUCTION_TO_DECISION.md`](STACK_REDUCTION_TO_DECISION.md).

**In short.** 226 open holdouts have one of the four newer reductions (168 segmented only, 29 one-sided, 22 word-run,
6 odometer, 1 both segmented and word-run). None of them had a stack reduction, so 363 of the 511 holdouts then open
have some DeepMind reduction. No reduction decides a machine by itself. What they give us:

1. **One more pair of machines that may halt together.** `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` and
   `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` have proof files that are the same text except for the machine table
   and one hypothesis name. That is how the F03 pair started (proved since, [`tools/deepmind/wordrun/f03/`](../tools/deepmind/wordrun/f03/README.md)),
   and the screen finds the F03 pair again. This file has no computable step map, though, so the F03 proof does not
   carry over as it is.
2. **No other equivalences.** Three same-table pairs share the step map word for word but start in different states,
   and their orbits never meet (details below). One invariant would still cover both machines of each pair.
3. **DeepMind's families match ours.** Every cluster of near-identical reduced systems lies inside a single one of
   our 13 November families.
4. **A fast way to run 75 of them.** For 75 open machines the segmented proof defines a computable macro step. Those
   definitions run in plain Lean, with no Mathlib and no build. Each map ran 100,000 macro steps from its start in
   about a second, and none halted.
5. **The route from reduction to proof.** DeepMind's own non-halting proofs built on segmented reductions (17
   machines, all decided earlier in busycoq) add a regular invariant on the token lists, checked by a small DFA. That
   is a closed-tape-language search over DeepMind's tokens instead of over cells. Our SAT and closed-set tools could
   run that search on the 105 machines where both half-tapes are restricted.

## What a segmented reduction is

DeepMind's README has a worked example: `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`. A configuration is stored as a
head mode (2 to 8 per machine) and two half-tapes. Each half-tape is split into at most three regions, and each region
is one of four kinds:

- `finWord`: a list of words from a fixed set, for example `0^z 1` blocks.
- `wordRun`: repeated words.
- `reg`: a unary counter `w^n`.
- `gadget`: a fixed word of at most 16 cells.

The proof shows three things:

- The blank tape reaches a start state.
- From every valid state the machine reaches another valid state, or halts.
- At least one half-tape is *nowhere dense*: it avoids some fixed factor, so the description cannot stand for every
  tape.

Like a stack reduction, this is a closed family that still contains the halting cases. Deciding the machine still
needs an argument about the run.

## The shapes (168 open segmented machines with a proof directory)

| left half | right half | machines |
|---|---|---|
| word list | word list | 28 |
| word list | gadget + word list | 25 |
| gadget + word list | word list | 21 |
| counter + word list | word list | 16 |
| word list | counter + word list | 13 |
| none | counter + word list | 8 |
| word runs + counter | word runs | 8 |
| counter + word runs | counter + word runs | 8 |
| other (21 shapes) | | 41 |

- **Both halves restricted in 105 machines.** In 42 only the left half is restricted, and in 22 only the right.
  When both halves are lists of words from a fixed set, the reduced system is a two-stack machine over a small
  alphabet with 2 to 8 modes. That is exactly the setting of a regular (DFA) invariant on each stack.
- **The usual tape is a list of zero-runs of bounded length.** The forbidden factors that prove a half-tape is
  restricted are `001` (68 machines), `0001` (42), `00001` (17), then `11` (10), `010` (9) and `111` (9). So the
  most common half-tape is a list of `0^z 1` blocks with z at most 1, 2 or 3. It is read as a stack of small digits.
- **Modes.** 6 modes in 47 machines, 3 in 44, 4 in 29, 2 in 24, 5 in 16, 7 or 8 in 9.

## How they fit our families

| family (13 November) | open machines with a newer reduction | kinds |
|---|---|---|
| F01 Periodic blocks driven by a bounded engine | 35 | 24 segmented, 11 one-sided |
| F05 Base-5 marker counter (R01 core) | 33 | 33 segmented |
| F08 Counter beside a chaotic edge or wall | 27 | 24 segmented, 2 one-sided, 1 word-run |
| F04 | 23 | 15 segmented, 5 one-sided, 3 word-run |
| F11 Defect gases, particle seas, CA zones | 22 | 20 segmented, 2 one-sided |
| F06 Block-list countdown counters | 21 | 18 segmented, 3 one-sided |
| F03 Binary counters with markers, epochs, resets | 21 | 12 word-run, 6 segmented, 2 odometer, 1 one-sided |
| F07 Chaotic bells over block lists | 13 | 12 segmented, 1 word-run |
| F10 Block-splitting mess machines | 13 | 9 segmented, 2 one-sided, 2 word-run |
| F02 Clock-and-word, shift-overflow | 11 | 4 odometer, 4 segmented, 3 word-run |
| F09 Bouncers over lists of counters | 7 | 4 segmented, 3 one-sided |

We grouped the reduced systems by how similar their computable definitions are (Jaccard index of 8-token shingles at
least 0.9). That gives 45 clusters with 2 to 6 machines each, and every cluster lies inside one family. Some
examples:

- six F05 machines (`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` and five `1RB0LC_0RC?RF_...` / `1RB0RC_1LC0RD_...`
  tables);
- four F08 machines around `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`;
- four F09 machines (`1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`, `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`,
  `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`, `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`).

DeepMind's docstrings note some of these links themselves, for example a state permutation `DABECF` with mirror between
`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` and `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`.

So the reductions confirm our families from a different direction. They also show where one generic tool could cover
many machines: F05 (33 machines) and F01 (35).

## Same reduced system, same question?

DeepMind proves that each machine with a computable step map halts if and only if the orbit of that map reaches
`none`. So two machines with the same map and the same start halt together. The F03 pair was proved this way on
5 December. `same_system.py` screens all 261 reductions for such pairs in three steps:

1. Similarity of the computable definitions, to pick candidate pairs.
2. Equality of those definitions after renaming every constructor by its position.
3. A line-by-line comparison of the whole proof files with the machine table removed.

| pair | what is equal | verdict |
|---|---|---|
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---`, `..._1RC---` (word-run, F03) | the whole files except the table and a few constants | proved to halt together (5 December); the screen finds it again |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`, `..._1RC---` (segmented, F03, "shift-overflow counter") | the whole files except the table and the name of one hypothesis (4 lines) | **new lead**, see below |
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`, `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` (F11) | the step map and all types, word for word | different starts, `(mAR, 0, [1], [2, 1])` and `(mDL, 1, [1], [1, 1])`; neither orbit reaches the other start in 10^6 macro steps, and the first 3,000 states of the two orbits have none in common |
| `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`, `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC` (F01) | the step map and all types | different starts, `(mEL, 2, [], 3, [])` and `(mEL, 3, [], 2, [])`; same checks, no meeting |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`, `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` (F10) | the whole 13,600-line files except the table, the numbering of the states (`sA` to `sE`) and the start | different starts, `(mE, 0, [t0, t10])` and `(mA, 0, [t0, t0, t10])`; no computable map to compare orbits |

The last three are same-table pairs ([`related.json`](related.json): one table with a permutation of the states,
sometimes mirrored, started in another state). Their tapes never coincide. Each pair is one reduced system run
from two starts, so an invariant that excludes the halting branches from every valid state would settle both
machines at once. But these pairs are not one question.

**The new lead.** `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` and its `1RC---` partner differ only in F0. `related.json`
already has them as a same-run pair: 12 differing steps in 6 episodes up to step 4,072,133, re-syncing within one
cell. DeepMind proves both with the same text. It defines an inductive invariant `Inv` on configurations, built from
a binary counter `incB` and overflow lemmas, and the macro rules (`mode0_cryptid_step`, `mode1_step`, `mode2_step`,
`mode2_overflow_halts`, `qb_1011_halts`) hold word for word for both tables. To turn this into
`IsHalt A ↔ IsHalt B`, the case analysis of `inv_cryptid_closed` has to be written as an explicit successor
function, which takes hand work. After that, the F03 assembly applies, and so does the general lemma
`isHalt_iff_orbit_none` from that work.

## Running the reduced systems

`simulate.py` (with `lean_extract.py`) copies a segmented proof's computable definitions into one file, with a
two-line prelude that defines `ℕ` and powers of lists. These are the inductive modes and tokens, the step functions
and `s₀`. Plain Lean 4.35 core then runs the map. This works for every open machine whose proof has a `stepMacro`
(75 of them). Proofs that close the system by case lemmas, with no step function, are skipped. The one-sided and
word-run files need DeepMind's shared `WordSysState` library and do not run this way yet.

Result: all 75 maps ran 100,000 macro steps from their start, with no `none` (no halt). Each took about a second.
This gives a cross-check, at the level of DeepMind's own rules, of our accelerators for these machines. It is also a
cheap first stage for a halt hunt at the reduced level.

## From reduction to decision: what DeepMind did for the 17 lifts

The README lists 23 machines with a segmented reduction that were decided later: 6 halt and 17 never halt. All 23 were
already decided in busycoq's BB6 branch. For example, the "Direct (reduction)" proof of
`1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` (`NonHalt/`, 3,067 lines) adds three things to the segmented system:

- A 7-state right-to-left parity DFA on the right-hand token list. It certifies `NoFactor [0,0,0,0,1]` and keeps the
  reachable DFA states per mode.
- Mode-specific boundary invariants on the left stack, for example no `true :: true`.
- A finite set of 132 checkpoint left stacks with a symbolic right tail.

So the step from a segmented reduction to non-halting was a regular language over DeepMind's tokens, closed under
the macro step, that avoids the `none` branches. This is a closed tape language whose letters are words like `0^z 1`
instead of cells. Our `satctl` and closed-set searches work on cells and windows. Giving them DeepMind's token
alphabet (from `structure.py` and `dm_new_reductions.json`) is the most direct way to try the same step on the 105
machines whose two halves are both restricted.

## Leads

1. **Halts-together proof for the segmented F03 pair** (`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` and
   `..._1RC---`): **done**, twice. `tools/deepmind/segmented/pair-1RB1LA/` writes the successor function out and
   assembles as for F03. `tools/deepmind/segmented/pair-1RB1LA/split/` reruns DeepMind's proof on a 7-state machine
   that splits F0 and so shows that F never reads 0 with a 1 to its right, then jumps over each F0 read. The second
   method needs a proof for only one machine of a pair. On five of the nested-block-counter twins it leaves only the
   macro cases where the twins part (table in `split/README.md`), so an orbit invariant that excludes those cases
   would make the twin results of `EQUIVALENCES.md` unconditional.
2. **Token-alphabet closed languages.** Run a DFA invariant search on the reduced systems, with DeepMind's tokens
   as letters. Start with the 105 machines where both halves are restricted, ordered by fewest modes. This is the
   route DeepMind took for its 17 non-halting lifts.
3. **One invariant for two machines.** The three same-map pairs (F01, F10, F11) need an invariant on the map from
   every valid state, not just on the orbit. Any such proof settles both machines of a pair.
4. **Reduced-level halt hunts.** Run the 75 computable maps far deeper. A compiled Lean executable would be faster
   than the interpreter. Compare the depth reached with our accelerators.
   **Run, 7 December 2026:** the 69 open machines with a computable map, compiled natively, ran 900 s (17 machines)
   or 300 s (52) each: 2.3·10^9 to 1.8·10^10 macro steps (median 6.4·10^9), and none reached `none`
   ([`dm_stepmaps_deep.json`](dm_stepmaps_deep.json)). Deeper runs with near-miss logging continue in another thread.
5. **Lead 2 triage (7 December 2026).** Of the open segmented machines with both halves restricted, 70 have tokens
   that carry a natural number (a zero-run length). A token automaton on them is a cell automaton in unary, where
   `satctl` already finds nothing up to 11 states. 24 have finite token types, but none of them has a computable
   step map, and most are binary counters closed by arithmetic conditions (for example `rem w ≥ 2^|z|`) that no
   finite automaton states. So a blanket token-level DFA search is unlikely to pay off; targeted orbit invariants
   (such as the twin cases in `tools/deepmind/segmented/pair-1RB1LA/split/README.md`) are the better use. A first
   try there failed: windows of 3 to 5 tokens over the right stack do not exclude the parting case.

## Build check

All 180 segmented proof files of PRs 70 to 74 build with Lean and Mathlib on a 4-core, 15 GB cloud machine, on
cryptids `main` at `43a2f74` (7 December 2026). Three of them used to run out of memory (over 15 GB) and failed even
with one Lean thread: `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`, `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` and
`1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`. DeepMind has since split each of those proofs into smaller files
upstream (commits `43a2f74`, `52369ac` and `ad476fe`), and the split versions build here. An audit file that imports all
180 modules evaluates each machine table and prints `#print axioms` for each `is_segmented_cryptid`: all 180 tables
match their names in `BB6_holdouts_608.txt` character for character, and every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorryAx` and no `Lean.ofReduceBool`. A segmented reduction does not decide a
machine by itself (see above), so no status changes.

## Reproduce

```
git clone https://github.com/google-deepmind/cryptids && cd cryptids && git fetch origin pull/74/head && git checkout FETCH_HEAD
python3 tools/deepmind/reduced/structure.py <cryptids> structure.json
python3 tools/deepmind/reduced/same_system.py <cryptids> pairs.json        # about 15 minutes
python3 tools/deepmind/reduced/simulate.py <cryptids> <lean-4.35.0-rc4>/bin/lean 100000 sim.json
```

Lean 4.35.0-rc4 is the GitHub release zip (`release.lean-lang.org` is blocked in our sandbox). No Mathlib is needed
for `simulate.py`.
