# DeepMind's "Mapping the BB(6) Frontier" blog, compared with this repository (14 December 2026)

Sources, all in [google-deepmind/cryptids](https://github.com/google-deepmind/cryptids) at commit `b4d84c3`
(13 December 2026): the blog [Part 01, "What Is There in BB(6)?"](https://google-deepmind.github.io/cryptids/bb6/mapping.html)
(source `BusyBeaver/BB6/blog/`, by Marco), its data file `blog/data/bb6_frontier.json` (snapshot 7 December 2026,
19:25 UTC), the `BusyBeaver/BB6/README.md` it links to, and `BusyBeaver/BB6/Hardness.lean` (the "cryptid core"
summary the README links to). Our side: the index rows (`build_overview.rows_by_machine()`) and each machine's
`status.json` at main `10f95623`. The per-machine data we took from them is in [dm_frontier.json](dm_frontier.json)
(quoted, not checked).

Earlier work this builds on: [DEEPMIND_NEW_REDUCTIONS.md](DEEPMIND_NEW_REDUCTIONS.md), `dm_docs.json` (docstrings of
their 477 reduction files), `tools/deepmind/` (compiled proofs and cited axioms), and the 14 December study of their
Z3 weighted-automaton ranking (`tools/weighted-ranking/`). None of that is repeated here.

## What the pages claim

1. **Emergent behaviour grows with states.** BB(2) has only cyclers, BB(3) the first bouncers and counters, BB(4)
   Christmas trees, BB(5) 13 sporadic machines but no cryptids. BB(6) has dozens of Collatz-like cryptids plus
   stacks, odometers, word-run systems, transducers and segmented tapes.
2. **A "behavioural reduction"** is three Lean facts: entry (blank tape reaches a checkpoint family), closure (from
   the family the machine reaches the family again or halts), and macro rules. A class must also be non-trivial:
   macro steps compress unboundedly many steps, and at least one tape side is restricted. For example, separators
   have at most 4 lengths, so "a stack of runs" cannot encode every tape.
3. **Seven Lean classes** (`HasFixedArityReduction`, `HasStackReduction`, `HasOdometerReduction`,
   `HasTransducerReduction`, `HasWordRunReduction`, `HasOneSidedWordStackReduction`, `HasSegmentedReduction`). Together
   they hold 465 machines (414 they call novel). 80 of these are "lifted" to `IsHalt`/`IsNotHalt` (38 / 42), and 49
   more resolved proofs lift other accelerations.
4. **Frontier accounting.** Their snapshot has 111 of the 608 holdouts decided (38 halt, 73 never halt) and 497 open.
   They say 490 of the 497 open ones belong to a class. The other 7 are "open-ended".
5. **Worked examples:** Antihydra's `A(a,b)` map; the stack machine `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`; the BMO
   Problem 11 odometer `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`; and the segmented machine
   `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`.
6. **A "wall" at BB(6).** They say a Lean proof shows that none of BB(5)'s automatic non-halting deciders can settle
   39 BB(6) machines. Their Baker–Wüstholz proof for Pomme uses 5.6% of Mathlib, against 0.45% for all the
   reductions together.
7. **Hardness.lean** gives about 30 "core" open machines a heuristic verdict. It uses a trigger (RW random walk, RES one
   residue at a reset, EQ/POW exact coincidence or power of two), a growth regime and a shield (an invariant that
   disables some halting rules), with Borel–Cantelli bookkeeping.

## How their map compares with ours

**No contradiction on any decided machine.** All 111 machines decided in their snapshot are decided here too: 99 by
an outside proof, 11 here, and 1 computed. Of their 232 resolved Lean proofs, 49 are on our list: 10 `IsHalt`, 39
`IsNotHalt`. Every one has the same verdict here.

**25 machines are open in their snapshot but decided here** (17 by an outside proof, 2 here, 6 by computation). The
most visible case is their own showcase segmented machine `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`. The blog
presents it as open, with a simulator past 10^93,000×. Here it halts by exact computation at pass 731,899,010,930,
which matches Thomas Reus's report; a Lean proof is pending. Its orbit twins `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`
and `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` are in the same position. The other three computed halts are
`1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---`, `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` and
`1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF`.

**The worked examples hold.** We simulated the stack checkpoints of `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` (steps
8, 34, 84 and 2504) and Antihydra's `A(a,b)` checkpoints (steps 11 to 919). Every configuration matches the blog.

**Classification.** Their seven classes describe how the tape is shaped. Our families (`families.json`, groups
G01-G13) describe what would prove a machine. So the two cut across each other: their "Segmented Multi-Region
Half-Tape" (233 machines) spans most of our groups. Two caveats on their chart:
- Of the 497 class labels, 31 have no Lean file under that machine's name: 23 one-sided word-stack, 7 stack, 1
  segmented. These presumably come from an equivalent machine.
- 67 machines are labelled "segmented" but their file is in `StackReduction/`. The machine counts also disagree:
  465 on the blog, 461 in the README, 460 files.

**Their 7 machines outside every class all have a decode here:**

| Machine | Our decode (group) |
|---|---|
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` | list of 001-run counters recoded by sweeps (G10) |
| `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` | counter chain ending in a Lean-proved base-3 odometer (G13). They have a bi-stack analysis of it: `artifacts/bb6_mixed_radix_bistack/` |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | zig-zagging marker, tape about 4/3 wider each pass (G10) |
| `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` | two blocks trading 8-for-6 words, Collatz-like 4/3 (G02) |
| `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` | staircase of 001 runs (G10) |
| `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` | bouncer over 100-domains split by 000 walls (G10) |
| `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` | two blocks trading 4-for-3, map n → about 4n/3 (G02) |

**BMO Problem 11 family.** Hardness.lean says 12 holdout classes run the same base-3 odometer "up to a proof
isomorphism". The 12 are the 9 G11 machines `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---`,
`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---`,
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`, `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` and
`1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA`, plus the 3 G13 machines `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---`,
`1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` and `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`. All are open here and split
across G11 and G13. If their isomorphism claim holds, the G13 three belong in the G11 attack.

## Halting verdicts: Hardness.lean against our `halting_odds`

They agree on most of the core. Examples: Problem 1 `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` has a 6.8% halt
chance there and about 6% here. The exact-coincidence cascades are "probviously non-halting" there and negligible
here. The 8/3 nested counter family (`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` and its 3 start-state siblings) is
"probviously halting, out of reach" in both. Where they differ:

| Machine | Hardness.lean | Here | Note |
|---|---|---|---|
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | probviously non-halting; partial shield (odd-a invariant kills 2 of 4 halting rules); ≲10^-5 per era | about 1; 0.256 expected hits per tenfold; median halt near 10^14 passes; **halt hunt running** (114.7·10^12 passes) | checked 14 Dec: the shield is real (odd a forces odd d) but already in our calibration. Over 3·10^8 real passes the halting class d ≡ 0 mod M is hit at the uniform rate (0.998 to 1.002) for M up to 256, so 0.256 per tenfold stands (`1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/calib/shield-check/SHIELD_CHECK.md` in the project files) |

| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` / `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` (F10 pair) | probviously non-halting ("clean race" / "weak race"); residual hazard about 0.2 | about 1 through a log-log divergent sum, 0.06 for the next 7× compute | both call it critical; they read the race the other way |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | probviously non-halting (wiki cryptid); hazard not quantified | about 0.47 per era, present era decides near 10^99 steps (Lean era structure) | ours is the quantified one |
| the three `1RB1RD_0LC1RA_…_1RF0LD_---0RE` machines, `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | P(halt) about 6·10^-5 to 1.2·10^-4 (≲10^-6 for the last) | below 10^-10 | same verdict, 5 or more orders apart |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` (Sweeper, S5) | 846 left-end exposures in 10^7 macro steps; about 0.05 expected halts per decade, "slowly critical"; near misses 4, 13, 61, 65, 252, 513, 1020, 1027 | no model yet (route `decode`) | **reusable**: their exposure counts give a first hazard model |
| `1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA` (S5 sibling) | probviously non-halting, same table as the Sweeper | not quantified | as above |

## What we can reuse

1. **Their hazard data for the Sweeper pair** (above): the cheapest new halting-odds entry.
2. **The 1RB0RC_1LC1RE shield** (their `FixedArityReduction/M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD.lean`) was checked
   against the hunt's model on 14 December. It does not lower our odds (see the table), so the hunt continues.
3. **BMO11 isomorphism**: one proof for all 12 machines, if the claimed isomorphism can be stated.
4. **Simulation reach as cited claims.** `log10_reach` in [dm_frontier.json](dm_frontier.json) is ahead of our deepest
   no-halt claim by more than a factor of 10 on 159 open machines, and behind it on 288. The largest leads are
   `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` (10^1,796,808 against 10^17 here) and the
   `1RB1LA_1LC1RD_1LA0LC_1RE0RB_*` family (10^706,655 to 10^1,520,888). The blog does not say how these were
   measured, so at most they are cited heuristics.
5. **Hardness vocabulary** (trigger, growth, shield) maps cleanly onto our `halting_odds` fields `target` and `model`.
   A `shield` field would help with machines like the hunt above.

Nothing on these pages needs a correction on our pages.
