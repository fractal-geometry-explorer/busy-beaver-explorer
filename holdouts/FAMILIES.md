# Families of the undecided holdouts (9 December 2026)

Of the 608 holdouts, **443** are undecided here: open, cryptid, or covered only by an outside proof that has not been compiled here (0 machines). The first version of this ranking (21 November 2026) had 520; the 77 decided since are listed [at the end](#decided-since-21-november-2026). This note regroups the undecided machines into families where one proof technique could settle several at once, and ranks the families. The machine-readable version is [`families.json`](families.json), written with this note by [`regroup.py`](regroup.py); the [holdout map](../pages/holdouts/index.html) can filter by family.

Each family now also shows three things read from today's files:

- **Routes**: the `route` of each machine's halting odds in `status.json` ([HALTING_ODDS.md](HALTING_ODDS.md)): `verify` (certify a halt found), `hunt` (a halt hunt pays), `neither` (probably halts, out of reach), `proof` (a proof is the only route), `model` (work out the random model) and `decode` (decode the run first).
- **Board**: the machine's tier on the [one-lemma board](ONE_LEMMA_AWAY.md): `lemma` (one structural lemma decides it), `pair` (one condition merges two questions), `orbit` (a proved halts-iff for a Collatz-like orbit) and `nearly` (one named piece missing). Machines not on the board have no reduction to one condition.
- **Threads**: the project threads working on the family's machines at 9 December 2026, 03:17 UTC ([`threads_active.json`](threads_active.json), a snapshot), as "threads on machines".

## How the families were made

- **Table distance.** For every pair of the 608 machines, `regroup.py` counts the transitions that differ between the two tables, minimised over the 720 renamings of the states and the mirror image. Distance 0 is the same table started elsewhere (298 pairs), distance 1 one changed transition (582 pairs). Joining machines at distance 1 or less gives the *table sets*. Machines in one table set share most of their macro rules, so a Lean library written for one usually proves on the others (as `Family.lean` did for all 40 of F05).
- **Mechanism.** Table sets with the same mechanism, read from each machine's own description and the community tracker's class, were joined into one family, and machines with the same mechanism on unrelated tables were added by a pattern on their descriptions (the rules are in `regroup.py`).
- **Ranking.** By the number of machines one argument would settle, weighed by how likely the argument is to work, judged from what is already proved. These are judgements, not results. The ranks and the mechanism, technique and odds text are those of 21 November 2026; the counts, routes, board tiers and threads are of 9 December 2026. Each machine's README has its current state.
- Machines that fit none of the families keep their 13 November family (listed at the end), and Collatz-like machines and cryptids form one parked family.

## Ranking

| rank | family | machines | routes | board | threads | technique | odds |
|---|---|---|---|---|---|---|---|
| 1 | **[R01](#r01-base-5-marker-counter-on-one-five-state-core-f05-45-machines)** Base-5 marker counter on one five-state core (F05) | 45 | proof 45 | pair 20 · orbit 9 | none | one drift invariant on the shared core (same-run step done: 40 machines, 24 questions) | low |
| 2 | **[R02](#r02-clock-and-word-a-block-grows-in-doubling-time-while-a-word-map-runs-2k-times-8-machines)** Clock and word: a block grows in doubling time while a word map runs 2^k times | 8 | proof 7 · decode 1 | orbit 7 | 2 on 5 | automaton invariant for the word map P alone, plus the clock lemma in Lean | medium |
| 3 | **[R03](#r03-blocks-of-10s-split-by-01100-one-table-core-with-cursors-that-triple-blocks-15-machines)** Blocks of 10s split by 01100: one table core with cursors that triple blocks | 15 | proof 15 | lemma 1 · nearly 1 | 1 on 6 | shared Lean library for the core, then exact block-list runs to hunt halts | medium |
| 4 | **[R04](#r04-base-4-counters-with-countdown-timers-skelet-1-like-13-machines)** Base-4 counters with countdown timers (Skelet 1-like) | 13 | model 4 · proof 8 · decode 1 | lemma 2 · orbit 4 · nearly 2 | 2 on 3 | halt hunting with exact odometer jumps (PR 83 / 89 method) | medium-high for halts |
| 5 | **[R05](#r05-cellular-automaton-sweeps-running-parity-and-sierpinski-triangles-9-machines)** Cellular-automaton sweeps: running parity and Sierpinski triangles | 9 | neither 1 · proof 8 | lemma 3 · orbit 1 | 1 on 1 | prove each sweep is one CA step; closed form by Lucas' theorem for the parity pair | medium for the parity pair, low for the others |
| 6 | **[R06](#r06-neighbours-of-deepminds-pr-93-tables-the-t3-and-t4-engine-11-machines)** Neighbours of DeepMind's PR 93 tables (the T3 and T4 engine) | 11 | model 1 · proof 7 · decode 3 | - | 1 on 10 | retarget the PR 93 engine and run to the halt (halting only) | medium |
| 7 | **[R07](#r07-updown-counters-and-two-binary-counters-with-rebuilds-9-machines)** Up/down counters and two binary counters with rebuilds | 9 | model 1 · proof 8 | orbit 7 | none | prove the closed rebuild maps; extend the PR 57/58 wall invariant | medium |
| 8 | **[R08](#r08-reservoir-counters-a-chaotic-zone-eats-a-reservoir-behind-a-growing-block-10-machines)** Reservoir counters: a chaotic zone eats a reservoir behind a growing block | 10 | neither 6 · model 3 · proof 1 | - | 1 on 1 | Lean leftmost-zone reduction, then a two-zone model | medium for the four, low for the rest |
| 9 | **[R09](#r09-word-map-phi-with-a-counter-one-table-a-race-between-word-and-collisions-7-machines)** Word map phi with a counter: one table, a race between word and collisions | 7 | proof 7 | orbit 7 | none | invariant of each machine's map (five separate questions) | medium-low |
| 10 | **[R10](#r10-visit-laws-on-streams-busycoq-pr-59-family-3-machines)** Visit laws on streams (busycoq PR 59 family) | 3 | proof 3 | lemma 3 | 1 on 3 | accelerated visit-law runs (PRs 55 and 59 compiled: four decided) | low to medium |
| 11 | **[R11](#r11-nested-ternary-counters-draining-odometers-7-machines)** Nested ternary counters (draining odometers) | 7 | neither 1 · model 2 · proof 2 · decode 2 | orbit 1 | 1 on 4 | exact macro simulators to the first top-level overflow | medium for halts |
| 12 | **[R12](#r12-two-word-sweepers-base-3-and-binary-counters-side-by-side-11-machines)** Two-word sweepers: base-3 and binary counters side by side | 11 | proof 11 | lemma 11 | 1 on 7 | decode the middle first | low |
| 13 | **[R13](#r13-shifted-run-quartet-f09-4-machines)** Shifted-run quartet (F09) | 4 | proof 2 · decode 1 | - | none | transfer theory for the shifted run | medium-low |
| 14 | **[R14](#r14-block-lists-rewritten-like-a-cellular-automaton-blocks-of-4k3-ones-6-machines)** Block lists rewritten like a cellular automaton (blocks of 4k+3 ones) | 6 | neither 6 | orbit 6 | 1 on 6 | none yet | low |
| parked | **[R15](#r15-collatz-like-maps-and-cryptids-parked-84-machines)** Collatz-like maps and cryptids (parked) | 84 | hunt 9 · neither 18 · model 11 · proof 46 | lemma 2 · orbit 64 | 5 on 8 | halt hunts on proved maps only | very low |
| - | **[F01](#f01-periodic-blocks-driven-by-a-bounded-engine-rest-34-machines)** Periodic blocks driven by a bounded engine (rest) | 34 | hunt 3 · proof 20 · decode 11 | lemma 7 · orbit 11 · nearly 1 | 1 on 1 | no shared technique found | |
| - | **[F02](#f02-clock-and-word-and-two-counter-shift-overflow-counters-rest-11-machines)** Clock-and-word and two-counter shift-overflow counters (rest) | 11 | model 1 · proof 10 | orbit 6 | 1 on 1 | no shared technique found | |
| - | **[F03](#f03-binary-counters-with-markers-epochs-and-resets-rest-8-machines)** Binary counters with markers, epochs and resets (rest) | 8 | proof 7 · decode 1 | lemma 2 · pair 2 · orbit 1 · nearly 2 | 1 on 1 | no shared technique found | |
| - | **[F06](#f06-other-block-list-countdown-counters-skelet-1-like-rest-17-machines)** Other block-list countdown counters (Skelet 1-like) (rest) | 17 | model 3 · proof 11 · decode 3 | orbit 4 | 1 on 1 | no shared technique found | |
| - | **[F07](#f07-chaotic-bells-over-block-lists-rest-22-machines)** Chaotic bells over block lists (rest) | 22 | hunt 2 · proof 12 · decode 8 | orbit 2 · nearly 2 | 1 on 1 | no shared technique found | |
| - | **[F08](#f08-counter-beside-a-chaotic-edge-or-wall-rest-26-machines)** Counter beside a chaotic edge or wall (rest) | 26 | hunt 1 · neither 4 · model 3 · proof 15 · decode 2 | lemma 5 · orbit 2 · nearly 2 | 3 on 6 | no shared technique found | |
| - | **[F09](#f09-bouncers-over-lists-of-counters-rest-10-machines)** Bouncers over lists of counters (rest) | 10 | neither 1 · model 1 · proof 1 · decode 7 | lemma 1 · nearly 1 | none | no shared technique found | |
| - | **[F10](#f10-block-splitting-mess-machines-rest-38-machines)** Block-splitting 'mess' machines (rest) | 38 | hunt 1 · neither 7 · model 2 · proof 23 · decode 3 | orbit 23 | 5 on 11 | no shared technique found | |
| - | **[F11](#f11-defect-gases-particle-seas-and-cellular-automaton-zones-rest-35-machines)** Defect gases, particle seas and cellular-automaton zones (rest) | 35 | neither 6 · model 4 · proof 10 · decode 15 | lemma 8 · orbit 4 · nearly 1 | 2 on 2 | no shared technique found | |

R00, the outside proofs awaiting compilation, is empty: Compiled on 21 and 22 November 2026 (`tools/coq/busycoq/prs-43-68`): every machine proof in PRs 43 to 68 compiles, including PR 60's 836 native_compute jobs, and all 34 machines moved to decided.

In all: routes hunt 16 · neither 50 · model 39 · proof 283 · decode 58 · none 4; on the board 242 (lemma 45 · pair 22 · orbit 163 · nearly 12); 78 machines have a thread.
In all: routes hunt 13 · neither 53 · model 39 · proof 282 · decode 58 · none 5; on the board 242 (lemma 45 · pair 22 · orbit 163 · nearly 12); 78 machines have a thread.
| - | **[F10](#f10-block-splitting-mess-machines-rest-38-machines)** Block-splitting 'mess' machines (rest) | 38 | hunt 1 · neither 7 · model 2 · proof 23 · decode 3 | orbit 23 | 5 on 11 | no shared technique found | |
| - | **[F11](#f11-defect-gases-particle-seas-and-cellular-automaton-zones-rest-37-machines)** Defect gases, particle seas and cellular-automaton zones (rest) | 37 | hunt 1 · neither 6 · model 5 · proof 11 · decode 14 | lemma 8 · orbit 4 · nearly 1 | 2 on 2 | no shared technique found | |

R00, the outside proofs awaiting compilation, is empty: Compiled on 21 and 22 November 2026 (`tools/coq/busycoq/prs-43-68`): every machine proof in PRs 43 to 68 compiles, including PR 60's 836 native_compute jobs, and all 34 machines moved to decided.

In all: routes hunt 17 · neither 50 · model 39 · proof 284 · decode 57 · none 4; on the board 242 (lemma 45 · pair 22 · orbit 163 · nearly 12); 78 machines have a thread.
In all: routes hunt 16 · neither 50 · model 37 · proof 279 · decode 58 · none 4; on the board 238 (lemma 45 · pair 22 · orbit 159 · nearly 12); 78 machines have a thread.
In all: routes hunt 16 · neither 50 · model 36 · proof 279 · decode 58 · none 4; on the board 238 (lemma 45 · pair 22 · orbit 159 · nearly 12); 78 machines have a thread.

## Recommended next attacks

Read from the columns above (9 December 2026); these point at gaps, they are not results.

- **Families with no thread:** R01 (45 machines), R07 (9 machines), R09 (7 machines), R13 (4 machines).
- **Cheap machines with no thread:** 60 machines are on the `lemma` or `pair` tier of the board or on route `verify` or `hunt` and have no thread (F01 10, F03 4, F07 2, F09 1, F10 1, F11 8, R01 20, R05 3, R12 4, R15 7); they are listed in the next section.
- **Halt hunts:** 16 machines are on route `verify` or `hunt`; 5 of them have a thread.
- **Structural lemmas:** 45 machines are on the `lemma` tier; 18 of them have a thread.
- **Decode first:** 57 machines have no random model yet (route `decode`), 10 of them with a thread; the residual F families hold most of them.

## Cheap machines with no thread

On the `lemma` or `pair` tier of the board, or on route `verify` or `hunt`, and no thread working on them at 9 December 2026, 03:17 UTC.

| machine | family | route | board |
|---|---|---|---|
| [`1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC`](1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/README.md) | F01 | hunt | - |
| [`1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`](1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA/README.md) | F01 | proof | lemma |
| [`1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---`](1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---/README.md) | F01 | proof | lemma |
| [`1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---`](1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---/README.md) | F01 | proof | lemma |
| [`1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB`](1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB/README.md) | F01 | hunt | - |
| [`1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---`](1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---/README.md) | F01 | proof | lemma |
| [`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB`](1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB/README.md) | F01 | decode | lemma |
| [`1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE`](1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE/README.md) | F01 | hunt | - |
| [`1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---`](1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---/README.md) | F01 | proof | lemma |
| [`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`](1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md) | F01 | proof | lemma |
| [`1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`](1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/README.md) | F03 | proof | pair |
| [`1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`](1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA/README.md) | F03 | proof | pair |
| [`1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/README.md) | F03 | proof | lemma |
| [`1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/README.md) | F03 | proof | lemma |
| [`1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`](1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/README.md) | F07 | hunt | - |
| [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/README.md) | F07 | hunt | nearly |
| [`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`](1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/README.md) | F09 | decode | lemma |
| [`1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB`](1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB/README.md) | F10 | hunt | orbit |
| [`1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`](1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC/README.md) | F11 | proof | lemma |
| [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/README.md) | F11 | proof | lemma |
| [`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`](1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/README.md) | F11 | decode | lemma |
| [`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`](1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD/README.md) | F11 | neither | lemma |
| [`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/README.md) | F11 | proof | lemma |
| [`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`](1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/README.md) | F11 | decode | lemma |
| [`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/README.md) | F11 | proof | lemma |
| [`1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`](1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC/README.md) | F11 | neither | lemma |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | R01 | proof | pair |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---/README.md) | R01 | proof | pair |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/README.md) | R01 | proof | pair |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---/README.md) | R01 | proof | pair |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---/README.md) | R01 | proof | pair |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---/README.md) | R01 | proof | pair |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---/README.md) | R01 | proof | pair |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---/README.md) | R01 | proof | pair |
| [`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`](1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md) | R05 | proof | lemma |
| [`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`](1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md) | R05 | proof | lemma |
| [`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`](1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB/README.md) | R05 | neither | lemma |
| [`1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA`](1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/README.md) | R12 | proof | lemma |
| [`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/README.md) | R12 | proof | lemma |
| [`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`](1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/README.md) | R12 | proof | lemma |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---/README.md) | R12 | proof | lemma |
| [`1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`](1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD/README.md) | R15 | hunt | - |
| [`1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE`](1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE/README.md) | R15 | hunt | - |
| [`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---`](1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---/README.md) | R15 | hunt | - |
| [`1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---`](1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---/README.md) | R15 | proof | lemma |
| [`1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---`](1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---/README.md) | R15 | proof | lemma |
| [`1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA`](1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA/README.md) | R15 | hunt | - |
| [`1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`](1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/README.md) | R15 | hunt | orbit |

## The families

### R01. Base-5 marker counter on one five-state core (F05) (45 machines)

**Mechanism.** Forty machines are one five-state core, `1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_??---` in frame A, differing in D1, F0 and the start; five more use the same core with E1 or F0 changed. The tape is a list of 0010-blocks run like a nested base-5 counter; a machine can halt only at an F-event (the detour through F) that reads a 1.

**Known (21 November 2026).** Lean proves the visit law, its closed form and a conservation law for all 40 on each machine's own table (`Family.lean` in each folder); the exact block-list map ran 37 of them to 10^200 steps, every F-event reading 0. The same-run step is done: ten twin pairs and six start-twin pairs (`EQUIVALENCES.md`; `Twin.lean`, `StartTwin.lean`) put 29 of the 40 into 13 classes, so the 40 are 24 questions (a seventh start-twin pair parts at about 2.3·10^335 steps), and a recheck of all 40 block lists at every left-end event to 10^30 steps (21 November) found no further pair: the twelve start-E machines part from each other and from the start-A ones by the sixth left-end event.

**Technique.** One invariant on the shared core: show that an F-event never reads 1, i.e. that the drift b(i+1) - 5·b(i) is never within a few hundred of 0 when block i runs out. Clean visits keep every drift fixed, so only the drifts made at merges matter. A proof on the core settles all 40 at once.

**Odds.** low: the drifts made at merges behave like differences of unrelated large numbers. To 10^100 steps the 599 drifts of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- are all even but take every residue mod 9 and mod 25 (122 of 125 mod 125), and |b(i+1) - 5·b(i)| / b(i) gets as low as 0.015, so neither a congruence nor a ratio bound is kept. A proof would have to show that a chaotic integer process misses a thin set, a Collatz-type statement. Heuristically they do not halt: every drift made after the 30th left-end event is above 8·10^6 in size, against the few hundred a halt needs.

**Now (9 December 2026).** Routes: proof 45. Board: pair 20 · orbit 9. Threads: none.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA`](1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---`](1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | orbit |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---/README.md) | open | Skelet 1-like Class 1 | T1 (40) | F05 | proof | pair |  |
| [`1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---`](1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---/README.md) | open | Skelet 1-like Class 1 | T32 (3) | F05 | proof | - |  |
| [`1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---`](1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---/README.md) | open | Skelet 1-like Class 1 | T32 (3) | F05 | proof | - |  |
| [`1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---`](1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---/README.md) | open | Skelet 1-like Class 1 | T32 (3) | F05 | proof | - |  |
| [`1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF`](1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF/README.md) | open | Skelet 1-like Class 1 | T84 (2) | F05 | proof | - |  |
| [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---/README.md) | open | Skelet 1-like Class 1 | T84 (2) | F05 | proof | - |  |

### R02. Clock and word: a block grows in doubling time while a word map runs 2^k times (8 machines)

**Mechanism.** A block at one end grows by 2, 3 or 4 cells per tick and tick k applies one word map P (one trip of the head) 2^k times to the word beside it; halting is possible only when a rebuild of the end goes wrong. Six tables.

**Known (21 November 2026).** The clock lemma (block growth and the 2^k trips, whenever the trips return) is proved in Lean for every k on six of them, for example `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` and `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`. DeepMind's file lists three as cryptids. Since 21 Nov: 12 of the 15 run on these six tables, the clock is in Lean for all 12 and the exact accelerated simulator covers them all (no halt; T20 and T45 members past 10^162 to 10^202 steps). See `R02-clock-word/README.md`.

**Technique.** Close the word map alone: find a regular language of words that P maps into itself and that never triggers the halting rebuild (a SAT search over automata on the word, much smaller than the whole-tape search that failed in `satctl.json`), then combine it with the clock lemma in Lean. The same pipeline serves every member; only P changes. (21 Nov: P fails at every phase end, so the word map cannot be closed alone; generic words make a phase end halt on four of the six tables, never on T88, where an invariant that forgets the word is being searched with `tools/py/satctl_forget.py`.)

**Odds.** medium: the remaining question is one finite-state map per machine, not a counter race; the three DeepMind cryptids are the least likely.

**Now (9 December 2026).** Routes: proof 7 · decode 1. Board: orbit 7. Threads: Prove the last clock-and-word maps; Decode deep tapes of G11 and G12 machines.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`](1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF/README.md) | open | Shift-overflow counter | T14 (4) | F02 | proof | orbit | thread: Prove the last clock-and-word maps |
| [`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`](1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD/README.md) | open | Shift-overflow counter | T14 (4) | F02 | proof | orbit | thread: Prove the last clock-and-word maps |
| [`1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---`](1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---/README.md) | open | Shift-overflow counter | T14 (4) | F02 | proof | orbit |  |
| [`1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`](1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/README.md) | open | Shift-overflow counter | T45 (3) | F02 | proof | orbit | DeepMind: cryptid; thread: Prove the last clock-and-word maps |
| [`1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`](1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---/README.md) | open | Shift-overflow counter | T45 (3) | F02 | proof | orbit | DeepMind: cryptid |
| [`1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`](1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---/README.md) | open | Shift-overflow counter | T45 (3) | F02 | proof | orbit | DeepMind: cryptid |
| [`1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`](1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/README.md) | open | Shift-overflow counter | T65 (2) | F02 | proof | orbit | thread: Prove the last clock-and-word maps |
| [`1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`](1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/README.md) | open | Shift-overflow counter | - | F03 | decode | - | thread: Decode deep tapes of G11 and G12 machines |

### R03. Blocks of 10s split by 01100: one table core with cursors that triple blocks (15 machines)

**Mechanism.** Twelve machines one transition apart (tracker class Chaotic Bell Class 3) and three neighbours two transitions away: a list of blocks (10)^n separated by 01100 or single 1s, with a cursor or reflector that walks through it and triples or moves blocks, on a budget held in the first block.

**Known (21 November 2026).** Round trips and the moving reflector are proved in Lean for several, for example `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` and `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`; `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` has a halting tape of the same form proved in Lean.

**Technique.** Do for this core what `Family.lean` did for F05: one generated Lean library of the shared rules proved on every member's table, then an exact block-list map per member run far to hunt for halts (the budget rules make a halt plausible).

**Odds.** medium: shared rules make the library cheap; whether the runs halt is unknown.

**Now (9 December 2026).** Routes: proof 15. Board: lemma 1 · nearly 1. Threads: Decode the R03 cursor-core machines.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---`](1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | nearly |  |
| [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`](1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F01 | proof | - | thread: Decode the R03 cursor-core machines |
| [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | lemma | thread: Decode the R03 cursor-core machines |
| [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`](1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | - | thread: Decode the R03 cursor-core machines |
| [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F01 | proof | - |  |
| [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F01 | proof | - | thread: Decode the R03 cursor-core machines |
| [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | - | thread: Decode the R03 cursor-core machines |
| [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | - | thread: Decode the R03 cursor-core machines |
| [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---`](1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | - |  |
| [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---`](1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | - |  |
| [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`](1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F01 | proof | - |  |
| [`1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB`](1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB/README.md) | open | Chaotic Bell Class 3 | T3 (12) | F07 | proof | - |  |
| [`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`](1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/README.md) | open | Chaotic Bell Class 3 | T43 (3) | F07 | proof | - |  |
| [`1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`](1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/README.md) | open | Chaotic Bell Class 3 | T43 (3) | F07 | proof | - |  |
| [`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`](1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---/README.md) | open | Chaotic Bell Class 3 | T43 (3) | F07 | proof | - |  |

### R04. Base-4 counters with countdown timers (Skelet 1-like) (13 machines)

**Mechanism.** A base-4 counter whose digits sit between blocks, and blocks that lose 4^i (or 9, 24, 96, ...) units per visit like timers; when a timer runs out digits fuse or a level is rebuilt.

**Known (21 November 2026).** Digit and sweep rules are proved in Lean for several; for `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` and `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` Lean proves that tapes of the same shape with short timers halt. `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` halts iff its twin `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` halts from state B (Lean). `1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA` was decided by busycoq PR 64 (halts; compiled here 21 November).

**Technique.** Halt hunting with exact odometer jumps (the PR 83 / PR 89 method: b^k ticks in one operation, then an exact executor to the halt). In the week of 13 November this kind of family (F06) gave half of all decisions, all of them halting.

**Odds.** medium-high for halts: short-timer tapes halt, so a run that reaches one is a proof.

**Now (9 December 2026).** Routes: model 4 · proof 8 · decode 1. Board: lemma 2 · orbit 4 · nearly 2. Threads: Prove the rebuild end-of-word statements; Prove base-4 timer counters' timers grow.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF`](1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/README.md) | open | Skelet 1-like Class 1 | T40 (3) | F06 | proof | - |  |
| [`1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`](1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/README.md) | open | Skelet 1-like Class 1 | T40 (3) | F06 | proof | - |  |
| [`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`](1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/README.md) | open | Skelet 1-like Class 1 | T111 (2) | F06 | proof | orbit |  |
| [`1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`](1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/README.md) | open | Skelet 1-like Class 1 | T111 (2) | F06 | proof | orbit |  |
| [`1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---`](1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---/README.md) | open | Shift-overflow structural counter | T120 (2) | F06 | decode | nearly |  |
| [`1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA`](1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA/README.md) | open | Shift-overflow structural counter | T120 (2) | F06 | model | nearly |  |
| [`1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`](1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/README.md) | open | Skelet 1-like Class 1 | T124 (2) | F06 | proof | lemma | thread: Prove the rebuild end-of-word statements |
| [`1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`](1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD/README.md) | open | Skelet 1-like Class 1 | T124 (2) | F06 | proof | lemma | thread: Prove the rebuild end-of-word statements |
| [`1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF`](1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF/README.md) | open | Shift-overflow structural counter | - | F06 | proof | - |  |
| [`1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`](1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD/README.md) | open | Skelet 1-like Class 1 | - | F06 | model | - |  |
| [`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`](1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/README.md) | open | Skelet 1-like Class 1 | - | F06 | proof | orbit |  |
| [`1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA`](1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA/README.md) | open | Shift-overflow structural counter | - | F06 | model | - |  |
| [`1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`](1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/README.md) | open | Skelet 1-like Class 1 | - | F06 | model | orbit | thread: Prove base-4 timer counters' timers grow |

### R05. Cellular-automaton sweeps: running parity and Sierpinski triangles (9 machines)

**Mechanism.** Each sweep rewrites the tape like one step of a one-dimensional cellular automaton. In `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and its slower twin `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` a leftward sweep replaces a binary word by its running parity, so the space-time diagram is Pascal's triangle mod 2; `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` runs rule 102 (XOR); the others draw Sierpinski-like triangles on blocks of 1s.

**Known (21 November 2026).** Lean proves for `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` (and, renamed, `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`) that one bounce maps the zone to the next row of Pascal's triangle mod 2 for every zone word, solves the rows by Lucas' theorem, and that a right turn at a frozen block of odd length halts whatever the zone; so halting depends on the parities of the frozen blocks, not on the zone's digits. At every right turn of the four runs on that table (10^10 steps for the first, 10^9 for the others) the tape right of the head is a word in the 2-cell letters 11, 01, which rules that out (observed, not proved). Two pairs run through the same tapes (observed); for the XOR machine the bulk-merge trigger is known and was last seen at 4.07·10^6 steps in a 10^11 run.

**Technique.** For the parity machines, prove in Lean that sweep n writes row n of Pascal's triangle mod 2 in 4-cell letters. Lucas' theorem then gives every cell in closed form, and the halting condition becomes a statement about binary digits that may be provable outright. The same template (sweep = one CA step, then a closed form of the CA) is the route for the rest.

**Odds.** medium for the parity pair, low for the others; untried, and a closed form is rare among holdouts.

**Now (9 December 2026).** Routes: neither 1 · proof 8. Board: lemma 3 · orbit 1. Threads: Fit and prove the Sierpinski sweep pair.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`](1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD/README.md) | open | Chaotic 1dCA-like in bell | T8 (5) | F11 | proof | - | DeepMind: reduction |
| [`1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`](1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/README.md) | open | Chaotic 1dCA-like in bell | T8 (5) | F11 | proof | - | thread: Fit and prove the Sierpinski sweep pair |
| [`1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD`](1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/README.md) | open | Chaotic 1dCA-like in bell | T8 (5) | F11 | proof | - |  |
| [`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`](1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md) | open | Chaotic 1dCA-like in bell | T8 (5) | F11 | proof | lemma |  |
| [`1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`](1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE/README.md) | open | Chaotic 1dCA-like in bell | T8 (5) | F11 | proof | - |  |
| [`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`](1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md) | open | Chaotic 1dCA-like in bell | T19 (4) | F11 | proof | lemma | DeepMind: reduction |
| [`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`](1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB/README.md) | open | Chaotic 1dCA-like in bell | T19 (4) | F11 | neither | lemma |  |
| [`1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`](1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---/README.md) | open | Chaotic 1dCA-like in bell | T19 (4) | F11 | proof | - |  |
| [`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`](1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | proof | orbit |  |

### R06. Neighbours of DeepMind's PR 93 tables (the T3 and T4 engine) (11 machines)

**Mechanism.** Eleven open machines within one transition of the PR 93 tables, whose five decided members all halt (PR 93, PR 100, PR 102, and our 1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD--- and 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE). Behaviour varies: chaotic bells over runs 1^(6k+1), sweeping transducers, counters with long digits.

**Known (21 November 2026).** `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` runs 10^1336 steps without a halt on the PR 93 engine, with a Coq skeleton that compiles and waits only for the engine to stop.

**Technique.** Retarget the PR 93 run-length engine (each rule proved sound) to every member and run it to the halt. It can prove halting only; a member that does not halt needs a different argument.

**Odds.** medium: five of sixteen in this neighbourhood halted this way, but the remaining runs are already long.

**Now (9 December 2026).** Routes: model 1 · proof 7 · decode 3. Board: -. Threads: Prove PR 93 neighbours miss the halt.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`](1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF/README.md) | open | Chaotic Bell Class 1 | T2 (16) | F07 | model | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD`](1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/README.md) | open | Unknown | T2 (16) | F11 | decode | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF`](1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/README.md) | open | Unknown | T2 (16) | F01 | proof | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`](1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF/README.md) | open | Chaotic Bell Class 1 | T2 (16) | F07 | decode | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF`](1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF/README.md) | open | Unknown | T2 (16) | F01 | proof | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`](1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF/README.md) | open | Chaotic Bell Class 1 | T2 (16) | F07 | proof | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF`](1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/README.md) | open | Unknown | T2 (16) | F01 | proof | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`](1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE/README.md) | open | Unknown | T2 (16) | F11 | proof | - |  |
| [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`](1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/README.md) | open | Chaotic Bell Class 1 | T2 (16) | F07 | proof | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC`](1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC/README.md) | open | Unknown | T2 (16) | F11 | decode | - | thread: Prove PR 93 neighbours miss the halt |
| [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF`](1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF/README.md) | open | Unknown | T2 (16) | F01 | proof | - | thread: Prove PR 93 neighbours miss the halt |

### R07. Up/down counters and two binary counters with rebuilds (9 machines)

**Mechanism.** One counter counts up while another counts down; when the down counter is empty a rebuild eats low digits of the other and refills it. A halt needs one exact rebuild (for example a walk that crosses the whole counter).

**Known (21 November 2026).** Ticks are proved in Lean for every size; the rebuilds are known in closed form (checked, not proved) and iterated past 10^150,000,000 steps. Two former members were decided by outside non-halting proofs compiled here on 21 November: busycoq PR 57 (`1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---`) and PR 58 (`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC`); their wall invariants are the model for the rest.

**Technique.** Prove the closed rebuild recursions in Lean and extend the PR 57/58 wall invariant to the case where a rebuild reads only part of the counter (that is where it failed for the three siblings).

**Odds.** medium: the rebuilds are already explicit maps; the last step is a number-theoretic inequality.

**Now (9 December 2026).** Routes: model 1 · proof 8. Board: orbit 7. Threads: none.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---`](1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/README.md) | open | Shift-overflow counter | T23 (4) | F03 | proof | - |  |
| [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/README.md) | open | Shift-overflow counter | T23 (4) | F03 | proof | orbit |  |
| [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---/README.md) | open | Shift-overflow counter | T23 (4) | F03 | proof | orbit |  |
| [`1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`](1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---/README.md) | open | Shift-overflow counter | T23 (4) | F03 | proof | orbit |  |
| [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/README.md) | open | Shift-overflow counter | T119 (2) | F03 | proof | orbit |  |
| [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---/README.md) | open | Shift-overflow counter | T119 (2) | F03 | proof | orbit |  |
| [`1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`](1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---/README.md) | open | Shift-overflow counter | - | F03 | model | - |  |
| [`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`](1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/README.md) | open | Shift-overflow counter | - | F03 | proof | orbit |  |
| [`1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`](1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/README.md) | open | Shift-overflow counter | - | F03 | proof | orbit |  |

### R08. Reservoir counters: a chaotic zone eats a reservoir behind a growing block (10 machines)

**Mechanism.** A block of words grows at one end; behind it a zone of about a hundred cells is rewritten like a counter and slowly eats a reservoir; the far end is touched at rare events, and only those can halt.

**Known (21 November 2026).** Lean proves the halting pattern for the four 111110-machines; a model of their leftmost zone reproduces every real arrival at the left end. For `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` the reservoir is decoded as independent mod-4 counters and Lean proves a halt can only happen beyond the far end.

**Technique.** Prove the leftmost-zone reduction in Lean (the 16 November plan's item 3), then model two zones with the block between them. Could settle the four 111110-machines either way, and the same tools apply to the five reservoir eaters.

**Odds.** medium for the four, low for the rest (their next events are 2^1100 sweeps away or more).

**Now (9 December 2026).** Routes: neither 6 · model 3 · proof 1. Board: -. Threads: Compute g(512) for the transducer counter.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`](1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/README.md) | open | Shift-overflow bouncer counter | T22 (4) | F08 | proof | - |  |
| [`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA`](1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA/README.md) | open | Shift-overflow bouncer counter | T22 (4) | F08 | model | - |  |
| [`1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB`](1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB/README.md) | open | Shift-overflow bouncer counter | T22 (4) | F08 | model | - |  |
| [`1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB`](1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/README.md) | open | Shift-overflow bouncer counter | T22 (4) | F08 | neither | - |  |
| [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/README.md) | open | Shift-overflow bouncer counter | T128 (2) | F08 | neither | - |  |
| [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE/README.md) | open | Shift-overflow bouncer counter | T128 (2) | F08 | neither | - |  |
| [`1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA`](1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/README.md) | open | Shift-overflow bouncer counter | - | F08 | model | - |  |
| [`1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB`](1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB/README.md) | cryptid | Shift-overflow bouncer counter | - | F12 | neither | - | DeepMind: reduction; thread: Compute g(512) for the transducer counter |
| [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD/README.md) | open | Shift-overflow bouncer counter | - | F08 | neither | - |  |
| [`1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB`](1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/README.md) | open | Shift-overflow bouncer counter | - | F08 | neither | - |  |

### R09. Word map phi with a counter: one table, a race between word and collisions (7 machines)

**Mechanism.** Six machines are one table with A1, F0 or the start changed (plus a separator counter one transition away, `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`): a binary counter applies a word map phi twice per step, and anomalies and collision cascades rewrite the word.

**Known (21 November 2026).** Each of the six has its own complete macro map in Lean (`lean/Full.lean`, `lean/XMap.lean`) and a proof that it never halts if that map never fails, plus a race invariant that leaves one Collatz-like coincidence. `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` and `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` share one map (`halts_iff_pair`); the other four maps differ on most collisions and their orbits share no configuration (`recent-proofs/r09-one-map-dec14.md`, 14 December 2026), so they are four more separate questions.

**Technique.** Look for an invariant of each map that excludes its exceptional configuration (`ONE_LEMMA_AWAY.md`). A failure found by running a map would be a halting proof for that machine (both machines of the F03 pair).

**Odds.** medium-low: the race looks Collatz-like, but the reduction already exists.

**Now (9 December 2026).** Routes: proof 7. Board: orbit 7. Threads: none.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`](1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/README.md) | open | Shift-overflow counter | T5 (7) | F02 | proof | orbit |  |
| [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---`](1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/README.md) | open | Shift-overflow counter | T5 (7) | F03 | proof | orbit |  |
| [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---`](1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---/README.md) | open | Shift-overflow counter | T5 (7) | F03 | proof | orbit |  |
| [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`](1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---/README.md) | open | Shift-overflow counter | T5 (7) | F03 | proof | orbit |  |
| [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/README.md) | open | Shift-overflow counter | T5 (7) | F03 | proof | orbit |  |
| [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---/README.md) | open | Shift-overflow counter | T5 (7) | F03 | proof | orbit |  |
| [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---/README.md) | open | Shift-overflow counter | T5 (7) | F02 | proof | orbit |  |

### R10. Visit laws on streams (busycoq PR 59 family) (3 machines)

**Mechanism.** Two binary counters off one engine, read as a rewriting system on streams; the first four rules are those of the PR 59 machines.

**Known (21 November 2026).** Busycoq PR 59 claims halting for `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---`, `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---` and `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---`, and PR 55 non-halting for `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LA---`; all four compiled here on 21 November, so they are decided. The three open members rewrite 1011 differently and run past round 200,000 (visit law in Lean).

**Technique.** For the three open members, continue the accelerated visit-law run: our two halting proofs from 13 November came from this law.

**Odds.** low to medium.

**Now (9 December 2026).** Routes: proof 3. Board: lemma 3. Threads: Settle the PR 59 visit-law trio.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`](1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/README.md) | open | Shift-overflow counter | - | F02 | proof | lemma | thread: Settle the PR 59 visit-law trio |
| [`1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`](1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/README.md) | open | Shift-overflow counter | - | F02 | proof | lemma | thread: Settle the PR 59 visit-law trio |
| [`1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`](1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---/README.md) | open | Shift-overflow counter | - | F02 | proof | lemma | DeepMind: acceleration; thread: Settle the PR 59 visit-law trio |

### R11. Nested ternary counters (draining odometers) (7 machines)

**Mechanism.** Segments of 111-blocks (or digits between blocks) drained by 3^j per event; segments run out one after another and the counter settles into a new regime.

**Known (21 November 2026).** Every rule of `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` and `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` is proved in Lean; `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` passes round 33,199,619 without a halt, its next event about 2.7·10^12 rounds out.

**Technique.** Exact macro simulators to the first top-level overflow (halt hunting), as for R04.

**Odds.** medium for halts.

**Now (9 December 2026).** Routes: neither 1 · model 2 · proof 2 · decode 2. Board: orbit 1. Threads: Run nested ternary counters to overflow.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB`](1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/README.md) | open | Skelet 1-like Class 1 | T10 (4) | F06 | decode | - | thread: Run nested ternary counters to overflow |
| [`1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`](1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/README.md) | open | Skelet 1-like Class 1 | T10 (4) | F06 | decode | - | thread: Run nested ternary counters to overflow |
| [`1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`](1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/README.md) | open | Skelet 1-like Class 1 | T10 (4) | F06 | model | - | thread: Run nested ternary counters to overflow |
| [`1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`](1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/README.md) | open | Skelet 1-like Class 1 | T10 (4) | F06 | model | - | thread: Run nested ternary counters to overflow |
| [`1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---`](1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/README.md) | open | Skelet 1-like Class 1 | T71 (2) | F06 | proof | - |  |
| [`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`](1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---/README.md) | open | Skelet 1-like Class 1 | T71 (2) | F06 | proof | - |  |
| [`1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`](1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/README.md) | open | Skelet 1-like Class 1 | - | F06 | neither | orbit | DeepMind: acceleration |

### R12. Two-word sweepers: base-3 and binary counters side by side (11 machines)

**Mechanism.** A base-3 counter and binary counters fed by one engine; overflows shift the layout and pile junk into an undecoded middle.

**Known (21 November 2026).** The counters are proved in Lean for every size; DeepMind's file classes most of them as cryptids.

**Technique.** Decode the middle first; no multi-machine proof is in sight.

**Odds.** low.

**Now (9 December 2026).** Routes: proof 11. Board: lemma 11. Threads: Port the stage law to seven sweeper siblings.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA`](1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/README.md) | open | Shift-overflow counter | T7 (6) | F02 | proof | lemma | DeepMind: cryptid |
| [`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/README.md) | open | Shift-overflow counter | T7 (6) | F02 | proof | lemma | DeepMind: cryptid |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/README.md) | open | Shift-overflow counter | T7 (6) | F03 | proof | lemma | DeepMind: cryptid; thread: Port the stage law to seven sweeper siblings |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---/README.md) | open | Shift-overflow counter | T7 (6) | F02 | proof | lemma | DeepMind: cryptid; thread: Port the stage law to seven sweeper siblings |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---/README.md) | open | Shift-overflow counter | T7 (6) | F02 | proof | lemma | DeepMind: cryptid; thread: Port the stage law to seven sweeper siblings |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---/README.md) | open | Shift-overflow counter | T7 (6) | F02 | proof | lemma | DeepMind: cryptid |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/README.md) | open | Shift-overflow counter | T91 (2) | F02 | proof | lemma | DeepMind: cryptid; thread: Port the stage law to seven sweeper siblings |
| [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---/README.md) | open | Shift-overflow counter | T91 (2) | F02 | proof | lemma | DeepMind: cryptid; thread: Port the stage law to seven sweeper siblings |
| [`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA/README.md) | open | Shift-overflow counter | - | F02 | proof | lemma | DeepMind: acceleration; thread: Port the stage law to seven sweeper siblings |
| [`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`](1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/README.md) | open | Shift-overflow counter | - | F03 | proof | lemma | DeepMind: cryptid |
| [`1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`](1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/README.md) | open | Shift-overflow counter | - | F03 | proof | lemma | DeepMind: cryptid; thread: Port the stage law to seven sweeper siblings |

### R13. Shifted-run quartet (F09) (4 machines)

**Mechanism.** Four tables one transition apart whose runs are one shifted run (observed to 2·10^12 steps): an exact ternary counter whose digits are pairs of long alternating runs read mod 4.

**Known (21 November 2026).** The increment and the shuttle are proved in Lean for `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`; `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` has its own folder (`bb6-1RB1RF_1LC0LB`).

**Technique.** A transfer theory for the shifted run would settle the four at once.

**Odds.** medium-low.

**Now (9 December 2026).** Routes: proof 2 · decode 1. Board: -. Threads: none.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`](1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---/README.md) | open | Unknown | T17 (4) | F09 | proof | - |  |
| [`1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`](1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---/README.md) | open | Unknown | T17 (4) | F09 | decode | - |  |
| [`1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`](1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/README.md) | open | Unknown | T17 (4) | F09 | proof | - |  |
| [`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`](../bb6-1RB1RF_1LC0LB/README.md) | open | Unknown | T17 (4) | F09 | - | - |  |

### R14. Block lists rewritten like a cellular automaton (blocks of 4k+3 ones) (6 machines)

**Mechanism.** Bouncers whose tape is a list of numbers written as blocks of 4k+3 ones (or a dense and a sparse form), rewritten chaotically on every round trip.

**Known (21 November 2026).** Halting patterns only.

**Technique.** None yet; park unless R05 finds a usable closed form.

**Odds.** low.

**Now (9 December 2026).** Routes: neither 6. Board: orbit 6. Threads: Prove the rule-102 bulk lemma.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE`](1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/README.md) | open | Chaotic 1dCA-like in bouncer | T6 (6) | F11 | neither | orbit | thread: Prove the rule-102 bulk lemma |
| [`1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`](1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/README.md) | open | Chaotic 1dCA-like in bouncer | T6 (6) | F11 | neither | orbit | thread: Prove the rule-102 bulk lemma |
| [`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`](1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---/README.md) | open | Chaotic 1dCA-like in bouncer | T6 (6) | F11 | neither | orbit | thread: Prove the rule-102 bulk lemma |
| [`1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md) | open | Chaotic 1dCA-like in bouncer | T6 (6) | F11 | neither | orbit | thread: Prove the rule-102 bulk lemma |
| [`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`](1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md) | open | Chaotic 1dCA-like in bouncer | T6 (6) | F11 | neither | orbit | thread: Prove the rule-102 bulk lemma |
| [`1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md) | open | Chaotic 1dCA-like in bouncer | T6 (6) | F11 | neither | orbit | thread: Prove the rule-102 bulk lemma |

### R15. Collatz-like maps and cryptids (parked) (84 machines)

**Mechanism.** The run is (provably, for many) the orbit of an explicit Collatz-like map: 3/2 and 4/3 growth with a parity- or residue-driven counter (Antihydra-like), doubling maps modulo a growing number, Euclid-like two-counter games, halving cascades.

**Known (21 November 2026).** Lean proves `halts_iff` for an explicit map for many of them (the index's 'proved map' column); DeepMind's file has a map or a cryptid label for most.

**Technique.** No proof technique applies: these are open number-theory questions. Only halting can be decided, by running the proved maps far with big integers when the map is 'probviously halting'.

**Odds.** very low for non-halting; occasional halts.

**Now (9 December 2026).** Routes: hunt 9 · neither 18 · model 11 · proof 46. Board: lemma 2 · orbit 64. Threads: Prove every phase-orbit local run ends; Continue the 1RB0RC_1LC1RE halt hunt; Hunt for the halt of 1RB0LE_1LC1RA_1RA1LD; Hunt for the halt of 1RB1RF_0LC0RF; Hunt the BMO problem 8 machine further.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`](1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD/README.md) | open | Bell-like | T4 (7) | F04 | hunt | - | DeepMind: cryptid |
| [`1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE`](1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE/README.md) | open | Bell-like | T4 (7) | F04 | hunt | - | DeepMind: cryptid |
| [`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---`](1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---/README.md) | open | Bell-like | T4 (7) | F04 | hunt | - | DeepMind: cryptid |
| [`1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA`](1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA/README.md) | open | Bell-like | T4 (7) | F04 | hunt | - | DeepMind: cryptid |
| [`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`](1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA/README.md) | cryptid | Bell-like | T11 (4) | F04 | neither | orbit | DeepMind: reduction; thread: Prove every phase-orbit local run ends |
| [`1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---`](1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---/README.md) | open | Bell-like | T11 (4) | F04 | neither | orbit | DeepMind: reduction; thread: Prove every phase-orbit local run ends |
| [`1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`](1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/README.md) | cryptid | Bell-like | T11 (4) | F04 | neither | orbit | DeepMind: reduction; thread: Prove every phase-orbit local run ends |
| [`1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`](1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---/README.md) | open | Bell-like | T11 (4) | F04 | neither | orbit | DeepMind: reduction; thread: Prove every phase-orbit local run ends |
| [`1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---`](1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---/README.md) | open | Bell-like | T34 (3) | F04 | model | orbit |  |
| [`1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---`](1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---/README.md) | open | Bell-like | T34 (3) | F04 | model | orbit |  |
| [`1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`](1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA/README.md) | open | Bell-like | T34 (3) | F04 | model | orbit |  |
| [`1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE`](1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE/README.md) | cryptid | Quadratic Mess | T38 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`](1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE/README.md) | cryptid | Quadratic Mess | T38 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`](1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE/README.md) | cryptid | Quadratic Mess | T38 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC`](1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC/README.md) | cryptid | Quadratic Mess | T50 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB`](1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB/README.md) | cryptid | Quadratic Mess | T50 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`](1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE/README.md) | cryptid | Quadratic Mess | T50 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`](1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---/README.md) | open | Bell-like | T55 (3) | F04 | model | orbit |  |
| [`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`](1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---/README.md) | open | Bell-like | T55 (3) | F04 | model | orbit |  |
| [`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`](1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/README.md) | open | Bell-like | T55 (3) | F04 | model | orbit |  |
| [`1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---`](1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/README.md) | open | Bell-like | T56 (3) | F04 | model | - |  |
| [`1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`](1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---/README.md) | open | Bell-like | T56 (3) | F04 | model | - |  |
| [`1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`](1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/README.md) | open | Bell-like | T56 (3) | F04 | model | - | halts-iff map in Lean |
| [`1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`](1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE/README.md) | cryptid | Cubic Mess | T57 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE/README.md) | cryptid | Cubic Mess | T57 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE/README.md) | cryptid | Cubic Mess | T57 (3) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`](1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD/README.md) | cryptid | Quadratic Mess | T63 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB`](1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/README.md) | cryptid | Quadratic Mess | T63 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB`](1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB/README.md) | cryptid | Bell-like | T70 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`](1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---/README.md) | cryptid | Bell-like | T70 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`](1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE/README.md) | cryptid | Bell-like | T76 (2) | F12 | neither | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`](1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA/README.md) | cryptid | Bell-like | T76 (2) | F12 | neither | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---`](1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---/README.md) | open | Unknown | T92 (2) | F04 | proof | lemma |  |
| [`1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---`](1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---/README.md) | open | Unknown | T92 (2) | F04 | proof | lemma |  |
| [`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`](1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA/README.md) | open | Bell-like | T105 (2) | F04 | model | - |  |
| [`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`](1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/README.md) | open | Bell-like | T105 (2) | F04 | model | - |  |
| [`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`](1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC/README.md) | cryptid | Shift-overflow bouncer counter | T107 (2) | F08 | neither | orbit |  |
| [`1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`](1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC/README.md) | cryptid | Shift-overflow bouncer counter | T107 (2) | F08 | neither | orbit |  |
| [`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`](1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE/README.md) | cryptid | Cubic Mess | T125 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`](1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD/README.md) | cryptid | Cubic Mess | T125 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE`](1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE/README.md) | cryptid | Quadratic Mess | T127 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD`](1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD/README.md) | cryptid | Quadratic Mess | T127 (2) | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`](1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/README.md) | open | Bell-like | - | F04 | proof | orbit | halts-iff map in Lean |
| [`1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA`](1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA/README.md) | cryptid | Bell-like | - | F12 | neither | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA`](1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`](1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/README.md) | cryptid | Cubic Mess | - | F12 | hunt | - | DeepMind: map; thread: Hunt the BMO problem 8 machine further |
| [`1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`](1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE/README.md) | cryptid | Bell-like | - | F12 | neither | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`](1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/README.md) | cryptid | Quadratic Mess | - | F12 | proof | - | DeepMind: map |
| [`1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`](1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/README.md) | open | Bell-like | - | F04 | proof | - |  |
| [`1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---`](1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---/README.md) | cryptid | Cubic Mess | - | F12 | hunt | orbit | DeepMind: map; thread: Hunt for the halt of 1RB0LE_1LC1RA_1RA1LD |
| [`1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`](1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/README.md) | open | Bell-like | - | F04 | proof | - |  |
| [`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`](1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/README.md) | cryptid | Quadratic Mess | - | F01 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB`](1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`](1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/README.md) | cryptid | Cubic Mess | - | F12 | hunt | orbit | halts-iff map in Lean; DeepMind: map; thread: Continue the 1RB0RC_1LC1RE halt hunt |
| [`1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`](1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA/README.md) | cryptid | Bell-like | - | F12 | neither | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---`](1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---/README.md) | open | Bell-like | - | F04 | neither | - |  |
| [`1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`](1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB/README.md) | cryptid | Bell-like | - | F12 | neither | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`](1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD/README.md) | open | Bell-like | - | F04 | proof | - |  |
| [`1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/README.md) | open | Bell-like | - | F04 | proof | orbit |  |
| [`1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`](1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD/README.md) | cryptid | Cubic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`](1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/README.md) | open | Cubic Mess | - | F12 | hunt | orbit | DeepMind: reduction |
| [`1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD`](1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/README.md) | open | Bell-like | - | F04 | proof | - | DeepMind: acceleration |
| [`1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA`](1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/README.md) | cryptid | Bell-like | - | F01 | neither | orbit | DeepMind: map |
| [`1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD`](1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC`](1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC/README.md) | cryptid | Bell-like | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`](1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/README.md) | cryptid | Bell-like | - | F12 | neither | orbit | DeepMind: map |
| [`1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`](1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/README.md) | open | Shift-overflow counter | - | F03 | proof | - | DeepMind: map |
| [`1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD`](1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | DeepMind: map |
| [`1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC`](1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | DeepMind: map |
| [`1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA`](1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD`](1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/README.md) | open | Bell-like | - | F04 | neither | orbit | halts-iff map in Lean |
| [`1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC`](1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC/README.md) | cryptid | Cubic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`](1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA/README.md) | cryptid | Bell-like | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`](1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE/README.md) | cryptid | Chaotic Bell Class 3 | - | F07 | proof | orbit |  |
| [`1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC`](1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/README.md) | cryptid | Bell-like | - | F12 | neither | orbit | DeepMind: map |
| [`1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`](1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/README.md) | cryptid | Bell-like | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE`](1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE/README.md) | cryptid | Cubic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`](1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC/README.md) | cryptid | Bell-like | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`](1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/README.md) | cryptid | Quadratic Mess | - | F12 | proof | orbit | halts-iff map in Lean; DeepMind: map |
| [`1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA`](1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA/README.md) | open | Bell-like | - | F04 | proof | orbit | DeepMind: acceleration |
| [`1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/README.md) | open | Bell-like | - | F04 | proof | orbit |  |
| [`1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`](1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE/README.md) | cryptid | Cubic Mess | - | F12 | hunt | orbit | halts-iff map in Lean; DeepMind: map; thread: Hunt for the halt of 1RB1RF_0LC0RF |
| [`1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`](1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/README.md) | cryptid | Chaotic Bell Class 2 | - | F07 | neither | orbit | DeepMind: reduction |
| [`1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`](1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/README.md) | open | Bell-like | - | F04 | proof | - |  |

## The rest, by their 13 November family

No technique shared by several of these is in sight; they are listed so that every undecided machine has a place.

### F01 Periodic blocks driven by a bounded engine (rest) (34 machines)

**Now (9 December 2026).** Routes: hunt 3 · proof 20 · decode 11. Board: lemma 7 · orbit 11 · nearly 1. Threads: Prove the 10m/3 map's nested-remnant case.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`](1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md) | open | Bell-like | T13 (4) | F01 | proof | orbit |  |
| [`1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`](1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---/README.md) | open | Bell-like | T13 (4) | F01 | decode | orbit |  |
| [`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`](1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/README.md) | open | Bell-like | T13 (4) | F01 | proof | orbit | thread: Prove the 10m/3 map's nested-remnant case |
| [`1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`](1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/README.md) | open | Bell-like | T13 (4) | F01 | proof | orbit |  |
| [`1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---`](1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---/README.md) | open | Unknown | T18 (4) | F01 | proof | lemma |  |
| [`1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---`](1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---/README.md) | open | Unknown | T18 (4) | F01 | proof | lemma |  |
| [`1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---`](1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---/README.md) | open | Unknown | T18 (4) | F01 | proof | lemma |  |
| [`1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---`](1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---/README.md) | open | Unknown | T18 (4) | F01 | proof | lemma |  |
| [`1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC`](1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/README.md) | open | Bell-like | T29 (3) | F01 | hunt | - |  |
| [`1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB`](1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB/README.md) | open | Bell-like | T29 (3) | F01 | hunt | - |  |
| [`1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE`](1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE/README.md) | open | Bell-like | T29 (3) | F01 | hunt | - |  |
| [`1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA`](1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/README.md) | open | Unknown | T37 (3) | F01 | decode | - |  |
| [`1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE`](1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE/README.md) | open | Unknown | T37 (3) | F01 | decode | - |  |
| [`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`](1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/README.md) | open | Unknown | T37 (3) | F01 | decode | - |  |
| [`1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`](1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE/README.md) | open | Quadratic Mess | T49 (3) | F01 | proof | orbit |  |
| [`1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD`](1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/README.md) | open | Quadratic Mess | T49 (3) | F01 | proof | orbit |  |
| [`1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`](1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/README.md) | open | Quadratic Mess | T49 (3) | F01 | proof | orbit |  |
| [`1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`](1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/README.md) | open | Shift-overflow structural counter | T59 (2) | F01 | decode | - |  |
| [`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/README.md) | open | Shift-overflow structural counter | T59 (2) | F01 | proof | nearly |  |
| [`1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`](1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA/README.md) | open | Unknown | T75 (2) | F01 | proof | lemma |  |
| [`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB`](1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB/README.md) | open | Unknown | T75 (2) | F01 | decode | lemma |  |
| [`1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`](1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA/README.md) | open | Quadratic Mess | T85 (2) | F01 | proof | orbit |  |
| [`1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`](1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/README.md) | open | Quadratic Mess | T85 (2) | F01 | proof | orbit |  |
| [`1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`](1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---/README.md) | open | Shift-overflow structural counter | T86 (2) | F01 | decode | - |  |
| [`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`](1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---/README.md) | open | Shift-overflow structural counter | T86 (2) | F01 | decode | - |  |
| [`1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`](1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/README.md) | open | Quadratic Mess | T109 (2) | F01 | proof | - |  |
| [`1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`](1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC/README.md) | open | Quadratic Mess | T109 (2) | F01 | proof | - |  |
| [`1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA`](1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/README.md) | open | Bell-like | T122 (2) | F01 | decode | - |  |
| [`1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`](1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB/README.md) | open | Bell-like | T122 (2) | F01 | decode | - |  |
| [`1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`](1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD/README.md) | open | Spaghetti | - | F01 | proof | - |  |
| [`1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`](1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB/README.md) | open | Quadratic Mess | - | F01 | proof | orbit |  |
| [`1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`](1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/README.md) | open | Bell-like | - | F01 | decode | - |  |
| [`1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`](1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB/README.md) | open | Quadratic Mess | - | F01 | proof | orbit |  |
| [`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`](1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md) | open | Bouncer + Chaotic Edge | - | F01 | proof | lemma |  |

### F02 Clock-and-word and two-counter shift-overflow counters (rest) (11 machines)

**Now (9 December 2026).** Routes: model 1 · proof 10. Board: orbit 6. Threads: Write the far-end map for 1RB0LD_1LC1RE.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`](1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/README.md) | open | Shift-overflow counter | T14 (4) | F02 | proof | orbit |  |
| [`1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`](1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/README.md) | open | Shift-overflow counter | T62 (2) | F02 | proof | - |  |
| [`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`](1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/README.md) | open | Shift-overflow counter | T62 (2) | F02 | proof | - |  |
| [`1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`](1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD/README.md) | open | Shift-overflow counter | T65 (2) | F02 | proof | orbit |  |
| [`1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA`](1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/README.md) | open | Shift-overflow counter | - | F02 | proof | - |  |
| [`1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`](1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD/README.md) | open | Shift-overflow counter | - | F02 | proof | - |  |
| [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/README.md) | open | Shift-overflow counter | - | F02 | model | orbit | DeepMind: reduction |
| [`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`](1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/README.md) | open | Shift-overflow counter | - | F02 | proof | - | thread: Write the far-end map for 1RB0LD_1LC1RE |
| [`1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`](1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/README.md) | open | Shift-overflow counter | - | F02 | proof | orbit |  |
| [`1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`](1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md) | open | Shift-overflow counter | - | F02 | proof | orbit |  |
| [`1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---`](1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---/README.md) | open | Shift-overflow counter | - | F02 | proof | orbit |  |

### F03 Binary counters with markers, epochs and resets (rest) (8 machines)

**Now (9 December 2026).** Routes: proof 7 · decode 1. Board: lemma 2 · pair 2 · orbit 1 · nearly 2. Threads: Decode deep tapes of G11 and G12 machines.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`](1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/README.md) | open | Shift-overflow counter | T41 (3) | F03 | proof | pair |  |
| [`1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`](1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA/README.md) | open | Shift-overflow counter | T41 (3) | F03 | proof | pair |  |
| [`1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/README.md) | open | Shift-overflow counter | T129 (2) | F03 | proof | lemma |  |
| [`1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/README.md) | open | Shift-overflow counter | T129 (2) | F03 | proof | lemma |  |
| [`1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`](1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/README.md) | open | Shift-overflow counter | - | F03 | decode | - | thread: Decode deep tapes of G11 and G12 machines |
| [`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`](1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/README.md) | open | Shift-overflow counter | - | F03 | proof | orbit |  |
| [`1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`](1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/README.md) | open | Shift-overflow counter | - | F03 | proof | nearly |  |
| [`1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA`](1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/README.md) | open | Shift-overflow counter | - | F03 | proof | nearly |  |

### F06 Other block-list countdown counters (Skelet 1-like) (rest) (17 machines)

**Now (9 December 2026).** Routes: model 3 · proof 11 · decode 3. Board: orbit 4. Threads: Prove the Skelet 1-like fuel lemma.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`](1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---/README.md) | open | Skelet 1-like Class 1 | T16 (4) | F06 | proof | orbit |  |
| [`1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`](1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---/README.md) | open | Skelet 1-like Class 1 | T16 (4) | F06 | proof | orbit |  |
| [`1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`](1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/README.md) | open | Skelet 1-like Class 1 | T16 (4) | F06 | proof | orbit |  |
| [`1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`](1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/README.md) | open | Skelet 1-like Class 1 | T16 (4) | F06 | proof | orbit |  |
| [`1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`](1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/README.md) | open | Chaotic Ack-like Bell | T28 (3) | F06 | proof | - |  |
| [`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`](1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---/README.md) | open | Chaotic Ack-like Bell | T28 (3) | F06 | proof | - |  |
| [`1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---`](1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/README.md) | open | Skelet 1-like Class 1 | T28 (3) | F06 | proof | - |  |
| [`1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`](1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/README.md) | open | Skelet 1-like Class 1 | T40 (3) | F06 | decode | - |  |
| [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/README.md) | open | Skelet 1-like Class 1 | T52 (3) | F06 | proof | - | DeepMind: acceleration |
| [`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`](1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/README.md) | open | Skelet 1-like Class 1 | T52 (3) | F06 | decode | - |  |
| [`1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`](1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/README.md) | open | Skelet 1-like Class 1 | T52 (3) | F06 | proof | - |  |
| [`1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`](1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/README.md) | open | Skelet 1-like Class 1 | T72 (2) | F06 | model | - |  |
| [`1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF`](1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF/README.md) | open | Skelet 1-like Class 1 | T72 (2) | F06 | model | - |  |
| [`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`](1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/README.md) | open | Skelet 1-like Class 2 | T80 (2) | F06 | decode | - | thread: Prove the Skelet 1-like fuel lemma |
| [`1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`](1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/README.md) | open | Skelet 1-like Class 2 | T80 (2) | F06 | model | - |  |
| [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md) | open | Skelet 1-like Class 1 | T93 (2) | F06 | proof | - |  |
| [`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`](1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/README.md) | open | Skelet 1-like Class 1 | T93 (2) | F06 | proof | - |  |

### F07 Chaotic bells over block lists (rest) (22 machines)

**Now (9 December 2026).** Routes: hunt 2 · proof 12 · decode 8. Board: orbit 2 · nearly 2. Threads: Tie the 1010-sea mirror pair.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md) | open | Monotone list | T25 (3) | F07 | decode | - |  |
| [`1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`](1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/README.md) | open | Monotone list | T25 (3) | F07 | decode | - |  |
| [`1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---`](1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/README.md) | open | Monotone list | T25 (3) | F07 | decode | - |  |
| [`1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA`](1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA/README.md) | open | Chaotic Bell Class 2 | T26 (3) | F07 | proof | - |  |
| [`1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`](1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB/README.md) | open | Chaotic Bell Class 2 | T26 (3) | F07 | proof | - |  |
| [`1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC`](1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC/README.md) | open | Chaotic Bell Class 2 | T26 (3) | F07 | proof | - |  |
| [`1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`](1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md) | open | Chaotic Bell Class 3 | T33 (3) | F07 | proof | - |  |
| [`1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`](1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/README.md) | open | Chaotic Bell Class 3 | T33 (3) | F07 | proof | - |  |
| [`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`](1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/README.md) | open | Chaotic Bell Class 3 | T33 (3) | F07 | proof | nearly |  |
| [`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`](1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/README.md) | open | Chaotic Bell Class 1 | T42 (3) | F07 | decode | - |  |
| [`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`](1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC/README.md) | open | Chaotic Bell Class 1 | T42 (3) | F07 | decode | - |  |
| [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md) | open | Chaotic Bell Class 1 | T42 (3) | F07 | decode | - |  |
| [`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`](1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/README.md) | open | Bell eats counter | T48 (3) | F07 | proof | - |  |
| [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/README.md) | open | Bell eats counter | T48 (3) | F07 | proof | - |  |
| [`1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`](1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md) | open | Bell eats counter | T48 (3) | F07 | proof | - |  |
| [`1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`](1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/README.md) | open | Chaotic Bell Class 2 | T60 (2) | F07 | proof | orbit |  |
| [`1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`](1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/README.md) | open | Chaotic Bell Class 2 | T60 (2) | F07 | proof | orbit | thread: Tie the 1010-sea mirror pair |
| [`1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`](1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/README.md) | open | Chaotic Ack-like Bell | T68 (2) | F07 | hunt | - |  |
| [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/README.md) | open | Chaotic Ack-like Bell | T68 (2) | F07 | hunt | nearly |  |
| [`1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`](1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/README.md) | open | Monotone list | T89 (2) | F07 | decode | - |  |
| [`1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`](1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/README.md) | open | Monotone list | T89 (2) | F07 | decode | - |  |
| [`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`](1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/README.md) | open | Chaotic Bell Class 3 | - | F07 | proof | - |  |

### F08 Counter beside a chaotic edge or wall (rest) (26 machines)

**Now (9 December 2026).** Routes: hunt 1 · neither 4 · model 3 · proof 15 · decode 2. Board: lemma 5 · orbit 2 · nearly 2. Threads: Decode the defect-gas bouncers; Hunt the six-cell counter's S events; Write the irregular tokens' life-cycle table.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`](1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 | proof | lemma | thread: Decode the defect-gas bouncers |
| [`1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 | proof | lemma | thread: Decode the defect-gas bouncers |
| [`1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 | proof | - |  |
| [`1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`](1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/README.md) | open | Structural counter + chaotic edge | T12 (4) | F08 | proof | lemma | thread: Decode the defect-gas bouncers |
| [`1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`](1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 | proof | - |  |
| [`1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF`](1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 | proof | - |  |
| [`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`](1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 | proof | - |  |
| [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md) | open | Structural counter + chaotic edge | T21 (4) | F08 | proof | - |  |
| [`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`](1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/README.md) | open | Counter Class 2 | T30 (3) | F08 | neither | lemma | thread: Write the irregular tokens' life-cycle table |
| [`1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`](../bb6-1RB0LF_1RC0LB/README.md) | open | Counter Class 2 | T30 (3) | F08 | - | orbit |  |
| [`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF`](1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/README.md) | open | Counter Class 2 | T30 (3) | F08 | neither | orbit |  |
| [`1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`](1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC/README.md) | open | Shift-overflow bouncer counter | T41 (3) | F08 | hunt | - | thread: Hunt the six-cell counter's S events |
| [`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB/README.md) | open | Structural counter + chaotic edge | T102 (2) | F08 | decode | lemma | thread: Decode the defect-gas bouncers |
| [`1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF`](1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/README.md) | open | Bouncer + Chaotic Edge | T106 (2) | F08 | proof | - |  |
| [`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`](1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF/README.md) | open | Bouncer + Chaotic Edge | T106 (2) | F08 | model | - |  |
| [`1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`](1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD/README.md) | open | Bouncer + Chaotic Edge | T126 (2) | F08 | proof | - |  |
| [`1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`](1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB/README.md) | open | Bouncer + Chaotic Edge | T126 (2) | F08 | proof | - |  |
| [`1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`](1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/README.md) | open | Translated Counter | - | F08 | proof | nearly |  |
| [`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`](1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/README.md) | open | Translated Counter | - | F08 | proof | nearly |  |
| [`1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`](1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/README.md) | open | Bouncer + Chaotic Edge | - | F08 | decode | - |  |
| [`1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA`](1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/README.md) | open | Sync bouncer counter | - | F08 | model | - |  |
| [`1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`](1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/README.md) | open | Structural counter + chaotic edge | - | F08 | neither | - |  |
| [`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`](1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC/README.md) | open | Structural counter + chaotic edge | - | F08 | proof | - |  |
| [`1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`](1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/README.md) | open | Shift-overflow bouncer counter | - | F08 | model | - |  |
| [`1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`](1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/README.md) | open | Shift-overflow bouncer counter | - | F08 | neither | - |  |
| [`1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`](1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/README.md) | open | Bouncer + Chaotic Edge | - | F08 | proof | - |  |

### F09 Bouncers over lists of counters (rest) (10 machines)

**Now (9 December 2026).** Routes: neither 1 · model 1 · proof 1 · decode 7. Board: lemma 1 · nearly 1. Threads: none.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE`](1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE/README.md) | open | Unknown | T61 (2) | F09 | decode | - |  |
| [`1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC`](1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC/README.md) | open | Unknown | T61 (2) | F09 | decode | - |  |
| [`1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`](1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/README.md) | open | Unknown | T73 (2) | F09 | neither | - |  |
| [`1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`](1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/README.md) | open | Unknown | T73 (2) | F09 | proof | - |  |
| [`1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`](1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/README.md) | open | Unknown | T74 (2) | F09 | decode | - |  |
| [`1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`](1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/README.md) | open | Unknown | T74 (2) | F09 | decode | - |  |
| [`1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`](1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/README.md) | open | Unknown | - | F09 | decode | - |  |
| [`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`](1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/README.md) | open | Unknown | - | F09 | decode | lemma |  |
| [`1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`](1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/README.md) | open | Unknown | - | F09 | decode | - |  |
| [`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`](1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/README.md) | open | Unknown | - | F09 | model | nearly |  |

### F10 Block-splitting 'mess' machines (rest) (38 machines)

**Now (9 December 2026).** Routes: hunt 1 · neither 7 · model 2 · proof 23 · decode 3. Board: orbit 23. Threads: Hunt the four block-halving maps; Decode the hole-wandering block triple; Extend the F10 list-map hunt; Resume the G two-way hunt; Run the 2^44 event map for 1RB1LD_0RC0RF.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`](1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/README.md) | open | Cubic Mess | T78 (2) | F10 | proof | - |  |
| [`1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`](../bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/README.md) | open | Cubic Mess | T78 (2) | F10 | - | - |  |
| [`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`](1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA/README.md) | open | Quadratic Mess | T81 (2) | F10 | proof | orbit |  |
| [`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`](1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/README.md) | open | Quadratic Mess | T81 (2) | F10 | proof | orbit |  |
| [`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`](1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/README.md) | open | Quadratic Mess | T87 (2) | F10 | proof | orbit |  |
| [`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`](1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/README.md) | open | Quadratic Mess | T87 (2) | F10 | proof | - | DeepMind: acceleration |
| [`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`](1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA/README.md) | open | Quadratic Mess | T104 (2) | F10 | decode | - |  |
| [`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`](1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA/README.md) | open | Quadratic Mess | T104 (2) | F10 | decode | - |  |
| [`1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`](../bb6-holdout/README.md) | open | Cubic Mess | T110 (2) | F10 | - | - |  |
| [`1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`](1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/README.md) | open | Cubic Mess | T110 (2) | F10 | proof | orbit |  |
| [`1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`](1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB/README.md) | open | Cubic Mess | T118 (2) | F10 | neither | orbit | thread: Hunt the four block-halving maps |
| [`1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB`](1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB/README.md) | open | Cubic Mess | T118 (2) | F10 | neither | orbit | DeepMind: acceleration; thread: Hunt the four block-halving maps |
| [`1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA`](1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA/README.md) | open | Cubic Mess | - | F10 | model | - | DeepMind: acceleration |
| [`1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`](1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/README.md) | open | Cubic Mess | - | F10 | proof | - |  |
| [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/README.md) | open | Cubic Mess | - | F10 | proof | orbit | thread: Decode the hole-wandering block triple |
| [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE/README.md) | open | Cubic Mess | - | F10 | proof | orbit | thread: Decode the hole-wandering block triple |
| [`1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`](1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB/README.md) | open | Cubic Mess | - | F10 | proof | orbit | thread: Decode the hole-wandering block triple |
| [`1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD`](1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD/README.md) | open | Cubic Mess | - | F10 | proof | orbit | DeepMind: reduction |
| [`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`](1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/README.md) | open | Cubic Mess | - | F10 | proof | - |  |
| [`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`](1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/README.md) | open | Cubic Mess | - | F10 | proof | orbit | DeepMind: acceleration |
| [`1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`](1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---/README.md) | open | Cubic Mess | - | F10 | model | orbit |  |
| [`1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`](1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB/README.md) | open | Quadratic Mess | - | F10 | proof | orbit | DeepMind: acceleration; thread: Resume the G two-way hunt |
| [`1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`](1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/README.md) | open | Quadratic Mess | - | F10 | proof | - |  |
| [`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`](1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA/README.md) | open | Cubic Mess | - | F10 | neither | orbit | DeepMind: acceleration; thread: Extend the F10 list-map hunt |
| [`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`](1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA/README.md) | open | Cubic Mess | - | F10 | neither | orbit | DeepMind: acceleration; thread: Extend the F10 list-map hunt |
| [`1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`](1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC/README.md) | open | Cubic Mess | - | F10 | neither | orbit | thread: Hunt the four block-halving maps |
| [`1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB`](1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/README.md) | open | Quadratic Mess | - | F10 | proof | orbit |  |
| [`1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`](1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF/README.md) | open | Cubic Mess | - | F10 | proof | orbit | thread: Run the 2^44 event map for 1RB1LD_0RC0RF |
| [`1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`](1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/README.md) | open | Quadratic Mess | - | F10 | decode | - |  |
| [`1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB`](1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB/README.md) | open | Cubic Mess | - | F10 | hunt | orbit | DeepMind: reduction |
| [`1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`](1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/README.md) | open | Cubic Mess | - | F10 | proof | orbit | DeepMind: reduction |
| [`1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA`](1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA/README.md) | open | Cubic Mess | - | F10 | neither | orbit | thread: Hunt the four block-halving maps |
| [`1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`](../bb6-1RB1RA_1LC1LD/README.md) | open | Cubic Mess | - | F10 | proof | - |  |
| [`1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`](1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/README.md) | open | Cubic Mess | - | F10 | proof | - |  |
| [`1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`](../bb6-1RB1RA_1RC1LB/README.md) | open | Cubic Mess | - | F10 | proof | orbit | DeepMind: acceleration |
| [`1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`](1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF/README.md) | open | Cubic Mess | - | F10 | proof | orbit | DeepMind: reduction |
| [`1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`](1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/README.md) | open | Cubic Mess | - | F10 | neither | - |  |
| [`1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC`](1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/README.md) | open | Cubic Mess | - | F10 | proof | - |  |

### F11 Defect gases, particle seas and cellular-automaton zones (rest) (35 machines)

**Now (9 December 2026).** Routes: neither 6 · model 5 · proof 10 · decode 15. Board: lemma 8 · orbit 4 · nearly 1. Threads: Prove the zone never reaches the right end; Tie the 1010-sea mirror pair.
**Now (9 December 2026).** Routes: hunt 1 · neither 6 · model 5 · proof 11 · decode 14. Board: lemma 8 · orbit 4 · nearly 1. Threads: Prove the zone never reaches the right end; Tie the 1010-sea mirror pair.
**Now (9 December 2026).** Routes: neither 6 · model 4 · proof 10 · decode 15. Board: lemma 8 · orbit 4 · nearly 1. Threads: Prove the zone never reaches the right end; Tie the 1010-sea mirror pair.

| machine | standing | community class | table set | 13 Nov family | route | board | notes |
|---|---|---|---|---|---|---|---|
| [`1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`](1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF/README.md) | open | Unknown | T27 (3) | F11 | decode | - |  |
| [`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`](1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/README.md) | open | Unknown | T27 (3) | F11 | decode | - |  |
| [`1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`](1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/README.md) | open | Unknown | T27 (3) | F11 | decode | - |  |
| [`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`](1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/README.md) | open | Unknown | T39 (3) | F11 | model | - |  |
| [`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`](1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/README.md) | open | Unknown | T39 (3) | F11 | decode | - |  |
| [`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`](1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/README.md) | open | Unknown | T39 (3) | F11 | model | - |  |
| [`1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`](1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/README.md) | open | Unknown | T53 (3) | F11 | model | orbit |  |
| [`1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`](1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---/README.md) | open | Unknown | T53 (3) | F11 | proof | orbit |  |
| [`1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`](1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC/README.md) | open | Unknown | T53 (3) | F11 | model | orbit |  |
| [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) | open | Spaghetti | T54 (3) | F11 | decode | - |  |
| [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`](1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/README.md) | open | Spaghetti | T54 (3) | F11 | decode | - |  |
| [`1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD`](1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/README.md) | open | Spaghetti | T54 (3) | F11 | decode | - |  |
| [`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`](1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/README.md) | open | Unknown | T58 (2) | F11 | decode | - |  |
| [`1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`](1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/README.md) | open | Unknown | T58 (2) | F11 | proof | - |  |
| [`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`](1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/README.md) | open | Unknown | T90 (2) | F11 | decode | lemma |  |
| [`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`](1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/README.md) | open | Unknown | T90 (2) | F11 | decode | lemma |  |
| [`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`](1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/README.md) | open | Unknown | T94 (2) | F11 | decode | - | thread: Tie the 1010-sea mirror pair |
| [`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/README.md) | open | Unknown | T102 (2) | F11 | neither | - |  |
| [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/README.md) | open | Spaghetti | T115 (2) | F11 | neither | - |  |
| [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA`](1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA/README.md) | open | Spaghetti | T115 (2) | F11 | neither | - |  |
| [`1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`](1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | proof | lemma |  |
| [`1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`](1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA/README.md) | open | Unknown | - | F11 | neither | - |  |
| [`1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`](1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/README.md) | open | Spaghetti | - | F11 | proof | - |  |
| [`1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`](1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/README.md) | open | Spaghetti | - | F11 | decode | - |  |
| [`1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`](1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | proof | - |  |
| [`1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---`](1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/README.md) | open | Spaghetti | - | F11 | decode | - |  |
| [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/README.md) | open | Unknown | - | F11 | proof | lemma | DeepMind: acceleration |
| [`1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`](1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF/README.md) | open | Unknown | - | F11 | decode | - |  |
| [`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`](1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | neither | lemma |  |
| [`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/README.md) | open | Spaghetti | - | F11 | proof | lemma |  |
| [`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`](1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/README.md) | open | Spaghetti | - | F11 | proof | nearly |  |
| [`1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`](1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | proof | orbit | DeepMind: acceleration; thread: Prove the zone never reaches the right end |
| [`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/README.md) | open | Spaghetti | - | F11 | proof | lemma |  |
| [`1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`](1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | neither | lemma |  |
| [`1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`](1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/README.md) | open | Chaotic 1dCA-like in bouncer | - | F11 | proof | - | DeepMind: acceleration |

## Decided since 21 November 2026

Machines undecided in the 21 November 2026 ranking that are decided now, by the family they were in.

| machine | family then | standing now |
|---|---|---|
| [`1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC`](1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC/README.md) | F01 | decided by a compiled outside proof |
| [`1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`](1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---/README.md) | F01 | decided by a compiled outside proof |
| [`1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE`](1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE/README.md) | F01 | decided by a compiled outside proof |
| [`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`](1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/README.md) | F01 | decided here (Lean) |
| [`1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`](1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/README.md) | F01 | decided here (Lean) |
| [`1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA`](1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA/README.md) | F01 | decided by a compiled outside proof |
| [`1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`](1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/README.md) | F01 | decided by a compiled outside proof |
| [`1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`](1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/README.md) | F02 | decided by a compiled outside proof |
| [`1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`](1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/README.md) | F02 | decided by a compiled outside proof |
| [`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`](1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/README.md) | F02 | decided by a compiled outside proof |
| [`1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`](1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/README.md) | F02 | decided by a compiled outside proof |
| [`1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`](1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/README.md) | F02 | decided by a compiled outside proof |
| [`1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`](1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---/README.md) | F02 | decided by a compiled outside proof |
| [`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`](1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/README.md) | F02 | decided by a compiled outside proof |
| [`1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF`](1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF/README.md) | F02 | decided by a compiled outside proof |
| [`1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF`](1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/README.md) | F02 | decided by a compiled outside proof |
| [`1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`](1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/README.md) | F02 | decided by a compiled outside proof |
| [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE`](1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/README.md) | F02 | decided by a compiled outside proof |
| [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`](1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE/README.md) | F02 | decided by a compiled outside proof |
| [`1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`](1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/README.md) | F06 | decided by a compiled outside proof |
| [`1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE`](1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE/README.md) | F06 | decided by a compiled outside proof |
| [`1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`](1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB/README.md) | F06 | decided by a compiled outside proof |
| [`1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---`](1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---/README.md) | F07 | decided by a compiled outside proof |
| [`1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF`](1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF/README.md) | F07 | decided by a compiled outside proof |
| [`1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC`](1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC/README.md) | F07 | decided by a compiled outside proof |
| [`1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD`](1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA`](1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---`](1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA`](1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC`](1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`](1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---`](1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/README.md) | F08 | decided by a trusted computation |
| [`1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF`](1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`](1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/README.md) | F08 | decided by a trusted computation |
| [`1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB`](1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB/README.md) | F08 | decided by a compiled outside proof |
| [`1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`](1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/README.md) | F08 | decided by a compiled outside proof |
| [`1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC`](1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC/README.md) | F09 | decided by a compiled outside proof |
| [`1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---`](1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---/README.md) | F09 | decided by a compiled outside proof |
| [`1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`](1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE/README.md) | F10 | decided by a trusted computation |
| [`1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`](1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/README.md) | F11 | decided here (Lean) |
| [`1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF`](1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF/README.md) | F11 | decided by a compiled outside proof |
| [`1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`](1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/README.md) | F11 | decided by a compiled outside proof |
| [`1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE`](1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE/README.md) | F11 | decided by a compiled outside proof |
| [`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`](1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/README.md) | F11 | decided by a compiled outside proof |
| [`1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD`](1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/README.md) | F11 | decided by a compiled outside proof |
| [`1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`](1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/README.md) | F11 | decided here (Lean) |
| [`1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/README.md) | F11 | decided here (Lean) |
| [`1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`](1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/README.md) | F11 | decided by a trusted computation |
| [`1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---`](1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---/README.md) | F11 | decided by a compiled outside proof |
| [`1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA`](1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA/README.md) | F11 | decided by a compiled outside proof |
| [`1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB`](1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB/README.md) | R02 | decided by a compiled outside proof |
| [`1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`](1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/README.md) | R02 | decided by a compiled outside proof |
| [`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`](1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/README.md) | R02 | decided by a compiled outside proof |
| [`1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`](1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---/README.md) | R02 | decided by a compiled outside proof |
| [`1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`](1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---/README.md) | R02 | decided by a compiled outside proof |
| [`1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB`](1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB/README.md) | R02 | decided by a compiled outside proof |
| [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`](1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/README.md) | R04 | decided by a compiled outside proof |
| [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md) | R04 | decided by a compiled outside proof |
| [`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md) | R04 | decided by a compiled outside proof |
| [`1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`](1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md) | R04 | decided by a compiled outside proof |
| [`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`](1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/README.md) | R05 | decided here (Lean) |
| [`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`](1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/README.md) | R15 | decided by a trusted computation |
| [`1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`](1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/README.md) | R15 | decided by a compiled outside proof |
| [`1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---`](1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/README.md) | R15 | decided by a compiled outside proof |
| [`1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`](1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/README.md) | R15 | decided by a compiled outside proof |
| [`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md) | R15 | decided here (Lean) |
| [`1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---`](1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/README.md) | R15 | decided here (Lean) |
| [`1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC`](1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/README.md) | R15 | decided by a compiled outside proof |
| [`1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---`](1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---/README.md) | R15 | decided here (Lean) |
| [`1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`](1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF/README.md) | R15 | decided by a trusted computation |
| [`1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`](1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA/README.md) | R15 | decided by a trusted computation |
| [`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`](1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/README.md) | R15 | decided here (Lean) |
| [`1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC`](1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC/README.md) | R15 | decided by a trusted computation |
| [`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`](1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/README.md) | R15 | decided by a compiled outside proof |
| [`1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`](1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/README.md) | R15 | decided here (Lean) |
| [`1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`](1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/README.md) | R15 | decided here (Lean) |
| [`1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF`](1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/README.md) | R15 | decided by a trusted computation |
