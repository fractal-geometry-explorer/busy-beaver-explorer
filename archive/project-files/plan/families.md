# Family plan for the open BB(6) holdouts (13 Nov 2026)

556 of the 608 machines are still open and in nobody's proof. Left out: our 5 non-halting proofs, the 46 machines with a Rocq proof in an open busycoq pull request (one is also ours), 1RB0LE_1RC1RE… (merged in busycoq) and 1RB0RE_1LC0LB… (Chilczuk's proof).

How the families were made: every machine got a first label from the community tracker's class and our own one-line description (`status.json`), then machines related by `holdouts/related.json` (same table from another start, same run, slowed copy, same tapes; from the RELATED-1 patch) were pulled into one family, so that one law can serve all of them. 51 machines moved for that reason; the "moved from" column says where they would otherwise be. The labels are a first sort, not results.

Families are ranked by how likely a thread is to decide machines there.

| rank | family | open machines | same-table sets | main lead |
|---|---|---|---|---|
| 1 | F01 Periodic blocks driven by a bounded engine (closed-set candidates) | 56 | 17 | closed-set search with the verified checker |
| 2 | F02 Clock-and-word and two-counter shift-overflow counters | 51 | 13 | three machines share tapes with PR59 halting proofs; PR48 method |
| 3 | F03 Binary counters with markers, epochs and resets | 30 | 4 | PR57/PR58 wall invariant for siblings |
| 4 | F04 Collatz-like bells with a tail, prefix or stack | 48 | 13 | "does any class halt" test, big-integer orbits |
| 5 | F05 Nested block counter with a shared core table | 45 | 12 | one invariant on the shared core |
| 6 | F06 Other block-list countdown counters (Skelet 1-like) | 45 | 12 | exact macro simulators per table |
| 7 | F07 Chaotic bells over block lists | 53 | 14 | one epoch law for the 6j+1 table set |
| 8 | F08 Counter beside a chaotic edge or wall | 50 | 13 | zone-only closure |
| 9 | F09 Bouncers over lists of counters, not yet classified | 22 | 4 | classify, then hand over |
| 10 | F10 Block-splitting "mess" machines | 42 | 4 | finish block maps |
| 11 | F11 Defect gases, particle seas and cellular-automaton zones | 66 | 11 | CTL on a few, else park |
| 12 | F12 Cryptids and "probviously" halting machines (parked) | 48 | 3 | parked |

## F01. Periodic blocks driven by a bounded engine (closed-set candidates) (56 machines)

**Shared mechanism.** The tape at checkpoints is a few unbounded periodic blocks (`w^N`, `u^M`) plus a short zone or tail that behaves like a finite-state engine: sweeps move words from one block to the other, and when a block runs out a "reset" rebuilds it. Includes the sweeping transducers of G09, the two-region bouncers of G08 and G10, the drain/copy and level machines, and every candidate named in `tracker/chilczuk-method-candidates.md`. Machines that only share a table with one of these are kept here too (see the "moved from" column), because the proved sweep rules carry over.

**Prior work.** Our two G09 non-halting proofs (1RB0RC_0RC1RC… and 1RB0RD_1RC0LF…) came from this shape by closed-set search with a verified checker, in Lean and in Coq; the two G08 proofs are phase machines of a similar kind. Tools: `holdouts/1RB0RD_1RC0LF_…/py/closure/` (accel.py, closure.py, validate.py with mutation tests), the Lean replay in `holdouts/1RB0RC_0RC1RC_…/lean/{Exec,Classes}.lean`, the Coq executor `busycoq/lib/SymExecN.v`. Notes: `g09-screen/notes.md` (which of 17 machines fit), `g09-transfer`, `g09-drain-copy-1/2`, `g09-blocksea`, `g09-absorb-traverse`, `g09-resets`, `g09-ternary`, `repo/wip/closedset-18397-179721/NOTES.md`. Attempts that did not close: 1RB1RD_1RC1LD… (tails keep growing past 293,000 forms), 1RB1LD_0RC1RC… (zone grows with all remainders), 1RB1LC_1RC0RF… (G06-19: a halting class exists on the second level, so it is Collatz-like). Old groups: G01 (1), G02 (5), G03 (6), G04 (2), G05 (2), G06 (6), G07 (3), G08 (10), G09 (14), G10 (7).

**Next attack.** Run the cheap test first on every member: symbolic engine from each remainder class, ask whether any class halts. Order: (1) 1RB0LA_1RC0RE_0LD0RF… (both regimes already in Lean, only the transitions and closure missing); (2) the pair 1RB0RF_0LC---… / 1RB1RE_1RC0RF… with the extra "family" count for the clean zone and the doubling cascade; (3) the block-sea trio (one table, three starts: one closure engine, three runs); (4) 1RB0RD_1LC0RA_1LA0LB… and 1RB0LE_1RC1RF… with one extra symbolic count; (5) the remaining transducers of G09 whose tail set looked bounded in the screen. For anything that closes, replay through the existing Lean/Coq executor instead of writing a new proof.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | 71717 | G02 | T08 | Shift-overflow structural counter | bouncer of 8-cell words + separator counter | moved from F06 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | 149064 | G05 | T08 | Shift-overflow structural counter | bouncer over a counter of grouped runs | moved from F06 |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | 87823 | G04 | T08 | Shift-overflow structural counter | self-similar word (not analysed) | moved from F06 |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | 89727 | G03 | T08 | Shift-overflow structural counter | two periodic regions converting into each other |  |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | 91503 | G08 | T102 | Bell-like | bouncer with reservoir and right-end eater, cycles growing about 8x |  |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | 180438 | G09 | T102 | Bell-like | level machine with a binary counter (nested drain/copy) |  |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | 46435 | G09 | T102 | Bell-like | nested drain/copy counter |  |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | 176216 | G03 | T109 | Bell-like | Collatz-like (phases growing by about 4/3, with a changing tail) | moved from F04 |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | 18397 | G03 | T109 | Bell-like | counter eating a block, rebuilt about 4/3 larger |  |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | 10442 | G06 | T111 | Quadratic Mess | nested counter: block of ones <-> copies of 01, an inner tripling counter, recursive E-p… | moved from F10 |
| `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` | 8002 | G10 | T111 | Quadratic Mess | self-similar drain (nested ternary counter) | moved from F10; tracker: others have worked on it or discussed it. close to a known machine with 3 entries changed. built tapes halt at specific values tied to the machine's own orbit |
| `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` | 95029 | G10 | T111 | Quadratic Mess | two-region bouncer with a Collatz-like reset |  |
| `1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD---` | 179725 | G09 | T112 | Quadratic Mess | nested crossing counter |  |
| `1RB1RE_1LC0RA_1LA0LD_1LB0LF_0RB0LE_0LA---` | 48016 | G09 | T112 | Quadratic Mess | nested crossing counter |  |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF` | 99431 | G10 | T113 | Unknown | growing periodic block inside an irregular list | moved from F11 |
| `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF` | 83242 | G09 | T113 | Unknown | sweeping transducer: a sweep rewrites the tape into a second form and the next sweep rew… |  |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF` | 36364 | G09 | T113 | Unknown | sweeping transducer: a sweep rewrites the tape into a second form and the next sweep rew… |  |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` | 63327 | G08 | T113 | Unknown | two-sided bouncer with several periodic regions (hierarchical counter) | moved from F09 |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | 132972 | G08 | T120 | Unknown | bouncer over an irregular sequence of words | moved from F11 |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | 127908 | G09 | T120 | Unknown | sweeping transducer over period-5 words |  |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | 88925 | G09 | T120 | Unknown | sweeping transducer over period-5 words |  |
| `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC` | 76289 | G08 | T19 | Unknown | bouncer with a chaotic middle zone, words 0001 / 0001111 / 0111111 | moved from F11 |
| `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` | 33448 | G08 | T19 | Unknown | two periodic regions with a working boundary (zig-zag), period 26 on the left |  |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | 145615 | G02 | T37 | Bell-like | Collatz-like map m → 10m/3 (three residues) | moved from F04 |
| `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` | 78977 | G04 | T37 | Bell-like | collatz-like nested counter | moved from F04 |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | 47099 | G05 | T37 | Bell-like | multi-level counter (a stack of 1^n (01)^m levels) |  |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | 116343 | G07 | T37 | Bell-like | nested run counter, x10/3 per epoch (mod-3 branching) |  |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | 100726 | G08 | T47 | Quadratic Mess | two-sided bouncer, words 1000 / 0001, phases that roughly triple |  |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | 163738 | G08 | T47 | Quadratic Mess | two-sided bouncer, words 1111 / 1000, a few counters in epochs | moved from F10 |
| `1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---` | 156554 | G09 | T50 | Unknown | bouncer with drifting defects | moved from F11 |
| `1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---` | 92022 | G09 | T50 | Unknown | bouncer with drifting defects | moved from F11 |
| `1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---` | 67840 | G09 | T50 | Unknown | conveyor between a left engine and a right-end reader |  |
| `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` | 10690 | G08 | T50 | Unknown | two-sided bouncer, a queue of counters in the word 100 | moved from F09 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` | 44840 | G01 | T52 | Chaotic Bell Class 3 | Two-phase list sweeper: a countdown block feeding a tail of (10)^3 blocks, then a left-g… | moved from F07 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` | 95984 | G02 | T52 | Chaotic Bell Class 3 | block list + bouncer | moved from F07 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` | 93459 | G10 | T52 | Chaotic Bell Class 3 | bouncer with a draining block and rebuilds |  |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | 4608 | G02 | T52 | Chaotic Bell Class 3 | nested counter + bouncer |  |
| `1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE` | 125689 | G08 | T55 | Bouncer + Chaotic Edge | growing periodic part fed by an irregular region of bounded size | moved from F08 |
| `1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA` | 144461 | G09 | T55 | Bouncer + Chaotic Edge | sweeping transducer: period-10 background with a growing clean zone |  |
| `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` | 39050 | G02 | T77 | Quadratic Mess | multi-register linear phases (w = 1111110 and 1-runs) | moved from F10 |
| `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` | 92170 | G07 | T77 | Quadratic Mess | nested counters with growth about 15/7, halting only at the right edge |  |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | 147121 | G06 | T80 | Chaotic Ack-like Bell | doubling phases on a growing junk tape | moved from F07 |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | 49956 | G06 | T80 | Chaotic Ack-like Bell | sweeping transducer on a block word; doubling chain at the left end proved, the rest und… |  |
| `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` | 124153 | G08 | T87 | Unknown | bouncer over runs of 01 with a growing and shrinking end block | moved from F09 |
| `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | 107251 | G09 | T87 | Unknown | sweeping transducer: period-11 background with a growing clean zone |  |
| `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` | 44531 | G03 | T92 | Skelet 1-like Class 1 | base-4 counter with timers | moved from F06 |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | 19219 | G06 | T92 | Skelet 1-like Class 1 | block-list countdown with base-4 separators | moved from F06 |
| `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | 157488 | G06 | T92 | Skelet 1-like Class 1 | block-list countdown with base-4 separators | moved from F06 |
| `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | 110862 | G03 | T92 | Skelet 1-like Class 1 | two periodic regions converting into each other |  |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 179721 | G03 |  | Bell-like | 3/2 bouncer with a defect zone |  |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | 134427 | G10 |  | Quadratic Mess | Collatz-like: blocks split 1:3 by quarters |  |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | 170561 | G10 |  | Quadratic Mess | Collatz-like: blocks split 1:3 by quarters |  |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | 120990 | G09 |  | Spaghetti | sweeping transducer: period-7 background with a growing clean zone |  |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | 66813 | G06 |  | Bell-like | two blocks trading words, with resets (nested; a halting class exists on the second level) | cryptid (tracker) |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | 165234 | G10 |  | Quadratic Mess | two-region bouncer with a Collatz-like reset | cryptid (tracker) |
| `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | 151599 | G07 |  | Bouncer + Chaotic Edge | zig-zag block converter feeding a growing irregular region |  |

## F02. Clock-and-word and two-counter shift-overflow counters (51 machines)

**Shared mechanism.** A unary or periodic "clock" block grows by a fixed amount per round while a binary (or base 3/2) word next to it is rewritten by excursions of length 2^k; halting needs the word and the clock to meet in one exact configuration. The tracker's "Shift-overflow counter" class. The old G11/G12 split cut through 12 shared tables (for example the clock-and-word machines of G11 and the "word with two counters" machines of G12 are the same tables from other starts), so they are joined here.

**Prior work.** G11: 40 and 60 event rules proved for all sizes on two machines (G11-15), families G11-H/T/X/Y. G12: macro map with a proved bound for 1RB0RF_1LC1RE… and partial maps for five sisters (G12-17). busycoq PR48 proves a clock-and-word machine (1RB0RA_1RC0LC…) non-halting and PR59 proves three machines of the G11-Y table **halt**; the three open machines tagged as related to them below show the same tapes for most of a 10^7-step run. Old groups: G11 (36), G12 (15).

**Next attack.** (1) The three open G11-Y machines: follow PR59's halting argument, accelerate to the same halting configuration or find where the runs part. (2) Read PR48 and PR50/PR53 (`busycoq-prs/48,50,53`) and port the invariant to the other clock-and-word tables: one law per table covers 2 to 4 machines. (3) For the rest, the G09 closure engine with the word as a finite tail class and the clock free.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | 162010 | G12 | T01 | Shift-overflow counter | Bursts of left visits (1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_ family) | moved from F03 |
| `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | 33818 | G12 | T01 | Shift-overflow counter | Bursts of left visits (1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_ family) | moved from F03 |
| `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | 130321 | G11 | T01 | Shift-overflow counter | G11-X nested counter transfers (1RB---_0LC0RB) |  |
| `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | 128426 | G11 | T01 | Shift-overflow counter | G11-X nested counter transfers (1RB---_0LC0RB) |  |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | 22247 | G11 | T10 | Shift-overflow counter | two-word sweeper |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | 64715 | G11 | T10 | Shift-overflow counter | two-word sweeper |  |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | 98843 | G11 | T106 | Shift-overflow counter | clock and word map (block grows by 4, right end) |  |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | 44966 | G11 | T106 | Shift-overflow counter | clock and word map (block grows by 4, right end) |  |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | 9074 | G12 | T106 | Shift-overflow counter | counter in a unary block, sweeping a change through a word | moved from F03 |
| `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | 20489 | G12 | T106 | Shift-overflow counter | two-level block counter (fast tail, walkers in a list of 1-mod-4 blocks, rebuilds) | moved from F03 |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | 43527 | G11 | T115 | Shift-overflow counter | blocks of 3m+2 ones, binary clock |  |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | 27795 | G12 | T115 | Shift-overflow counter | two-level block counter (fast tail of 2s, walker in a list of 5s, rebuilds) | moved from F03 |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | 98225 | G12 | T116 | Shift-overflow counter | G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- | moved from F03 |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | 140108 | G11 | T116 | Shift-overflow counter | separator counter |  |
| `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---` | 22262 | G12 | T118 | Shift-overflow counter | G12 word with two counters, 1RB?RF_1RC0RA_1LD1RB_1LE0LD_?L?0LB_0RB--- | moved from F03 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | 131953 | G11 | T118 | Shift-overflow counter | clock and word map (block grows by 2, the word is rewritten by 2^k excursions) |  |
| `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---` | 113824 | G12 | T118 | Shift-overflow counter | two-level counter on odd blocks (fast tail, leftward carry, full rewrites) | moved from F03 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | 74449 | G11 | T14 | Shift-overflow counter | clock and word map (block grows by 3) |  |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | 21606 | G11 | T14 | Shift-overflow counter | ones-runs and zero-gaps, two-way list |  |
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | 173741 | G12 | T15 | Shift-overflow counter | Carry system: binary counters in 4-cell digits (left) and 3-cell digits (right), halting… | moved from F03; related to 3 decided machines 1RB0LB_0RC0LD_1LD1RE_0LA0RF_… (PR59 halts (Alk)) |
| `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` | 28035 | G11 | T15 | Shift-overflow counter | G11-Y two counters (1RB0LB_0RC0LD and relatives) | related to 3 decided machines 1RB0LB_0RC0LD_1LD1RE_0LA0RF_… (PR59 halts (Alk)) |
| `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | 112145 | G11 | T15 | Shift-overflow counter | G11-Y two counters (1RB0LB_0RC0LD and relatives) | related to 3 decided machines 1RB0LB_0RC0LD_1LD1RE_0LA0RF_… (PR59 halts (Alk)) |
| `1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---` | 32161 | G11 | T16 | Shift-overflow counter | G11-Y two counters (1RB0LB_0RC0LD and relatives) |  |
| `1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---` | 60498 | G11 | T16 | Shift-overflow counter | G11-Y two counters (1RB0LB_0RC0LD and relatives) |  |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | 122751 | G11 | T35 | Shift-overflow counter | G11-T base 2 and base 3 (1RB0LD_0LC0RE) |  |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` | 139516 | G11 | T35 | Shift-overflow counter | two-ended counter, (10)^n left / 110 digits right |  |
| `1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF` | 111363 | G12 | T42 | Shift-overflow counter | One machine and its shadow, 3-cell binary counters (G12 family 3a) | moved from F03 |
| `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF` | 72232 | G12 | T42 | Shift-overflow counter | One machine and its shadow, 3-cell binary counters (G12 family 3a) | moved from F03 |
| `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` | 51101 | G12 | T42 | Shift-overflow counter | One machine and its shadow, 3-cell binary counters (G12 family 3a) | moved from F03 |
| `1RB0LE_0LC0RB_1RD1LD_1RA1LF_0LB1LE_---1LB` | 38215 | G11 | T42 | Shift-overflow counter | clock and word map (block grows by 3 at the left end) |  |
| `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` | 39952 | G12 | T81 | Shift-overflow counter | Binary counter with rounds of growing width, nested in slower counters (exp/exp) | moved from F03 |
| `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` | 133770 | G11 | T81 | Shift-overflow counter | blocks of 4m+1 ones, binary clock |  |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 29824 | G12 | T84 | Shift-overflow counter | G12 word with two counters, 1RB?RF_1RC0RA_1LD1RB_1LE0LD_?L?0LB_0RB--- | moved from F03 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | 130046 | G11 | T84 | Shift-overflow counter | clock and word map (block grows by 2, the word is rewritten by 2^k excursions) |  |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | 155590 | G11 | T84 | Shift-overflow counter | clock and word map (block grows by 2, the word is rewritten by 2^k excursions) |  |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | 37401 | G12 | T84 | Shift-overflow counter | two-level counter on odd blocks (fast tail, leftward carry, full rewrites) | moved from F03 |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | 125234 | G11 |  | Shift-overflow counter | 10 and 1110 words, two-ended |  |
| `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` | 3919 | G11 |  | Shift-overflow counter | G11-H base 3/2 (1RB0LA_0RC---) |  |
| `1RB0RA_0RC0LE_1LC0LD_1RA1LF_---1LD_1LD1LB` | 65692 | G11 |  | Shift-overflow counter | clock and word map (block grows by 2, the word is rewritten by 2^k excursions) |  |
| `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` | 25604 | G11 |  | Shift-overflow counter | counter of 1^4 blocks (left end) |  |
| `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` | 36869 | G11 |  | Shift-overflow counter | gap counter |  |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | 132322 | G11 |  | Shift-overflow counter | separator counter |  |
| `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | 2336 | G11 |  | Shift-overflow counter | two-ended counter, (011)^n left / 10 right |  |
| `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | 17826 | G11 |  | Shift-overflow counter | two-ended counter, (10)^n left / 110 digits right |  |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | 83189 | G11 |  | Shift-overflow counter | two-ended counter, (10)^n left / 110 digits right |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | 66280 | G11 |  | Shift-overflow counter | two-word sweeper |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | 61234 | G11 |  | Shift-overflow counter | two-word sweeper |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | 9169 | G11 |  | Shift-overflow counter | two-word sweeper |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | 60779 | G11 |  | Shift-overflow counter | two-word sweeper |  |
| `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | 4176 | G11 |  | Shift-overflow counter | word counter on 1100 / 10 (right end) |  |
| `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | 124880 | G11 |  | Shift-overflow counter | word counter on 1100 / 10 (right end) |  |

## F03. Binary counters with markers, epochs and resets (30 machines)

**Shared mechanism.** Binary counters whose increments move a marker or window through a word, run in epochs, or come in pairs (up/down counters with resets, a machine and its "shadow"). Same tracker class as F02 but no clock block; the hard part is the reset at an overflow.

**Prior work.** G12 families 3a (shadow pair, same run) and 3b (up/down with resets), "two binary counters" family, G13 binary counters with epochs. busycoq PR57 and PR58 (`ShiftOverflowCounter_F1C.v`) prove two family-3b siblings non-halting with a wall invariant; PR43 proves three related counters. Old groups: G12 (22), G13 (8).

**Next attack.** Port the PR57/PR58 wall invariant to the three open family-3b machines (1RB1LE_1RC0RB…, 1RB1LD_1RC0RB_1LA1RC…, 1RB1LC_0RC0RB_…_1LF0LA_1LA0LB), then to the "two binary counters" four. A regular-language (CTL) certificate with larger windows is worth one try per machine here: overflow counters are where that tooling cleared 78% of the class.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | 43701 | G13 | T36 | Shift-overflow counter | chaotic small tape with a 101 wall |  |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | 55410 | G13 | T36 | Shift-overflow counter | chaotic small tape with a 110 wall | tracker: others have worked on it or discussed it |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | 145349 | G13 | T73 | Shift-overflow counter | binary counter with a walking marker, in epochs |  |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | 158007 | G13 | T73 | Shift-overflow counter | binary counter with a walking marker, in epochs |  |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | 114477 | G12 | T83 | Shift-overflow counter | G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- |  |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | 70169 | G12 | T83 | Shift-overflow counter | G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- |  |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | 53104 | G12 | T85 | Shift-overflow counter | Two binary counters (1RB1LA_1LC1RD_1LA0LC_1RE0RB_ family) |  |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` | 114206 | G12 | T85 | Shift-overflow counter | Two binary counters (1RB1LA_1LC1RD_1LA0LC_1RE0RB_ family) |  |
| `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 149024 | G12 |  | Shift-overflow counter | Binary counter fed by a work zone (1RB1R?_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- twins) |  |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 27281 | G12 |  | Shift-overflow counter | Binary counter fed by a work zone (1RB1R?_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- twins) |  |
| `1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB---` | 57056 | G12 |  | Shift-overflow counter | Counter with a doubling map at the left end (exp/exp; macro rules not yet proved) | DECIDED outside: busycoq PR 103 (never halts), compiled 19 Nov; drop from queue |
| `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | 148028 | G12 |  | Shift-overflow counter | Fibonacci counter feeding a word |  |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | 67116 | G12 |  | Shift-overflow counter | G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- |  |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | 65140 | G12 |  | Shift-overflow counter | G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- |  |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | 152797 | G12 |  | Shift-overflow counter | G12 word-and-counter family 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- |  |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` | 150065 | G12 |  | Shift-overflow counter | Two binary counters (1RB1LA_1LC1RD_1LA0LC_1RE0RB_ family) | tracker: others have worked on it or discussed it. open pr 40, by amcknight, reduces it to a small integer map |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` | 163183 | G12 |  | Shift-overflow counter | Two binary counters (1RB1LA_1LC1RD_1LA0LC_1RE0RB_ family) | tracker: others have worked on it or discussed it. open pr 40, by amcknight, reduces it to a small integer map |
| `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` | 49767 | G12 |  | Shift-overflow counter | Up/down two counters with resets (G12 family 3b) |  |
| `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` | 163594 | G12 |  | Shift-overflow counter | Up/down two counters with resets (G12 family 3b) | tracker: others have worked on it or discussed it. open pr 40, by amcknight, reduces it to a small integer map |
| `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` | 14216 | G12 |  | Shift-overflow counter | Up/down two counters with resets (G12 family 3b) |  |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | 70273 | G13 |  | Shift-overflow counter | base-4 counter with epochs |  |
| `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB` | 97431 | G12 |  | Shift-overflow counter | binary counter driving a moving window through a word |  |
| `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | 56057 | G12 |  | Shift-overflow counter | binary counter moving a marker through a word |  |
| `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | 5088 | G13 |  | Shift-overflow counter | binary counter with epochs |  |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | 2327 | G13 |  | Shift-overflow counter | chaotic small tape with a 101 wall |  |
| `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` | 65208 | G13 |  | Shift-overflow counter | chaotic tape of 110 words |  |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | 11545 | G12 |  | Shift-overflow counter | irregular word with a slowly growing left prefix (structure not found) |  |
| `1RB0RE_1LC0RA_1RE1LD_0LB0LF_1RA1RA_0LD---` | 123390 | G12 |  | Shift-overflow counter | two-level block counter (fast tail of single 1s, walker in a word list, rebuilds) |  |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | 4320 | G12 |  | Shift-overflow counter | two-level block counter (fast tail, walker in a list of 2s, rebuilds) |  |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | 95121 | G12 |  | Shift-overflow counter | two-level block counter (fast tail, walking block in a unary list) |  |

## F04. Collatz-like bells with a tail, prefix or stack (48 machines)

**Shared mechanism.** A block of length n is rebuilt as about 3n/2, 4n/3, 8/3 n or 10n/3 each round, with a second structure (tail word, prefix counter, stack) that changes with the remainder. Not yet reduced to a single arithmetic question, unlike F12. Cryptids that share a table with one of these are listed here with their name.

**Prior work.** Round maps proved in Lean for most (G02, G03, G04, G06, G07): zone simulators proved for every tail (G03-14), `halts_iff` for several orbits. busycoq PR44 withdrew its proof of 1RB0LD_0RC1RD… ("finite-state rounds"), so that one is open again. Halting proofs in this class exist: busycoq PR47 and PR60 each prove that a machine we had described as a Collatz-like map halts. Old groups: G01 (7), G02 (10), G03 (8), G04 (5), G05 (5), G06 (7), G07 (5), G10 (1).

**Next attack.** Two cheap passes over all 48: (1) the "does any remainder class halt?" test with the tail as a finite class; if none halts, a finite cover probably exists (1RB0LD_0RC1RD… first, its rounds are already finite-state); (2) iterate each proved round map with big integers far beyond the plain simulation, since halting proofs elsewhere came from long accelerated runs. Machines where a class halts and the orbit avoids it for 10^6 rounds move to F12.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | 92948 | G02 | T04 | Bell-like | Collatz-like (3/2)^k map |  |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | 82614 | G04 | T04 | Bell-like | collatz-like word counter | tracker: others have worked on it or discussed it. member of the vampire family. a rough estimate gives a tiny chance of halting per bell |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | 58362 | G07 | T06 | Bell-like | Collatz-like (8/3), nested prefix counter | tracker: others have worked on it or discussed it |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | 103424 | G06 | T06 | Bell-like | Collatz-like map with a stack | moved from F12; probviously halting |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | 17454 | G04 | T06 | Bell-like | collatz-like nested counter | moved from F12; probviously halting |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | 104936 | G04 | T06 | Bell-like | collatz-like nested counter | tracker: others have worked on it or discussed it |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | 119593 | G02 | T09 | Bell-like | Collatz-like 3n/2 map + parity-driven prefix counter |  |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | 21328 | G04 | T09 | Bell-like | collatz-like word counter |  |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | 160156 | G04 | T09 | Bell-like | collatz-like word counter |  |
| `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` | 119197 | G02 | T117 | Bell-like | Collatz-like 4n/3 map + prefix |  |
| `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` | 76238 | G02 | T117 | Bell-like | Collatz-like 4n/3 map + prefix |  |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | 65352 | G10 | T117 | Bell-like | zig-zag marker, 4/3 Collatz-like growth |  |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | 121010 | G01 | T13 | Bell-like | 3/2 Collatz with a binary-counter context word (probviously halting, very late) | tracker: others have worked on it or discussed it |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | 134470 | G06 | T13 | Bell-like | Collatz-like x3/2 map with a memory word (probviously halting) | tracker: others have worked on it or discussed it. member of the vampire family. a rough estimate gives a tiny chance of halting per bell |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 9146 | G02 | T56 | Chaotic Fractal Type 1 | Collatz-like map (mod 4) + counting sweeps |  |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | 10681 | G01 | T56 | Chaotic Fractal Type 1 | Collatz-like map on a list of blocks (X(n) -> X((9n+16)/4) for n = 0 mod 4) |  |
| `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---` | 129771 | G05 | T60 | Unknown | binary counter on (10)^D x blocks with a countdown block; Collatz-like 3/2 reset map |  |
| `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` | 29537 | G05 | T60 | Unknown | binary counter with growing digit blocks and a reservoir | moved from F09 |
| `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` | 112769 | G05 | T61 | Bell-like | Collatz-like nested counter (y -> 4y/3) |  |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | 152969 | G06 | T61 | Bell-like | nested counters in words 100/101 (irregular) |  |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | 126128 | G06 | T86 | Bell-like | 3/2 Collatz-like map with a tail of digits |  |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | 162473 | G01 | T86 | Bell-like | 3/2-Collatz with parity-triggered nested phases | tracker: others have worked on it or discussed it |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | 65944 | G02 | T86 | Bell-like | Collatz-like 3n/2 map + prefix |  |
| `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | 2090 | G07 | T93 | Chaotic Fractal Type 1 | nested countdowns with erase sweeps |  |
| `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` | 154944 | G05 | T93 | Chaotic Fractal Type 1 | nested two-counter units (walls and gaps), chaotic fractal |  |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | 34042 | G03 | T94 | Bell-like | Collatz-like (4n/3) + counter list |  |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 132224 | G02 | T94 | Bell-like | Collatz-like 4/3 block map + bouncer |  |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | 22465 | G03 | T97 | Bell-like | Collatz-like (3X/2) with a tail counter | tracker: others have worked on it or discussed it |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | 3292 | G03 | T97 | Bell-like | Collatz-like (3n/2) + tower of counters |  |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | 126070 | G02 | T97 | Bell-like | Collatz-like 3n/2 map + prefix |  |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 42011 | G03 | T98 | Bell-like | Collatz-like (epochs on a stack of q-blocks) |  |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 39511 | G03 | T98 | Bell-like | Collatz-like (x6, x4/3) + frozen stack |  |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 97509 | G02 | T98 | Bell-like | block-doubling counter + bouncer |  |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | 175628 | G07 |  | Bell-like | 3/2 counter feeding a stack of slower counters |  |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | 30875 | G01 |  | Bell-like | 4/3 Bell with a draining second counter (lottery) |  |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | 107543 | G01 |  | Bell-like | 4/3 map on (101)^n with a tail word transformed each round (finite-state rounds) |  |
| `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD` | 89641 | G06 |  | Bell-like | 5/2 Collatz-like counter feeding a carry chain |  |
| `1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD` | 173433 | G01 |  | Unknown | Antihydra-like: A &rarr; (3A+g)/2 or a push A &rarr; (A+g)/4 on a growing list of (1101)… | DECIDED outside: busycoq PR 97 (never halts), compiled 19 Nov; drop from queue |
| `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` | 55074 | G07 |  | Bell-like | Collatz-like (3z/2) phases with a growing block stack |  |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | 176107 | G03 |  | Bell-like | Collatz-like (4n/3) + tail stack |  |
| `1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---` | 65980 | G03 |  | Unknown | Collatz-like (travelling marks in runs of 110) | DECIDED outside: busycoq PR 104 (never halts), compiled 19 Nov; drop from queue |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | 38519 | G07 |  | Bell-like | Collatz-like 3g/2 map driving a stack | tracker: others have worked on it or discussed it |
| `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | 66128 | G06 |  | Bell-like | Collatz-like gap map (x3/2) with a growing tail |  |
| `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` | 53125 | G06 |  | Bell-like | Collatz-like map with a stack |  |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 55875 | G02 |  | Bell-like | Collatz-like phase map (3/2) |  |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | 70770 | G01 |  | Bell-like | Two-level Collatz: n -> 3n/2 or 9n/8 with a tail counter k -> 3k/2 |  |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | 70977 | G05 |  | Bell-like | doubling bouncer with a growing prefix of nested gaps |  |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 4905 | G03 |  | Bell-like | halving rounds with a power-of-two halt condition |  |

## F05. Nested block counter with a shared core table (45 machines)

**Shared mechanism.** About 45 machines built on one five-state core (1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB in several frames, and the mirrored 1RB0RC_1LC0RD_0LD0LC_1RE0LA): a list of blocks `(10)^b` where block i is drained at a rate 5^i (or 4^i) and the last block grows, a Skelet 1-like countdown. The machines differ only in F0 and the start state, which decides what happens when a block reaches a small value.

**Prior work.** G01 and G04 ("marker counter"), G02 and G05/G06 (base-5 wall counter / odometer). The visit rule is proved in Lean for every depth with its closed form (`go_spec`, `go_closed` in `holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/lean/Family.lean`); exact accelerators reach 2·10^100 steps with every F-event harmless. Known obstacle: tapes of the right shape with small blocks do halt, so the proof must track block lengths along the real run. Old groups: G01 (14), G02 (5), G03 (1), G04 (16), G05 (4), G06 (5).

**Next attack.** One thread for the whole table set. Classify the exceptional events (merges, left end, F-event) per start state as a finite table on top of `go_closed`, then look for an inequality invariant on the block lengths (block i ≥ c·5^i) that the real run keeps and that excludes every halting pattern. Because the core is shared, one such invariant with a per-machine base case would cover many machines at once.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` | 65180 | G01 | T20 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---` | 97302 | G01 | T20 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---` | 172498 | G06 | T20 | Skelet 1-like Class 1 | nested base-5 odometer on blocks (1RB0RC_1LC0RD_0LD0LC_1RE0LA family) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---` | 12989 | G01 | T21 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | 25839 | G01 | T21 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---` | 67596 | G02 | T21 | Skelet 1-like Class 1 | wall counter (base 5, drifting walls) |  |
| `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` | 21561 | G01 | T22 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | 54516 | G05 | T22 | Skelet 1-like Class 1 | base-5 counter with drifting, colliding digits |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | 72107 | G04 | T22 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | 114051 | G04 | T22 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | 115768 | G04 | T22 | Skelet 1-like Class 1 | marker counter | tracker: others have worked on it or discussed it |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | 144992 | G02 | T22 | Skelet 1-like Class 1 | wall counter (base 5, drifting walls) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` | 45197 | G05 | T24 | Skelet 1-like Class 1 | base-5 counter with drifting, colliding digits |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` | 93836 | G04 | T24 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` | 58579 | G04 | T24 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` | 9129 | G04 | T24 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` | 114464 | G04 | T25 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` | 168729 | G06 | T25 | Skelet 1-like Class 1 | nested base-5 odometer on blocks (1RB0RC_1LC0RD_0LD0LC_1RE0LA family) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | 132708 | G04 | T26 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | 95020 | G04 | T26 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | 134083 | G02 | T26 | Skelet 1-like Class 1 | wall counter (base 5, drifting walls) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | 59893 | G01 | T68 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | 156951 | G01 | T68 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | 69987 | G01 | T68 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | 164766 | G01 | T68 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---` | 59221 | G05 | T68 | Skelet 1-like Class 1 | base-5 counter with drifting, colliding digits |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---` | 13768 | G06 | T68 | Skelet 1-like Class 1 | nested base-5 odometer on blocks (1RB0RC_1LC0RD_0LD0LC_1RE0LA family) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` | 170624 | G01 | T69 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` | 173562 | G01 | T69 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---` | 99697 | G02 | T69 | Skelet 1-like Class 1 | wall counter (base 5, drifting walls) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` | 26817 | G01 | T70 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` | 95740 | G01 | T70 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---` | 19849 | G05 | T70 | Skelet 1-like Class 1 | base-5 counter with drifting, colliding digits |  |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---` | 94115 | G01 | T71 | Skelet 1-like Class 1 | Nested block counter (core 1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB, frames A/B/X) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---` | 25702 | G04 | T71 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---` | 18495 | G02 | T71 | Skelet 1-like Class 1 | wall counter (base 5, drifting walls) |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` | 159639 | G04 | T72 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LD---` | 67635 | G04 | T72 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---` | 136458 | G04 | T72 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RB---` | 79009 | G04 | T72 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` | 97237 | G06 | T72 | Skelet 1-like Class 1 | nested base-5 odometer on blocks (1RB0RC_1LC0RD_0LD0LC_1RE0LA family) |  |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_1RE---` | 95904 | G06 | T72 | Skelet 1-like Class 1 | nested base-5 odometer on blocks (1RB0RC_1LC0RD_0LD0LC_1RE0LA family) |  |
| `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | 69016 | G03 | T95 | Skelet 1-like Class 1 | base-5 counter of gadgets + growing block |  |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | 70490 | G04 | T95 | Skelet 1-like Class 1 | marker counter |  |
| `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | 123261 | G04 | T95 | Skelet 1-like Class 1 | marker counter |  |

## F06. Other block-list countdown counters (Skelet 1-like) (45 machines)

**Shared mechanism.** Lists of blocks counted down at rates 2^j, 3^j, 4^j or 7^j with separators, timers or "paying" blocks, but on tables other than the F05 core: nested ternary counters, base-4 counters with timers, glider colliders, binary-ruler lists, word recursions on pairs.

**Prior work.** G03 second pass (digit and carry rules in Lean, twin equivalence, accelerators to 10^40..10^2000 steps), G06 (base-3/base-4 separators), G07-15 (pair-word recursions with halting patterns), G10 (ternary lists), G01 (ternary regime law, glider collider pair). Busycoq PR45 proves a glider collider halts and PR46/PR49 settle two counter machines. Same obstacle as F05: small counter-shaped tapes halt. Old groups: G01 (10), G02 (3), G03 (7), G04 (3), G05 (2), G06 (5), G07 (6), G10 (9).

**Next attack.** Per same-table set: turn the proved carry rules into an exact macro simulator, run it to the first overflow of the top level, and compare with the halting patterns already found. The ternary pairs with an "exact regime law" (G01) are closest to an induction; the glider collider pair should be checked against PR45's halting argument.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | 59536 | G06 | T108 | Skelet 1-like Class 1 | base-2 counter on block lengths (block list) |  |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | 16609 | G07 | T108 | Skelet 1-like Class 1 | binary-ruler counter list |  |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | 37988 | G05 | T108 | Skelet 1-like Class 1 | counter: parity carry chain over (10)-blocks |  |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | 139315 | G07 | T108 | Skelet 1-like Class 1 | two-representation block list (1^n blocks <-> (10)^k blocks) with an inner bouncer |  |
| `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` | 66567 | G01 | T18 | Skelet 1-like Class 1 | Glider collider (mirror image of 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB, other start … |  |
| `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` | 3389 | G01 | T18 | Skelet 1-like Class 1 | Glider collider: a bouncer whose background carries gliders, with a counter at the slow … |  |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | 104106 | G01 | T27 | Skelet 1-like Class 1 | Nested ternary counter with an exact regime law (segments drained by 3^j per event) |  |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` | 44149 | G01 | T27 | Skelet 1-like Class 1 | Nested ternary counter with an exact regime law (segments drained by 3^j per event) | tracker: others have worked on it or discussed it |
| `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | 35069 | G01 | T29 | Skelet 1-like Class 1 | Complementing sweeper on a list of (010)^n blocks with a doubling front counter | tracker: others have worked on it or discussed it |
| `1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE` | 172044 | G07 | T29 | Skelet 1-like Class 1 | counter list with active counters at the right end |  |
| `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` | 83065 | G10 | T32 | Skelet 1-like Class 2 | binary-counter-like bouncer with sliding digit markers (chaotic) |  |
| `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` | 131775 | G06 | T32 | Skelet 1-like Class 2 | block list with carries (unclassified) |  |
| `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` | 18251 | G01 | T40 | Skelet 1-like Class 1 | Base-4 drifting counter: blocks of (010)^n eaten at rates 4, 12, 48, 192, ... with a wal… |  |
| `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` | 106698 | G02 | T40 | Skelet 1-like Class 1 | Bouncer with drifting defects (gliders) |  |
| `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` | 174393 | G03 | T40 | Skelet 1-like Class 1 | nested counter (base-4 schedule) |  |
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | 49413 | G01 | T41 | Skelet 1-like Class 1 | Nested ternary counter (segments drained at rates 2*3^j, mirrored pair) |  |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | 5788 | G01 | T41 | Skelet 1-like Class 1 | Nested ternary counter (segments drained at rates 2*3^j, mirrored pair) |  |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | 26895 | G06 | T41 | Skelet 1-like Class 1 | block-list countdown with base-3 separators |  |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | 58767 | G10 | T41 | Skelet 1-like Class 1 | ternary counter on a gap list (base 3) |  |
| `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | 108865 | G01 | T44 | Chaotic Ack-like Bell | Signals on a list of (01)^n blocks: markers 0, 00, 10, 110 travel through the list and s… | moved from F07 |
| `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` | 59397 | G01 | T44 | Chaotic Ack-like Bell | Signals on a list of (01)^n blocks: markers 0, 00, 10, 110 travel through the list and s… | moved from F07 |
| `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` | 118323 | G10 | T44 | Skelet 1-like Class 1 | bouncer over a 10 background with a defect gas |  |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | 175040 | G10 | T53 | Skelet 1-like Class 1 | block counter with several separator digits |  |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | 66058 | G10 | T53 | Skelet 1-like Class 1 | periodic word with phase defects |  |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | 180268 | G03 | T76 | Skelet 1-like Class 1 | binary counter with paying blocks |  |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | 103901 | G10 | T76 | Skelet 1-like Class 1 | bouncer with a cascade of counters at rates 2, 4, 8, ... |  |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | 18046 | G10 | T76 | Skelet 1-like Class 1 | domain walls in a period-2 background |  |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | 12692 | G03 | T91 | Skelet 1-like Class 1 | Register cascade (runs of 011101) |  |
| `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | 24566 | G04 | T91 | Skelet 1-like Class 1 | phase-segment bouncer |  |
| `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` | 9123 | G07 | T96 | Shift-overflow structural counter | nested base-4 counter on pairs (word recursion) |  |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | 60438 | G06 | T96 | Shift-overflow structural counter | nested blocks growing at rates 1 : 4 : 16 : ... |  |
| `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | 168919 | G05 |  | Skelet 1-like Class 1 | base-2/base-3 recoding: blocks 1^(3d+2), travelling defects in a background of 1^8 |  |
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | 130302 | G04 |  | Shift-overflow structural counter | base-4 counter (apparent) |  |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | 99198 | G03 |  | Skelet 1-like Class 1 | base-4 counter + timers (nested counter) |  |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | 97939 | G03 |  | Skelet 1-like Class 1 | base-4 counter + timers (nested counter) |  |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | 129533 | G06 |  | Skelet 1-like Class 1 | base-4 counter on block lengths (block list) |  |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | 83770 | G04 |  | Skelet 1-like Class 1 | base-4 counter with colliding digits |  |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | 175626 | G03 |  | Skelet 1-like Class 1 | base-4 counter with timers |  |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | 159355 | G02 |  | Skelet 1-like Class 1 | base-4 wall counter (100 sea) |  |
| `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | 153488 | G02 |  | Skelet 1-like Class 1 | base-4 wall counter (110 sea) |  |
| `1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RF---_0RA0RC` | 63822 | G03 |  | Skelet 1-like Class 1 | base-7 odometer with paying blocks |  |
| `1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB` | 23376 | G07 |  | Shift-overflow structural counter | geometric block ladder with resets (word recursion) |  |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | 34090 | G07 |  | Shift-overflow structural counter | nested base-4 counter on pairs (word recursion) |  |
| `1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA` | 144438 | G10 |  | Skelet 1-like Class 1 | period-6 bouncer with walls, ratio-4 hierarchy | DECIDED outside: busycoq PR 105 (halts), compiled 19 Nov; drop from queue |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | 40361 | G10 |  | Skelet 1-like Class 1 | ternary counter with shrinking blocks (base 3) |  |

## F07. Chaotic bells over block lists (53 machines)

**Shared mechanism.** Bells whose slow side is a growing list of blocks with irregular but structured lengths: sorted runs `1^(6j+1)`, layered ×3 bouncers, lists tripled or halved by sweeps, Ackermann-like signal systems. One table set (12 machines, tag below) covers most of the 6j+1 machines.

**Prior work.** G01-12 ((100)^n chaotic bell family: three machines follow one orbit, epoch law, runs to 10^14), G02 (halving runs), G03, G04-6 (ten macro rules, cursors tripling runs), G10 (sorted lists). The tracker's "Chaotic Bell" classes were almost untouched by the community (0 to 14% solved). Old groups: G01 (4), G02 (6), G03 (5), G04 (7), G05 (7), G06 (5), G07 (3), G08 (1), G10 (9), G13 (6).

**Next attack.** Start with the 6j+1 table set: derive one epoch law for the shared table and test it on each start. Then try the closed-set engine with a list of unbounded length abstracted by a regular language of blocks, which is the extension the 18397 attempt asked for. Expect partial results; rank below the counters.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` | 29687 | G10 | T03 | Monotone list | list of counters, all incremented together |  |
| `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` | 105641 | G10 | T03 | Monotone list | period-3 bouncer with walls, staircase of domain groups |  |
| `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` | 102105 | G10 | T03 | Monotone list | staircase of run lengths (sweeping counter) |  |
| `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` | 122390 | G13 | T05 | Chaotic Bell Class 2 | counter epochs at the right end leaving a stack of records |  |
| `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` | 98520 | G06 | T05 | Chaotic Bell Class 2 | nested counters | tracker: someone reported a proof. we have not verified it |
| `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` | 67879 | G04 | T05 | Chaotic Bell Class 2 | stack of counters |  |
| `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` | 37222 | G04 | T107 | Chaotic Ack-like Bell | list-of-counters bouncer |  |
| `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` | 34590 | G03 | T107 | Chaotic Ack-like Bell | moving separators on a lattice of 10s (particle system), not solved |  |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | 164326 | G13 | T119 | Bell eats counter | sweep counter: a marker in an alternating sea, counted in base 3 |  |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | 100684 | G13 | T119 | Bell eats counter | sweep counter: a marker in an alternating sea, counted in base 3 |  |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | 75094 | G13 | T119 | Bell eats counter | sweep counter: a marker in an alternating sea, counted in base 3 |  |
| `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` | 126204 | G04 | T28 | Chaotic Bell Class 3 | layered (×3) bouncer |  |
| `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` | 162730 | G06 | T28 | Chaotic Bell Class 3 | nested multi-level counter (undecoded) |  |
| `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` | 67956 | G04 | T28 | Chaotic Bell Class 3 | nested-unit bouncer |  |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` | 37843 | G04 | T30 | Chaotic Bell Class 3 | layered (×3) bouncer |  |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` | 86275 | G05 | T30 | Chaotic Bell Class 3 | particles in a 10-background (bouncer with a moving reflector) |  |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` | 84927 | G06 | T30 | Chaotic Bell Class 3 | sweeping c/a-word counter with multiplying inner phases (1RB0RD_1LC0RA_1LA0LB_1RE0LC_1L?… |  |
| `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` | 71372 | G10 | T31 | Chaotic Bell Class 3 | bouncer feeding a reservoir, with nested frozen levels |  |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` | 14847 | G08 | T31 | Chaotic Bell Class 3 | counter list with a right-end regime and a left-end rewriting phase |  |
| `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` | 166700 | G06 | T31 | Chaotic Bell Class 3 | list of blocks tripled by sweeps |  |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` | 54407 | G05 | T31 | Chaotic Bell Class 3 | particles in a 10-background (bouncer with a moving reflector) |  |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` | 157647 | G06 | T31 | Chaotic Bell Class 3 | sweeping c/a-word counter with multiplying inner phases (1RB0RD_1LC0RA_1LA0LB_1RE0LC_1L?… |  |
| `1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---` | 72859 | G01 | T33 | Chaotic Bell Class 1 | Chaotic Bell: a (100)^n counter and a list of 1-runs of lengths 6k+1, both growing by 5/… |  |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` | 123915 | G01 | T33 | Chaotic Bell Class 1 | Chaotic Bell: a (100)^n counter and a list of 1-runs of lengths 6k+1, both growing by 5/… |  |
| `1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---` | 66704 | G01 | T33 | Chaotic Bell Class 1 | Chaotic Bell: a (100)^n counter and a list of 1-runs of lengths 6k+1, both growing by 5/… |  |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` | 123029 | G03 | T33 | Chaotic Bell Class 1 | block list with halving counts (exp/sqrt), not solved |  |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---` | 139727 | G10 | T33 | Chaotic Bell Class 1 | bouncer feeding a sorted list of runs 1^(13+6i) |  |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---` | 178401 | G10 | T33 | Chaotic Bell Class 1 | bouncer with a sorted list of blocks 1^(6j+1) |  |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` | 50436 | G10 | T33 | Chaotic Bell Class 1 | bouncer with a sorted list of blocks 1^(6j+1) |  |
| `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC1LF_0RA---` | 133909 | G02 | T33 | Chaotic Bell Class 1 | halving runs + expanding bouncer (6j+1 blocks) |  |
| `1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC---` | 95765 | G02 | T33 | Chaotic Bell Class 1 | halving runs + expanding bouncer (6j+1 blocks) |  |
| `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` | 117546 | G02 | T33 | Chaotic Bell Class 1 | multi-level bouncer (word lengths 6k+3) |  |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` | 36703 | G05 | T43 | Monotone list | Bouncer with a counter and drifting defects (structure seen, not yet a macro machine) |  |
| `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` | 87181 | G02 | T43 | Monotone list | segmented bouncer + counter (unresolved) |  |
| `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` | 122192 | G05 | T48 | Chaotic Bell Class 3 | Counter with fuel (sweeps over a list of blocks; carries like base-4 arithmetic) |  |
| `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` | 75404 | G07 | T48 | Chaotic Bell Class 3 | block queue (counter-like), sizes 4^j - 2 |  |
| `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` | 3006 | G05 | T48 | Chaotic Bell Class 3 | signal sweeps over S-separated (10)^n blocks with one moving defect; counter-like blocks… |  |
| `1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---` | 155900 | G01 | T51 | Chaotic Bell Class 1 | Chaotic Bell: a (100)^n counter and a list of 1-runs of lengths 6k+1, both growing by 5/… |  |
| `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---` | 67137 | G02 | T51 | Chaotic Bell Class 1 | halving runs + expanding bouncer (6j+1 blocks) | DECIDED outside: busycoq PR 102 (halts), compiled 20 Nov; drop from queue |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---` | 127983 | G03 | T51 | Chaotic Bell Class 1 | layered counter with (110) prefix (rule not found) | DECIDED outside: busycoq PR 100 (halts), compiled 19 Nov; drop from queue |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | 99408 | G04 | T54 | Chaotic Bell Class 2 | run conversions (binary-like?) |  |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | 79385 | G05 | T54 | Chaotic Bell Class 2 | trains in a 1010 sea, counted down and reloaded (fixed/sqrt) |  |
| `1RB0RA_1RC0RD_1RD0LC_1LE1RA_---1LF_1RB0LC` | 69417 | G13 | T64 | Bell eats counter | a sea of 110 blocks cut by a moving marker |  |
| `1RB0LA_1LC1RF_---1LD_1RE0LA_1RA0RB_1RE0RF` | 169745 | G13 | T64 | Bell eats counter | counter of 110 blocks with a messy right end |  |
| `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | 164391 | G03 | T79 | Chaotic Bell Class 1 | Multi-level counter (blocks of length 6j+1) |  |
| `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` | 160345 | G10 | T79 | Chaotic Bell Class 1 | bouncer with a hierarchy of block levels (counter-like) |  |
| `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | 42170 | G02 | T79 | Chaotic Bell Class 1 | multi-level bouncer (word lengths 6k+3) |  |
| `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` | 41677 | G07 |  | Chaotic Bell Class 3 | block list with a 4v+3 carry |  |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE` | 181655 | G03 |  | Chaotic Bell Class 1 | block list with halving counts (exp/sqrt), not solved |  |
| `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | 140963 | G05 |  | Chaotic Bell Class 3 | digit list with a simple phase and fast-growing resets |  |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | 279 | G07 |  | Chaotic Bell Class 2 | growing blocks with epochs and a slow counter | tracker: others have worked on it or discussed it |
| `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` | 110152 | G10 |  | Monotone list | list of block pairs with drifting separators |  |
| `1RB---_1RC0LE_1RD1RF_1LB0LB_0RD0LD_0RC0RA` | 165799 | G04 |  | Chaotic Bell Class 2 | transfer phases (Collatz-like?) |  |

## F08. Counter beside a chaotic edge or wall (50 machines)

**Shared mechanism.** A regular counter or growing block on one side and, on the other, a wall or zone that changes irregularly but stays bounded or grows slowly: "counter eating a reservoir", bouncers with a chaotic wall, counters whose overflows freeze into the edge, counters riding a growing wall.

**Prior work.** G05, G06, G07 (five "counter eating a reservoir" machines: the sweep map is proved independent of the reservoir), G08, G02. `chilczuk-method-candidates.md` rates these a poor fit: the zone is a slowly growing chaotic counter, not a finite engine. G09's soup experiment (no cycle in 1.3·10^8 round trips) is the same picture. Old groups: G02 (4), G03 (1), G04 (1), G05 (9), G06 (4), G07 (9), G08 (3), G09 (2), G10 (11), G11 (1), G13 (4), top (1).

**Next attack.** Look for halting patterns confined to the zone and prove they are unreachable from the zone's own language (n-gram or CTL closure on the zone alone, with the counter side abstracted as "any count ≥ c"). Where the zone is provably bounded, a Brent cycle search over (state, zone) at larger scale is the only direct route.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` | 19442 | G04 | T02 | Shift-overflow bouncer counter | bouncer with a chaotic wall |  |
| `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---` | 115779 | G05 | T02 | Shift-overflow bouncer counter | counter in blocks 1^(3d+2), with nested runs of itself at the left end |  |
| `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---` | 23154 | G05 | T02 | Shift-overflow bouncer counter | counter in blocks 1^(3d+2), with nested runs of itself at the left end |  |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | 25733 | G10 | T101 | Structural counter + chaotic edge | bouncer over a 10 background with a defect gas |  |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | 129932 | G10 | T101 | Structural counter + chaotic edge | halving cascade of blocks with an irregular end |  |
| `1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB` | 105740 | G09 | T46 | Bouncer + Chaotic Edge | bouncer with a moving wall and left zigzag phases |  |
| `1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC` | 101395 | G08 | T46 | Bouncer + Chaotic Edge | bouncer with a word run and a bounded chaotic zone, word 1101101101 |  |
| `1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA` | 149962 | G08 | T46 | Bouncer + Chaotic Edge | chaotic two-sided bouncer, words 011 / 110 / 100 |  |
| `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA` | 108051 | top | T57 | Counter Class 2 | (not yet described) | top-level bb6-* folder |
| `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | 139327 | G13 | T57 | Counter Class 2 | chaotic tape of 110 and 1111 words |  |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` | 50378 | G05 | T66 | Shift-overflow bouncer counter | G05 |  |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | 148224 | G07 | T66 | Shift-overflow bouncer counter | counter eating a reservoir (bounded chaotic region, sweep map independent of the block) |  |
| `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` | 117020 | G03 | T67 | Shift-overflow bouncer counter | Bouncer with a slowly growing zone |  |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` | 73071 | G05 | T67 | Shift-overflow bouncer counter | G05 |  |
| `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` | 21851 | G02 | T74 | Bouncer + Chaotic Edge | Bouncer with a periodic middle and an irregular right end |  |
| `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` | 71111 | G07 | T74 | Bouncer + Chaotic Edge | multi-counter transfer machine |  |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | 74982 | G06 | T75 | Shift-overflow bouncer counter | automaton counter beside a growing wall |  |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | 132695 | G07 | T75 | Shift-overflow bouncer counter | counter that overflows at the left end |  |
| `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---` | 45361 | G02 | T78 | Shift-overflow bouncer counter | bouncer of 100/101 words + wall debris |  |
| `1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---` | 85142 | G02 | T78 | Shift-overflow bouncer counter | register counter + bouncer |  |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | 111043 | G10 | T88 | Structural counter + chaotic edge | many-block counter (halving sizes) |  |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | 78071 | G10 | T88 | Structural counter + chaotic edge | period-2 bouncer with walls, halving domain lengths |  |
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | 5380 | G10 | T89 | Structural counter + chaotic edge | bouncer with a multi-digit counter of 10 blocks (chaotic) |  |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | 173888 | G10 | T89 | Structural counter + chaotic edge | period-2 bouncer with many walls |  |
| `1RB0RD_1RC0LF_0LA0RB_1RE---_1LB1RA_0LE0LF` | 75248 | G06 | T90 | Bouncer + Chaotic Edge | bouncer with a mixed-radix odometer at the fixed end |  |
| `1RB1LD_1LC0RF_0RD0LB_1LB0LE_1LA---_0RA0RF` | 1309 | G06 | T90 | Bouncer + Chaotic Edge | counter beside a growing block |  |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | 92364 | G07 | T99 | Bouncer + Chaotic Edge | one growing block of 1s beside a slowly growing disordered region |  |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | 81504 | G07 | T99 | Bouncer + Chaotic Edge | unary visit counter fed to an irregular word |  |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | 157503 | G05 |  | Shift-overflow bouncer counter | Block-shifting counter: a pass stops at the first block of length 1; halting needs a lef… |  |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | 25821 | G05 |  | Shift-overflow bouncer counter | G05 |  |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | 157319 | G05 |  | Shift-overflow bouncer counter | Mod-3 pass counter: a pass ends at the first block of length 0 or 1 mod 3; halting needs… |  |
| `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` | 124869 | G11 |  | Counter Class 2 | blocks of 4m+2 ones, irregular digits |  |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | 144929 | G10 |  | Structural counter + chaotic edge | bouncer over a 10 background with a defect gas |  |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | 51276 | G10 |  | Structural counter + chaotic edge | bouncer over a 10 background with a defect gas |  |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | 138104 | G10 |  | Structural counter + chaotic edge | bouncer over a 10 background with a defect gas |  |
| `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` | 116372 | G02 |  | Sync bouncer counter | bouncer with a doubling tape (phases about 4 times longer each) |  |
| `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` | 26127 | G10 |  | Structural counter + chaotic edge | bouncer with a multi-digit counter of 011 blocks (chaotic) |  |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | 181043 | G07 |  | Shift-overflow bouncer counter | counter eating a reservoir (bounded chaotic region, sweep map independent of the block) |  |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | 51709 | G07 |  | Shift-overflow bouncer counter | counter eating a reservoir (bounded chaotic region, sweep map independent of the block) |  |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | 136824 | G07 |  | Shift-overflow bouncer counter | counter eating a reservoir (bounded chaotic region, sweep map independent of the block) |  |
| `1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB` | 44742 | G07 |  | Shift-overflow bouncer counter | counter eating a reservoir (bounded chaotic region, sweep map independent of the block) |  |
| `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | 136111 | G05 |  | Shift-overflow bouncer counter | counter whose overflows freeze into a self-similar, chaotic left end |  |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | 28668 | G10 |  | Structural counter + chaotic edge | halving cascade of blocks with an irregular end |  |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | 106785 | G06 |  | Bouncer + Chaotic Edge | irregular generator feeding a translated stream |  |
| `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` | 7846 | G13 |  | Translated Counter | recursive counter riding a growing wall |  |
| `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` | 164904 | G13 |  | Translated Counter | recursive counter riding a growing wall |  |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | 175438 | G13 |  | Translated Counter | recursive counter riding a growing wall |  |
| `1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF` | 173393 | G09 |  | Bouncer + Chaotic Edge | translating archive with a chaotic right-end engine |  |
| `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` | 137602 | G08 |  | Bouncer + Chaotic Edge | two-sided bouncer, 51-cell word repeated, irregular zones at its ends |  |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | 64598 | G05 |  | Bouncer + Chaotic Edge | zigzag bouncer over the words 110, 10, 100, 1100 |  |

## F09. Bouncers over lists of counters, not yet classified (22 machines)

**Shared mechanism.** Two-sided bouncers whose content is a list of small counters or blocks, where the community tracker has no class ("Unknown") and our pass found structure but no round rule.

**Prior work.** Mostly G08 and G04, a few from G02, G03, G10, G13. Includes the top-level folder `bb6-1RB1RF_1LC0LB` (walls in front of which the run replays). Old groups: G01 (1), G02 (2), G03 (2), G04 (3), G05 (1), G08 (5), G09 (1), G10 (3), G12 (1), G13 (2), top (1).

**Next attack.** First job is classification: run the G09 screen (`g09-screen/tools`: tandem-repeat compression, raw/reps/bigfrac over time) on each, then move each machine to F01 (bounded description), F06 (counter list) or F11 (soup).

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` | 30773 | G04 | T11 | Unknown | bouncer with a counter in a fixed wall |  |
| `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` | 114265 | G05 | T11 | Unknown | counter beside a growing 11010 block |  |
| `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` | 104920 | G01 | T23 | Unknown | List of frozen blocks with a last block growing by about 1.4 per sweep |  |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | 149506 | G02 | T23 | Unknown | segment cascade with a walking marker + counter (unresolved) |  |
| `1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC---` | 110703 | G10 | T58 | Unknown | run list in base 3 with a periodic wall |  |
| `1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD---` | 11596 | G08 | T58 | Unknown | two-sided bouncer, a list of counters in the words 0100 / 0111 |  |
| `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` | 40600 | top | T63 | Unknown | (not yet described) | top-level bb6-* folder |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | 131976 | G08 | T63 | Unknown | bouncer over a list of 01/10 counters |  |
| `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | 103746 | G08 | T63 | Unknown | odometer on separators of (10)-blocks, recurring on growing scales |  |
| `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | 32883 | G09 | T63 | Unknown | ternary counter on runs of alternating cells |  |
| `1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC` | 71477 | G02 |  | Unknown | Bouncer with growing periodic layers (left-edge halt) |  |
| `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | 147183 | G12 |  | Unknown | Counter-like growth on both sides (exp/exp; structure not yet found) |  |
| `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` | 180739 | G13 |  | Unknown | array of (10)-counters behind a growing (10) run |  |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | 23160 | G10 |  | Unknown | bouncer with binary-carry runs of a periodic word |  |
| `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` | 21160 | G10 |  | Unknown | frozen blocks with a self-feeding growing tail |  |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | 111009 | G04 |  | Unknown | growing-block bouncer |  |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | 13552 | G04 |  | Unknown | growing-block bouncer |  |
| `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` | 21414 | G08 |  | Unknown | list of (01)-stretches separated by single 1s, two-sided bouncer |  |
| `1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RA---` | 60274 | G03 |  | Unknown | nested block transfer (bouncer with phases) |  |
| `1RB0LD_0RC0LE_1RD1RA_0RE1RF_1LF0RC_0LA---` | 127566 | G13 |  | Unknown | nested counters built from two words, growing left | DECIDED outside: busycoq PR 106 (halts), compiled 19 Nov; drop from queue |
| `1RB1LF_0LC0RE_1LA1RD_0LB1LB_1RC1RD_0LD---` | 32070 | G03 |  | Unknown | runs of 110 with markers (unclassified) |  |
| `1RB0LA_0RC0LE_0RD1RC_1LD1RE_1LA1RF_---0RB` | 35717 | G08 |  | Unknown | two-sided bouncer, list of 110-blocks with a counter at the left end | DECIDED outside: busycoq PR 107 (never halts), compiled 19 Nov; drop from queue |

## F10. Block-splitting "mess" machines (42 machines)

**Shared mechanism.** Blocks of 1s that are repeatedly halved, cut 1:3 or 2:3, merged and split; lengths behave like a multi-number Collatz system. The tracker's Quadratic and Cubic Mess classes, minus the ones already reduced to a cryptid.

**Prior work.** G13 (block maps for four cubic-mess machines, hole-wandering trio, G13-15, cut off mid-way; `g13-wip/`), G10 (halving cascades with power-of-two halt conditions, quarter-split pair with `halts_iff` and `events_forever`, G10-15), G03, G06, G08. Four top-level folders (`bb6-holdout` with its long research log, `bb6-1RB1RA_1RC1LB`, `bb6-1RB1RA_1LC1LD`, `bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE`) belong here by class. Old groups: G01 (3), G03 (4), G04 (1), G05 (3), G06 (1), G07 (3), G09 (1), G10 (10), G13 (12), top (4).

**Next attack.** Finish the interrupted G13 block maps, then for each proved map run the orbit with big integers and record whether the halt condition is a single arithmetic coincidence (then it moves to F12) or a class that is never entered (then prove it). Low odds of a decision; value is in exact maps for the pages.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | 141118 | G07 | T103 | Cubic Mess | counter with a halving carry wave (Collatz-like) |  |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | 41157 | G07 | T103 | Cubic Mess | counter with a halving carry wave (Collatz-like) |  |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | 91338 | G10 | T110 | Quadratic Mess | bouncer with a wandering solid block |  |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | 40254 | G03 | T110 | Quadratic Mess | left-end block rewriting (x → 3a), nested |  |
| `1RB0LD_1LC0RD_1LA0LC_1RE0LB_1RB1RF_0LD---` | 26463 | G01 | T34 | Quadratic Mess | List of runs of 100: a quadrupling counter paid by the second run, flips and carries; ha… |  |
| `1RB0LC_1RC1RF_1LD0RA_1LE0LD_1RC0LA_0LA---` | 16113 | G01 | T34 | Quadratic Mess | List of runs of 100: a quadrupling counter paid by the second run, flips and carries; ha… |  |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | 60575 | G10 | T65 | Quadratic Mess | bouncer with 01 domains and a period-10 comb |  |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | 154700 | G10 | T65 | Quadratic Mess | bouncer with 10 domains, periodic left part |  |
| `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | 126530 | top |  | Cubic Mess | (not yet described) | top-level bb6-* folder |
| `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB` | 71252 | top |  | Cubic Mess | (not yet described) | top-level bb6-* folder |
| `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB` | 147851 | top |  | Cubic Mess | (not yet described) | top-level bb6-* folder |
| `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` | 166820 | top |  | Cubic Mess | (not yet described) | top-level bb6-* folder |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | 96840 | G03 |  | Quadratic Mess | Collatz-like (3/2 and 3/4 block cascades) |  |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | 180047 | G03 |  | Quadratic Mess | Collatz-like (nested b/c counters) |  |
| `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` | 131324 | G13 |  | Cubic Mess | Collatz-like counters (doubling chains of a unary block over a stack of pair runs) |  |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | 68273 | G10 |  | Cubic Mess | abacus of 1-blocks, splits by thirds (chaotic) |  |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | 101586 | G13 |  | Cubic Mess | alternating stretch cut by marker 1s |  |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | 100296 | G04 |  | Cubic Mess | block list (not analysed) |  |
| `1RB0RE_1LC1LF_1RA0LD_1LB1LA_1RB1RC_---0LA` | 80070 | G06 |  | Quadratic Mess | block list with a 3-for-2 transfer cycle (Collatz-like) |  |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | 145825 | G01 |  | Quadratic Mess | block stack machine: P(n) &rarr; P((3n+7)/2) for odd n, a halving recursion with a stack… |  |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | 110453 | G13 |  | Cubic Mess | blocks of 1s split in halves and thirds |  |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | 105737 | G13 |  | Cubic Mess | chain of alternating blocks, halved and merged |  |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | 78424 | G13 |  | Cubic Mess | chain of solid blocks, the last one halved again and again |  |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | 40644 | G13 |  | Cubic Mess | chain of solid blocks, the last one halved again and again | tracker: others have worked on it or discussed it |
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | 69875 | G05 |  | Quadratic Mess | counter with digit runs of 1 0^5 and two separators (rule not yet found) |  |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | 25899 | G07 |  | Quadratic Mess | digit rewriting with crawling markers |  |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | 141594 | G05 |  | Cubic Mess | gap sweeping through blocks (carry chain); halts iff a power of 2 reaches the left end |  |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | 25221 | G10 |  | Cubic Mess | halving at the wall, sandpile of even blocks | tracker: others have worked on it or discussed it |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | 95916 | G10 |  | Cubic Mess | halving cascade (carry while even) on a list of blocks |  |
| `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` | 97059 | G13 |  | Cubic Mess | hole-wandering solid block |  |
| `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE` | 25624 | G13 |  | Cubic Mess | hole-wandering solid block |  |
| `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | 77933 | G13 |  | Cubic Mess | hole-wandering solid block |  |
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | 12189 | G03 |  | Quadratic Mess | periodic tape with moving phase defects (Collatz-like growth near 4/3) |  |
| `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | 41852 | G09 |  | Cubic Mess | queue of growing blocks (tag-system-like) |  |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | 36498 | G13 |  | Cubic Mess | solid blocks cut in the ratio 3 : 1 | tracker: others have worked on it or discussed it |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | 68492 | G13 |  | Cubic Mess | three-counter transfer machine in growing phases |  |
| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | 161169 | G10 |  | Cubic Mess | two-block bouncer with an irregular exchange (chaotic) |  |
| `1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA` | 15414 | G13 |  | Cubic Mess | two-thirds block splitter |  |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | 52677 | G10 |  | Cubic Mess | unary blocks split in halves, Collatz-like |  |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | 140043 | G10 |  | Cubic Mess | unary blocks split in halves, Collatz-like |  |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | 139325 | G10 |  | Cubic Mess | unary blocks split in halves, Collatz-like |  |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 41716 | G05 |  | Quadratic Mess | walker with ×3 steps and 5/4 carries (Collatz-like) |  |

## F11. Defect gases, particle seas and cellular-automaton zones (66 machines)

**Shared mechanism.** A periodic background (10, 1010, period 4 to 11) in which defects drift, collide and annihilate, or a zone that evolves like a one-dimensional cellular automaton (running XOR / Sierpinski patterns, odd-run automata). No macro rule is known for most.

**Prior work.** G08, G09, G10 (about 25 "defect gas" machines), G02 (Sierpinski pair: one is a slowed copy of the other; the nine "1dCA-like in bell" machines are linked in `related.json`), G05 (1010-sea twins). The newer tracker marks those nine as "reported" (worked on or discussed by others); see the notes column. 1RB1LB_1LC0RD_0LE1LA… is "should be CTL-able" according to the tracker. Old groups: G01 (3), G02 (6), G03 (2), G04 (1), G05 (4), G06 (1), G07 (4), G08 (14), G09 (15), G10 (12), G11 (1), G12 (1), G13 (2).

**Next attack.** (1) CTL / regular-language certificates with large windows on 1RB1LB_1LC0RD… and the 01-sea machines. (2) For the nine tape-sharing 1dCA machines, look for the others' work first, then prove the shared law once. (3) Particle tables (speeds, collisions) for the period-4 sea trio, which share a table. Otherwise park.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` | 142609 | G05 | T07 | Unknown | binary counter of block pairs (sweep counter) | moved from F09 |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 21494 | G04 | T07 | Unknown | bouncer with an irregular defect region |  |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | 28031 | G10 | T100 | Spaghetti | bouncer over 9-cell blocks with irregular defects (chaotic) |  |
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | 167030 | G10 | T100 | Spaghetti | list of numbers rewritten between two run-length codes |  |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | 103931 | G09 | T100 | Spaghetti | zigzag rewriter with left-end bursts |  |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE` | 56722 | G12 | T104 | Unknown | Counter on the left feeding a growing region on the right (exp/power; structure not yet … | moved from F09 |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD` | 126068 | G10 | T104 | Unknown | bouncer that periodically dumps into a growing irregular region |  |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC` | 157718 | G07 | T104 | Unknown | growing blocks eating runs of ones | moved from F09 |
| `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | 58953 | G02 | T105 | Chaotic 1dCA-like in bell | CA-like sweeps over 1^k 0 blocks | tracker: others have worked on it or discussed it |
| `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | 139893 | G02 | T105 | Chaotic 1dCA-like in bell | CA-like sweeps over 1^k 0 blocks (sibling of 1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF) | tracker: others have worked on it or discussed it |
| `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | 50114 | G01 | T105 | Chaotic 1dCA-like in bell | Chaotic one-dimensional cellular automaton in growing bursts ("chaotic 1dCA in bell") | tracker: others have worked on it or discussed it |
| `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | 144803 | G03 | T105 | Chaotic 1dCA-like in bell | block-list rewriting, coin-like block lengths (rule not found) | tracker: others have worked on it or discussed it |
| `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | 155803 | G03 | T105 | Chaotic 1dCA-like in bell | bouncer over a chaotic block list (exp/sqrt), not solved | tracker: others have worked on it or discussed it |
| `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | 126123 | G02 | T105 | Chaotic 1dCA-like in bell | chaotic digit string + bouncer | tracker: others have worked on it or discussed it |
| `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | 7085 | G07 | T105 | Chaotic 1dCA-like in bell | disordered list of odd blocks of 1s split by single 0s | tracker: others have worked on it or discussed it |
| `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | 75625 | G02 | T105 | Chaotic 1dCA-like in bell | running-XOR (Sierpinski) zone in epochs | tracker: someone reported a proof. we have not verified it |
| `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | 121862 | G02 | T105 | Chaotic 1dCA-like in bell | running-XOR (Sierpinski) zone in epochs (twin) | tracker: others have worked on it or discussed it |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | 54596 | G09 | T114 | Unknown | bouncer with pair-rewriting sweep, drifting content and nested inner bounces | moved from F09 |
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | 135173 | G09 | T114 | Unknown | particle system on a period-4 background: drifting walls, runners, merges |  |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | 42815 | G09 | T114 | Unknown | particle system on a period-4 background: drifting walls, runners, merges |  |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | 154101 | G07 | T39 | Unknown | binary counter (+39/+42 per 8 sweeps) with growing block | moved from F09 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 125786 | G10 | T39 | Unknown | bouncer with a chaotic control word |  |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 18358 | G11 | T39 | Unknown | sweeping bouncer over 0110/1110, with a counter | moved from F09; tracker: others have worked on it or discussed it. one table with an escalating counter. the deep tape does matter, so a simple proof fails |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | 112382 | G09 | T45 | Unknown | sea plus growing irregular part (zigzag); fragile |  |
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | 69718 | G08 | T45 | Unknown | two-sided bouncer, words 001011 / (10)<sup>n</sup> 00, chaotic |  |
| `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | 139962 | G09 | T49 | Chaotic 1dCA-like in bouncer | bouncer over a list of unary numbers |  |
| `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` | 76942 | G09 | T49 | Chaotic 1dCA-like in bouncer | bouncer over a list of unary numbers |  |
| `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | 54866 | G09 | T49 | Chaotic 1dCA-like in bouncer | bouncer over a list of unary numbers |  |
| `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` | 55079 | G08 | T49 | Chaotic 1dCA-like in bouncer | two-sided bouncer, dense/sparse translator with chaotic content |  |
| `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` | 24506 | G08 | T49 | Chaotic 1dCA-like in bouncer | two-sided bouncer, dense/sparse translator with chaotic content |  |
| `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` | 48565 | G08 | T49 | Chaotic 1dCA-like in bouncer | two-sided bouncer, dense/sparse translator with chaotic content |  |
| `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` | 168752 | G10 | T59 | Unknown | bouncer over 0111 blocks with a slowly consumed left side (chaotic) |  |
| `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` | 152108 | G10 | T59 | Unknown | few-block counter with defects |  |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | 12600 | G10 | T59 | Unknown | period-4/8 bouncer with a few drifting defects |  |
| `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | 147837 | G05 | T62 | Unknown | particles in a 1010 sea, counter-like (fixed/sqrt) |  |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 29825 | G05 | T62 | Unknown | particles in a 1010 sea, counter-like (fixed/sqrt); twin of 1RB0LF_0RC0RB_1LC1LD_1RE0RD_… |  |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | 73584 | G10 | T82 | Spaghetti | list of numbers rewritten between two run-length codes |  |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA` | 129887 | G07 | T82 | Spaghetti | periodic block at the growing end, eaten by a disordered middle |  |
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | 87199 | G09 |  | Chaotic 1dCA-like in bouncer | 01-sea with defects, cellular-automaton-like |  |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | 172963 | G09 |  | Chaotic 1dCA-like in bouncer | 01-sea with defects, cellular-automaton-like |  |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | 69753 | G01 |  | Unknown | Domain builder: a block of ones at the fast end frozen into ever longer domains |  |
| `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` | 52486 | G01 |  | Unknown | Glider collider with a unary counter (0111)^n at the slow end |  |
| `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` | 152404 | G08 |  | Spaghetti | alternating background with disordered defects (no visible macro structure) |  |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 154458 | G08 |  | Spaghetti | alternating background with disordered defects (two-sided bouncer) |  |
| `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` | 8805 | G10 |  | Unknown | bouncer over 11110 blocks with travelling defects (chaotic) | tracker: others have worked on it or discussed it |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 100124 | G10 |  | Spaghetti | bouncer over a 11100 background, chaotic slow side |  |
| `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | 69308 | G09 |  | Chaotic 1dCA-like in bouncer | bouncer over a list of number pairs |  |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | 10753 | G08 |  | Unknown | bouncer over an irregular 10/01 domain gas |  |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | 147101 | G08 |  | Unknown | bouncer with an irregular right end |  |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 72026 | G08 |  | Unknown | bouncer writing irregular sequences of units |  |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | 2968 | G08 |  | Chaotic 1dCA-like in bouncer | chaotic bouncer, odd blocks of 1s separated by single 0s |  |
| `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` | 31128 | G08 |  | Spaghetti | chaotic two-sided bouncer, halt decided at the left end |  |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 45336 | G08 |  | Spaghetti | chaotic two-sided bouncer, short runs |  |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 52729 | G08 |  | Spaghetti | chaotic two-sided bouncer, short runs |  |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 1125 | G13 |  | Spaghetti | digit string in two encodings, swept from the left end |  |
| `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` | 696 | G02 |  | Chaotic 1dCA-like in bouncer | digit-string rewriting sweep (unresolved) | tracker: someone reported a proof. we have not verified it |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 726 | G06 |  | Unknown | irregular region beside a growing block |  |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 103399 | G10 |  | Spaghetti | list of numbers rewritten between two codes (runs of 0s and runs of 1s) |  |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | 65987 | G05 |  | Unknown | marker transfer at a fixed left gadget, then a growing row of chaotic units |  |
| `1RB1LE_1RC1RF_0RD0LB_1LD0RA_0LA0LE_0RC---` | 82729 | G10 |  | Unknown | periodic background with travelling defects |  |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | 98995 | G09 |  | Chaotic 1dCA-like in bouncer | periodic block plus an odd-runs cellular-automaton zone |  |
| `1RB1LC_1LA0RD_1LA0LA_---1RE_1RB0RF_1RC0RA` | 82139 | G09 |  | Unknown | periodic sea with drifting defects |  |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 8646 | G13 |  | Spaghetti | two-ended sweeper over an irregular block word |  |
| `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` | 174142 | G08 |  | Chaotic 1dCA-like in bouncer | two-sided bouncer, blocks 1^(4k+3) 0 with irregular lengths |  |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 143478 | G09 |  | Spaghetti | unary counter beside a chaotic region of odd blocks |  |
| `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` | 75665 | G09 |  | Spaghetti | uniform block plus a binary cellular-automaton zone |  |

## F12. Cryptids and "probviously" halting machines (parked) (48 machines)

**Shared mechanism.** Machines already reduced, mostly with a kernel-checked `halts_iff`, to an explicit Collatz-type map whose orbit must hit a rare value: Antihydra and relatives, Space Needle family, Lucy's Moonlight, the "probviously halting" tetrational machines, doubling between an alternating and a solid block.

**Prior work.** G03 (nine reductions), G13 (seven doubling machines), G06, G07, G01, G02, G04, G10. Both community trackers call these cryptids; we agree. Old groups: G01 (4), G02 (3), G03 (11), G04 (2), G05 (2), G06 (5), G07 (6), G10 (2), G12 (2), G13 (11).

**Next attack.** No thread now. Two exceptions worth an hour each: the "probviously halting" ones (iterate the proved map with big integers as far as memory allows, since a halt would be a proof), and any whose map has a class structure where the halting class might be unreachable.

| machine | id | old group | set | tracker class | our description | notes |
|---|---|---|---|---|---|---|
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | 26350 | G13 | T12 | Quadratic Mess | Collatz-like map on two counters (halts iff an orbit hits a near-power of 2) | cryptid (tracker) |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | 132148 | G03 | T12 | Quadratic Mess | epochs of doubling and draining, halting on rare remainders | cryptid (tracker) |
| `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` | 48788 | G01 | T17 | Bell-like | Antihydra-like m -> 4m/3 with a +6/-1/+4 counter | Antihydra-like |
| `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | 141950 | G05 | T17 | Bell-like | Collatz-like (z -> 4z/3, Antihydra-like counter) | Antihydra-like |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | 167198 | G03 | T38 | Quadratic Mess | Collatz-like (doubling counter, cryptid) | cryptid (tracker) |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | 50372 | G01 | T38 | Quadratic Mess | Collatz-like n &rarr; 3n &minus; 10&middot;2<sup>k</sup> + 3k + 14 with a doubling count… | potential Cryptid |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | 87254 | G03 | T38 | Quadratic Mess | one-number map (3n minus a power of two), cryptid | cryptid (tracker) |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | 35366 | G03 |  | Quadratic Mess | 2D piecewise-linear map (Euclid-like, ×3) | cryptid (tracker) |
| `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | 13743 | G01 |  | Quadratic Mess | 3/2-Collatz on a with a Euclid-like second number b; halts at b = 1 | cryptid (tracker) |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | 174634 | G03 |  | Bell-like | Antihydra-like cryptid | Hydra/Antihydra variant |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | 91443 | G03 |  | Bell-like | Antihydra-like cryptid (4m/3, a counter that goes up on 2 residues of 3) | Antihydra-like |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | 89542 | G07 |  | Bell-like | Collatz-like epochs (y ↦ ⌈3y/2⌉ countdown) | probviously decidable |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | 24009 | G07 |  | Bell-like | Collatz-like epochs (y ↦ ⌈3y/2⌉ countdown) | probviously halting |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | 31371 | G02 |  | Quadratic Mess | Collatz-like halving / 3n/2 map | Space Needle-like |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | 86694 | G02 |  | Quadratic Mess | Collatz-like hole map (division by 3) + bouncer | cryptid (tracker) |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | 53489 | G02 |  | Quadratic Mess | Collatz-like hole map (halving) + bouncer | Space Needle-like |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | 101957 | G12 |  | Cubic Mess | Collatz-like map on block lengths (2-adic valuation map) | Space Needle |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | 25239 | G12 |  | Quadratic Mess | Collatz-like map on block lengths (piecewise linear on 2-adic classes) | cryptid (tracker) |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | 144815 | G06 |  | Quadratic Mess | Collatz-like map on one block length (2-adic halving bouncer) | cryptid (tracker) |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | 166535 | G06 |  | Bell-like | Collatz-like map with a draining counter (Antihydra-like) | Lucy's Moonlight |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 48709 | G06 |  | Bell-like | Collatz-like map with fuel (Hydra-like) | probviously halting |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | 149707 | G13 |  | Cubic Mess | Collatz-like pass map on two counters | potential Cryptid |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | 9785 | G07 |  | Bell-like | Collatz-like walk (Antihydra) | Antihydra |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | 155226 | G05 |  | Bell-like | Collatz-like: 3K/2 map sampled at walls | probviously halting |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | 28830 | G03 |  | Quadratic Mess | Counter machine with a doubling stage (Collatz-like coincidence) | cryptid (tracker) |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | 159080 | G03 |  | Quadratic Mess | Euclid-like subtraction with tripling (cryptid) | cryptid (tracker) |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | 116538 | G07 |  | Bell-like | Hydra-like (3X/2 iteration, mod-4 epoch ends) | probviously halting |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | 135376 | G03 |  | Bell-like | base-6 digit rounds (5n/2 on even blocks), open | cryptid (tracker) |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | 74998 | G04 |  | Bell-like | collatz-like budget counter | probviously halting |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | 20053 | G04 |  | Bell-like | collatz-like budget counter | probviously halting |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | 6741 | G06 |  | Shift-overflow bouncer counter | counter beside a growing block | probviously halting |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | 97525 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | cryptid (tracker) |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | 8084 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | cryptid (tracker) |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | 137865 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | cryptid (tracker) |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | 113619 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | cryptid (tracker) |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | 35167 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | cryptid (tracker) |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | 70028 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | cryptid (tracker) |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | 151878 | G13 |  | Cubic Mess | doubling between an alternating and a solid block | potential Cryptid |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | 21883 | G07 |  | Cubic Mess | doubling bouncer with overflow (parity-protected) | cryptid (tracker) |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | 113170 | G10 |  | Quadratic Mess | doubling marker in a growing block (Collatz-like map on block sizes) | cryptid (tracker) |
| `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` | 118184 | G10 |  | Cubic Mess | merging and splitting blocks of 1s (chaotic, potential Cryptid) | potential Cryptid; tracker: others have worked on it or discussed it |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 130861 | G06 |  | Bell-like | nested exponential counter with a residue-class halt (probviously halting) | cryptid (tracker) |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | 9516 | G13 |  | Cubic Mess | solid block and alternating stretch, erratic sizes | cryptid (tracker) |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | 151747 | G03 |  | Quadratic Mess | subtract-and-triple two-counter map (cryptid) | cryptid (tracker) |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | 50923 | G07 |  | Cubic Mess | three-wheel odometer (doubling counter with carries) | cryptid (tracker) |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | 133227 | G01 |  | Quadratic Mess | two counters (10)<sup>a</sup> 1<sup>b</sup>: b follows an irregular map while a pays (no… | cryptid (tracker) |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | 12891 | G13 |  | Cubic Mess | two long blocks of 1s, regrown from one end | BMO8 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | 107208 | G03 |  | Quadratic Mess | two-counter map (doubling / reset), cryptid | potential Cryptid |

## Reading the tables

- **set**: machines with the same tag are related in `holdouts/related.json` (same table from another start, same run, slowed copy, or same tapes at another pace). They should stay with one thread.
- **old group**: G01 to G13 of the first pass; folders are `holdouts/<machine>/` and `pages/holdouts/<machine>/`, hand-backs `repo/handback/G<nn>-<k>/`. "top" means one of the six `bb6-*` folders.
- **tracker class**: the community spreadsheet's class (`tracker/bb6_new_tracker_vs_ours.csv`).

## Earlier threads

| thread | covers |
|---|---|
| Analyze holdout group G01 … G13 (13 threads) | first and second pass per old group; summaries in `notes/G03-summary.md`, `notes/G10-summary.md`, shared notes in `g02-wip`, `g07`, `g08-wip`, `g09-*`, `g13-wip` |
| Prove two holdouts by closed-set search | 1RB1RD_1RC1LD… and 1RB1LD_0RC1RC…: did not close; `repo/handback/G03-closedset-1`, `repo/wip/closedset-18397-179721` |
| Prove twin machines halt identically | TWIN-1: seven twin pairs proved to run together up to the first break |
| Add equivalence findings to pages | RELATED-1: `holdouts/related.json`, `related.py` |
| Reconcile annotated BB6 holdout tracker | `tracker/*.md`, the busycoq PR list, the Chilczuk method notes |

## Rules for the new threads

- Work in `holdouts/<machine>/` and `pages/holdouts/<machine>/` of the family's machines only; save patches to `repo/handback/<family>-<n>/`. Pushing goes through the push thread.
- A family thread that finds a machine belongs elsewhere says so in its hand-back note instead of working on it.
- Before starting on a machine, check `busycoq-prs/` and `tracker/bb6_new_tracker_vs_ours.csv` again: 26 proofs appeared in ten days.

## Update 18 Nov 2026: busycoq PRs #78 to #96 decide 23 machines (skip them)

DeepMind (Alex Havrilla) opened busycoq PRs #78 to #96 between 14 and 17 Nov. They prove 23 of the 608: 12 halt and 11 never halt. All 23 Rocq files were compiled on busycoq's BB6 branch (33209bc) with Coq 8.20.1 on 18 Nov. Every one compiles, its transition table is the machine, and 22 are closed under the global context; PR #81 uses only Coq's primitive 63-bit integer axioms. They are recorded as decided ("outside", Rocq) in busy-beaver-explorer's `holdouts/external.json` and each machine's `status.json`. `families.json` lists them per family under `claimed_outside_78_96`; work queues should skip them. The full table is in `notes/busycoq-prs-78-96.md`.
