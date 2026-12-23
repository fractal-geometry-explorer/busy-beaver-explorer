# Equivalence screen at the level of reduced systems (4 December 2026)

Item 1 of `notes/next-30-20261204.md`: look for holdouts that follow the same reduced system as another holdout or as
a decided machine, up to renaming of modes, mirroring and affine changes of the counts. The cell-level re-sync screen
of [EQUIVALENCES.md](EQUIVALENCES.md) only finds pairs whose tapes agree cell by cell; this one does not need that.

**Result.** The screen recovers the known relations (96% of busycoq's equivalence classes that it can test) and finds
four new relations among open holdouts. None decides a machine. A fifth, first rated weak (`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` with `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`), turned out to hold at every turn on follow-up (section below). One of them transfers a much deeper run:

| Pair | Family | Relation found | Evidence | Level |
|---|---|---|---|---|
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` and `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | R15 (3/2 map with a word) | The same orbit of the same map: at every phase the word is the same and the counters differ by exactly one (k = n + 1). The two word maps agree on every word state reachable without passing `11111` or `1111011`, including the halting entries reached that way; they part only after those words. | Joint run of both trusted phase maps for 2,000,000 phases with exact integers: the correspondence holds at every phase, 42 joint word states, no halt. Joint breadth-first search over all parity sequences: no disagreement before the word `11111`. | trusted |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` and `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | R04 (base-4 counters with timers) | Identical tapes at every left turn. The tables are the same up to the renaming A→F, B→A, C→B, D→C, E→D, F→E except in two transitions (X's C1 and E1); both halt only on reading a 1 in the renamed state. The right-going sweeps differ (X writes long runs of 1s that Y does not), and the left sweeps restore the same tape. | Whole-tape comparison at every left turn: equal at 29 of 30 (all but the first), through 2·10^11 steps of each machine. Now proved: `R04.halts_iff` in `R04-pair/lean/Pair.lean` (kernel). | **proved (Lean, kernel)** |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` and `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | F10 (block-splitting mess) | X is Y with every block of ones doubled: at every right turn, X's list of 1-runs is exactly twice Y's (1^2 for 1^1, 1^234 for 1^117, ...). X takes about 6 times as many steps. | List of 1-runs compared at every right turn: 473 of 474 agree (all but the first), through 1.2·10^11 steps of X and 2.0·10^10 of Y. Now proved: `F10.halts_iff` in `F10-doubling/lean/Doubling.lean` (kernel). | **proved (Lean, kernel)** |
| `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`, `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`, `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` (F07) with `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`, `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` (R06) and the halting `1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---`, `1RB0LE_1RC1RB_1LD0RE_1LA1LC_1RB0LF_0LC---`, `1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---` | the PR 93 chaotic-bell cluster | Three groups with identical left turning points: (a) open `1RB1LD_1RC0LA_...` with halting `1RB0LE_1RC1RA_1LD0RE_...`; (b) open `1RB0LE_0RC1RA_...` and `1RB1RE_1RC0RF_...` with halting `1RB1RD_1LC0RE_1LD1LC_1RA0LE_...`; (c) open `1RB0RF_0LC1LB_...` with open `1RB0RF_0LC---_...` (offset by one cell). Three open machines are, at this resolution, on the same run as a machine known to halt. | Left extents equal at the last 90 to 94 turns of 3·10^10-step runs. | heuristic (simulation) |

What follows from each:

- **R15 pair.** The 2,000,000-phase run of `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` (no halt, k with 1.17 million
  bits, about 10^704,000 steps) is also a run of `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`, whose own deepest run was
  20,000 phases of its map (3.08·10^210,185 steps with the region-memo accelerator). Both rest on trusted phase
  tables read off simulation. The two machines halt together as long as the orbit never reaches the word `11111` (or
  `1111011`); the 42-phase route to a halt that both pages describe is the same route. A proof would need both
  phase maps in Lean (only the zigzag rounds are proved today) and then a statement about the joint word graph.
- **R04 pair.** If the left-turn tapes agree forever, the halts agree as well (both machines halt on the same read in
  corresponding states, and the halting read happens on a left sweep in both runs). `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`
  has been run to 10^70,169 steps with an accelerator; `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` only to 3.19·10^314.
  Proved since (`R04.halts_iff`, [`R04-pair/`](R04-pair/README.md)): a joint machine with a mark for each cell where
  X has 1 and Y has 0 runs both, one step of X to one or three of Y, and a 3-cell closed tape language shows a mark is
  read only where they agree. So the deeper run transfers: X runs about 3·10^70,168 steps without a halt (trusted, as
  the accelerator is).
- **F10 pair.** One question instead of two, if the doubling holds: X's run is Y's with each 1 replaced by 11 away
  from the head. The obvious proof is a simulation relation up to the homomorphism 1 → 11, 0 → 0 with a bounded
  defect near the head. Proved since: the two halt together (`F10.halts_iff`, see the follow-up below).
- **PR 93 cluster.** Following the same turning points as a halting machine means the open machine reaches the
  configurations where the halting one stops; whether it stops there depends on the transitions in which they differ.
  `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` was already known to be "PR 93's table with its halt moved". New:
  `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` follows the same run (PR 93's), and
  `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`, whose counter rule was not decoded, follows the run of
  `1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---`, proved to halt by busycoq PR 82. So PR 82's and PR 93's Rocq engines
  are the natural tools for these two: drive them to their partner's halting configuration and see what they do
  there.

## Follow-up: the PR 82 and PR 93 partners at their halts, and the F10 doubling

- **The two halting partners are one table.** Busycoq PR 82 (`1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---`) and PR 93
  (`1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---`) both prove their halt by running the same source table,
  `1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---` mirrored, started in state B (PR 82) or C (PR 93), with the same fast
  engine. Driving the engines to the end: PR 82's halts after 2,160,350 fast steps, on a tape of about 10^72 cells;
  PR 93's halts after 2,452,241 fast steps. In PR 93's last states the right side holds the word `100` repeated about
  3.1·10^420 times, and the final round trip crosses all of it (between 30 and 10 fast steps before the halt).
- **The exact relation for group (b).** At every right record of `1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---` where it
  enters the new cell in state D (or A), `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` is in state B (or C) with the same
  tape followed by `11` (or `10`), two cells further right. This holds at 75 of the 76 right records in 3·10^9 steps (all but the first). It is
  the same shape as group (a), where `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` carries `11` or `10` after the tape
  of `1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---`.
- **The relation depends on the tapes the run reaches.** Started from 300 right-record tapes of the halting machine,
  both machines of group (b) reach matching right records after one round trip, 300 of 300. With one random cell
  flipped first: 267 still match, 9 diverge without halting, in 21 only the open machine halts, and in 3 only the
  halting one does. Group (a) behaves the same way. So nothing local forces the open machine to halt where its
  partner does, or to run on. Whether `1RB0LE_0RC1RA_...` stops at PR 93's halting configuration is decided by a
  round trip over about 10^420 words. That needs an accelerated engine for the open machine itself (the 21 macro rules
  of PR 93 restated for its table). Neither pair gives a halting lead or a proof yet.
- **F10 doubling: no step-level simulation.** Exact re-synchronisation under 1 → 11 happens only around right turns
  (Y's C, D and E states against X's E, A and E). Between turns, X makes many short back-and-forth trips that Y
  doesn't make, and X's tape near the head is not an image of Y's for thousands of steps. A simulation up to
  1 → 11 with a bounded defect near the head therefore doesn't exist. A proof has to give both round trips in closed
  form and compare them.
  **Done:** [`F10-doubling/`](F10-doubling/README.md) gives both round trips as one map on lists of block lengths
  and proves in Lean, by the kernel alone, that X halts from blank tape if and only if Y does (`F10.halts_iff`).

Pairs found among machines that are all decided already (busycoq PRs 115 to 119: `1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA`,
`1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC`, `1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE`,
`1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA`; and the non-halting `1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA`,
`1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF`, `1RB0LF_1LC0RE_0LD1LC_1LA---_0RB1RA_0LE1LF`,
`1RB0LF_1LC0RE_0LD1LC_1LA---_0RB1RA_1LC1LF`) confirm that the screen finds reduced-level relations: the first four
share DeepMind's pair-stack classes (`PR115_119Dispatch.v`), which the cell-level screen never linked.

The weak match `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` (F02) with `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`
(F03), flagged here at first because its turning points agreed for only 21 turns, is a real relation of the same kind
as the R04 pair; see the next section.

## Follow-up: the F02/F03 pair (same turns, different middles)

`X = 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` and `Y = 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`.

- **The tables.** Renaming Y's states E, F, B, C, A, D to A, B, C, D, E, F turns Y into
  `1RB0LD_0RC---_1LD0RF_0LE0RC_1RC1LF_0LA1LB`, which is X except in two transitions: X's D1 is `0RA` where Y's is
  `0RC`, and X's E0 is `0RA` where Y's is `1RC`. Both halt only in X's B reading a 1, and B is entered the same way in
  both (A0 `1RB`, F1 `1LB`), so the halting contexts are the same: `A> 0 1` and `1 F> 1`.
- **The turns agree at every turn, not 21.** From the third turn on, every record turn of Y is X's turn shifted by
  one cell (Y's left extent one less, its right extent one more, same side): 50 of 50 shared turns through 10^11 steps
  of each (X's 52nd turn at step 38,261,399,676, Y's at 35,830,421,385, both at width 253). The left end grows by 2 to
  12 cells per turn in an irregular pattern, so this is not just two linear growths agreeing. As a forward test, Y's turns 53
  and 54 (steps 98,632,219,788 and 100,166,594,422) predicted X's: X made them at steps 345,032,753,515 (right, left
  extent 204, right extent 57, state F) and 351,027,356,421 (left, 205 and 58, state D), exactly as predicted
  (project job `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB-turn53`). So 52 of 52 turns now agree. Continued on 5 December: Y's turns 55 to 60
  (2.06·10^11 to 7.52·10^11 steps) predicted X's, and X made all six exactly as predicted (side, both extents and
  state), the last at step 2,866,465,991,975, including the overflow turn 57 where the left end grows by 12 cells.
  So 58 of 58 turns agree. Y's turns 61 and 62 (1.28·10^12 and 1.29·10^12 steps, extents 242/66 and 243/67) predict
  X's at 243/65 and 244/66, not yet run. Jobs `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB-turn53` and
  `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB----turns` in the project folder. Started from the tape
  of either machine at any of its turns 31 to 47, the other machine reaches the same next two turns.
- **The time does not agree.** The step counts at corresponding turns are in ratio X/Y between 0.82 (early turns; 0.86 at turn 51:
  29,258,603,277 against 33,987,424,100) and 3.5 (turn 53), with no trend. So
  this is not a slowdown of one machine by the other.
- **The tapes agree at both ends and differ in the middle.** At the turns after step 10^6 the tapes agree on the
  right 65 to 88 cells and the left 8 to 54 cells (the base-3 `110` block); in between, up to 80 cells differ. The
  difference grows with the run. Between corresponding left turns (X: steps 527,885,991 to 1,435,170,377; Y:
  230,340,544 to 441,608,368) the head crosses each of the right 50 cells exactly as often in both runs except at three
  spots, and crosses the left block with the same ×3 profile per `110` word; the middle profiles differ.
- **Where the runs part.** Where X takes D1 then A0, B0 (`D> 1 0 0` becomes `0 1 0` with C one cell further), Y makes
  an 8-step detour `C0 D0 E0 C0 D1 C1 F1 B0` (in X's names) and comes out in the same state on the same tape, after
  which both runs make the same steps again. In the right part of the tape these detours always re-synchronise;
  in the middle they do not, which is why the middles drift apart while the ends stay equal.
- **Not a local halting equivalence.** Started from 400 perturbed turn tapes (1 to 3 random cells flipped,
  `perturb_pair.py`): 313 give the same outcome and turns in both (44 halt in both), 81 differ only in how far each
  got in 2·10^8 steps, 16 give different turns, and in 5 only one machine halts. Four of those 5 are the flip of the
  cell next to the head at the left end, where X's E0 = `0RA` reaches `A> 0 1` in 3 steps and Y's `1RC` does not; in
  the fifth, Y halts after 418 steps and X runs on. On the blank-tape run the context `A> 0 1` never occurs in X (the
  cell right of A is always 0), so these tapes are off the reachable set. Nothing local makes the two halt together.

**What this gives.** One open question would cover both machines if the turn relation were proved, because the turn
sequence is what both runs are made of; but the relation is not a cell-level simulation (the middles differ), so it
can only come from the counter rule, which is unknown for both (`1RB1LD_1LC0RD_...` has a measured mixed-radix visit
profile). A proof would need both counters in closed form, or a simulation of Y by X up to a rewriting of the middle
words. Level: heuristic (simulation).

**The counter behind it, and why the turn relation is not proved here.** Measured with `visits.py` of
`1RB1LD_1LC0RD_..._0RB---` (now taking the machine as an argument) and `tools/py/eqvscreen/sections.py`: cut the
tape into words `1^a 0^b`; the words `110` (and `11000`) are base-3 digits, and the runs of `10` / `1000` words between
them are sections. Between two turns, the head crosses consecutive base-3 words in the ratio 3, and across a section
in the ratio 3/2^k with k the section's number of binary digits:

| machine | stretch | ratios across the sections, left to right from the busiest word |
|---|---|---|
| `1RB0LD_0RC---_...` | steps 527,886,000 to 545,000,000 | 3/16, 3/16, 3/4, 3/4, 3/16 |
| `1RB1LD_1LC0RD_...` | steps 230,340,600 to 249,136,500 | 3/16 (left of it), 3/8, 3/8, 3/4, 3/4, 3/64 |

Inside a section the per-word ratios differ between the machines (`1RB0LD_...` splits 3/4 as 3/8 · 2,
`1RB1LD_...` as 3/10 · 5/2), but the product across each section is 3/2^k in both. So both machines are the same kind
of counter: base-3 digits linked by sections that pass carries on at the rate 3/2^k, which is not an integer. When the
next carry reaches a digit depends on a residue that changes with every pass, as in a Collatz-type map, and the
extensions come at irregular times (factors 1.8, 17, 3.0, 2.8, 2.0, 10, 12 between consecutive right turns of
`1RB0LD_...`). This explains why the turns agree: each machine's sections have the same rates and so make the same
carries at the ends. Proving the turn relation would need each section type written as a transducer of carries, and
a proof that the two machines' transducers for each section type give the same output (their internal states, the
middle words, differ). Because the map is Collatz-like, this was recorded and not pursued further.

**The registers (5 December 2026).** Watching one stretch of tape at every input (`tools/c/cutvis.c`,
`tools/c/leftvis.c`) gives the parts of the counter exactly:

- *Ternary digits.* In the left block of both machines a digit is a 3-cell word that steps `010` → `011` → `001` →
  `010` on each input and passes a carry to the left when it wraps: an ordinary base-3 odometer counting from its
  right end (`1RB0LD_0RC---_...` from step 527,885,991: 60 inputs, every digit change follows this rule).
- *Binary registers.* A section of k binary digits holds a number x, one bit per 4 cells (a `00` slot is 1, `10` is
  0, with a fixed `10` between slots). Each input sets x to x − c mod 2^k, with c = 1 or 3, and the register passes a
  borrow on when it wraps. So a register passes on c/2^k of its inputs, which is where the measured ratios 3/2^k
  come from.

| machine | register (cells from the left end) | rule | changes checked |
|---|---|---|---|
| `1RB0LD_0RC---_...` | 43–58, from step 527,885,991 | x − 3 mod 16 | 44, no exception |
| `1RB1LD_1LC0RD_...` | 66–70, from step 230,340,600 | x − 1 mod 4 | 199, no exception |
| `1RB1LD_1LC0RD_...` | 77–85, same run | x − 3 mod 8 (fed by the borrows of the one before) | 50, no exception |
| `1RB1LD_1LC0RD_...` | 92–96, same run | x − 3 mod 4 | 19, no exception |

Both machines are built from the same parts, but at matching times they group the bits differently (here one
4-bit register against 2- and 3-bit registers), and a chain of registers that subtract 1 or 3 is binary arithmetic
by 3 interleaved with base-3 digits. That is the Collatz-like core. The turn relation would follow if the two
machines' tapes encoded the same numbers at each turn, only grouped differently; testing that needs a decoder for
whole tapes (the slot phase of each register changes at each sweep), which is the next step.

Two follow-up measurements narrow this down. The inputs at the busiest cell between corresponding turns are not
equal (`1RB0LD_...` gets 1.1 to 3.4 times as many as `1RB1LD_...`, the same factor as the step counts), so the two
tapes do not hold the same number. What the turns share is simpler: the right end grows by one cell per turn in
both, and the left end grows by 9 cells at most left turns and by 12 at turns 28, 34, 42 and 50, in both machines.
At those turns the left block of `011` digits is about as long in both machines (4 and 4, 5 and 5, 10 and 10, 15
and 16 digits) and gains a digit. So the shared quantity is the turn at which the left base-3 block overflows.
Explaining why that turn is the same in both is the open part.

Reproduce:

```
gcc -O2 -o turnsnap tools/c/turnsnap.c; gcc -O2 -o runfrom tools/c/runfrom.c; gcc -O2 -o crossprof tools/c/crossprof.c
./turnsnap 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 100000000000 > x.txt     # about 8 min each
./turnsnap 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- 100000000000 > y.txt
./crossprof 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 527885991 1435170377 > cx.txt
./crossprof 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- 230340544 441608368 > cy.txt
python3 tools/py/eqvscreen/perturb_pair.py 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB \
    1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- EFBCAD x.txt 20 39 400 1
```

## Follow-up: both open machines run past their partners' halts

- **One more table identity.** The two open machines are one table too: `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` is
  `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` under A→B, B→C, C→D, D→E, E→A. Mirrored, both are
  `o_tm = 1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA`, started in A (PR 82's open partner) or in B (PR 93's), just as
  the halting partners are `src_tm` started in B or C.
- **The open table carries the partner's tape with one extra 1 next to the head.** In the mirrored frame the open
  machine's forms are `CfgR = l {E}> 10100 r`, `CfgL = l <{B} 11 r` and `CfgJ = l <{C} 1100 r`, against PR 82's
  `l {A}> 0100 r`, `l <{B} 1 r` and `l <{C} 100 r`. With these forms all 21 macro rules of busycoq PR 82 and its 6
  scan lemmas hold for `o_tm` (raw states A,R / B,L / C,L of `src_tm` become E,R / B,L / C,L of `o_tm` with a 1 put
  in front of `r`). They passed 200 random tests each (random far tape, parameters up to 6), and the thread
  "Build a trusted Quick_Sim-style simulator" proved each of them for all parameters by symbolic simulation, independently
  of the engine (PR 813, `tools/tqs/pr82_open_rules.py`). All 18 tape rules of PR 93 check with the same forms.
- **Engines for the open table.** `OD2.v` is PR 82's file reduced to its definitions, with raw steps on `o_tm` and three
  extra modes for the mapped raw states; the macro steps are PR 82's, unchanged. `OD3.v` is the same change to PR 93's
  file. All 7,139 `OD2` states with tapes up to 3,000 cells occur, in order, in the first 9.2 million steps of direct
  simulation of `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`; `OD3`'s first states also occur exactly.
- **PR 82 pair.** PR 82's own engine (Coq 8.20.1, `vm_compute`) halts `1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---`
  at fast step 2,160,350, on a tape of about 5.4·10^72 cells. The halt comes at the end of a round trip over the whole
  tape: the last right record is about 4,770 fast steps before the halt, the head reaches the far end about 1,440 fast
  steps before it, and the machine stops (state F reading 1) 1,264 cells from the frontier. `OD2` runs
  `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` for 33,554,432 fast steps without halting, to a tape of about 2^872
  (≈ 10^262) cells.
- **PR 93 pair** (thread "Find equivalent reduced machine models", `pr93-open/RESULT.md`). Side by side, log2 of the
  tape length is the same for both machines up to 2^20 fast steps (990 at 1,048,576). The partner
  `1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---` halts at 2,452,241 (about 2^1400 cells), while
  `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` is still running at 4,194,304 fast steps on about 2^1839 ≈ 10^553 cells.
- **Verdict.** Neither open machine halts where its partner does; both run on far past it. Neither pair gives a
  halting lead, and both machines stay open. What is still missing for a rigorous statement: the soundness of the
  composed engine for `o_tm` (PR 82's call and digit lemmas are proved from the 21 rules with arbitrary far tape, so
  porting their proofs should be mechanical), and anything about what happens after the runs end.

Files: `eqv-screen-20261204/followup-pr82-pr93-f10/pr82-engine/` (PR 82 pair: `OD2.v`, `PD.v`, queries, `rules.py`,
`scans.py`, `verify_dump.py`) and `pr93-open/` (PR 93 pair) in the project folder.

## Second pass: deeper signatures for the untested holdouts

The first pass could not test 290 open holdouts (fewer than 32 turns on a side in 10^9 steps; mostly counters whose
record grows geometrically on one side). Their signatures were recomputed from accelerated runs:

- `tools/py/eqvscreen/recsig.py` runs `rleaccel_rec.RecSim` (Ligocki-style rules, levels 2+) and records the same
  events as `recseq.c`. The blank tape beyond the visited part is its own symbol and the partly visited outermost
  block is tagged, so no rule may read either: every record cell is made by a plain macro step, where the depth
  reached into the block is computed cell by cell. The extents are therefore exact at any block size.
  `tools/c/recsigc.cpp` is the same change to `rleaccel.cpp` (faster, level-1 rules, counts below 2^100).
- Checks: on 24 holdouts both programs agree with `recseq.c` on every event past the first block window (with a back
  block, the K cells left of the origin are carried from the start, so events with an extent of at most 2K + 1 are
  dropped), and with each other on every common event.
- Runs: all 290 for 90 s each with `recsig.py` (block size from the `rleaccel.cpp` sweep), then the 81 that reached
  20 to 31 turns per side for 80 s each with `recsigc`. They reach 10^8 to 10^17 steps. Turns come about once per
  factor of 1.5 to 3 in the record, so deeper runs add few: **56 of the 290 now make at least 32 turns per side**,
  116 at least 20 and 178 at least 14. The rest need an event other than a new record.
- Screen: the 10^9 signatures with the deep ones substituted (`tools/py/eqvscreen/merge_deep.py`), then `match.py`,
  `verify.py` and `report.py` as before, over the 457 candidate pairs that involve one of the 290.

**Result: one relation new to the screen's list of known ones**, between two Bell-like (3/2) machines. It was already noted in
[`bb6-vampire-family/README.md`](../bb6-vampire-family/README.md) (orbit O2, n differing by a constant), which `known.py`
does not read; the R15 pair above is that family's orbit O4. Both are now proved at the level of the family's map
(`bb6-vampire-family/lean/Orbits.lean`, see the follow-up below):

| Pair | Relation found | Evidence | Level |
|---|---|---|---|
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` (X) and `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` (Y) | At every left record of X (state F), Y is at a left record in state C with the same tape followed by `1111` (or by `1` at X's short double turns, where Y has one turn for X's two). The turning points agree up to constants: R(Y) = R(X) + 5, L(Y) = L(X) - 1. | Turning points: 35 turns per side, through 10^16.9 steps of each (`recsigc`, 6b). Whole tapes (`tools/c/prefixeq.c`): 21 of 23 left records through 2.1·10^10 steps, all but the first two. | heuristic (simulation) |

X has the same table as `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` (the R15 machine above) started elsewhere, and Y has
the same table as `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` and `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE`
(`related.json`), so the pair is the R15 relation's counterpart on the other start states. Both halt only by reading a
1 in state B. X's own page decodes a phase map run for 63 phases; Y's runs its map for 10,000 samples (m of 1,762
digits). If the prefix relation is proved (a round trip of X followed by its suffix `1111` behaves like a round trip
of Y), Y's deeper run would say whether X can halt there; nothing is proved yet.

Also found again at this depth (positive controls): the R04 pair above, now 34 turns per side (strict threshold),
the R15 pair, and the F05 family (`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` and its relatives, listed in
EQUIVALENCES.md). No match with a decided machine.

Reproduce (the runs and their outputs are in the project folder `eqv-screen-20261204/deep-20261204/`):

```
python3 tools/py/eqvscreen/recsig.py MACHINE 6b 90 800        # one line per machine, recseq format
g++ -O2 -o recsigc tools/c/recsigc.cpp && ./recsigc MACHINE 6b 1e18 --seconds 80 --maxev 1000
python3 tools/py/eqvscreen/merge_deep.py rec_1e9.txt sig_py_90s.txt sig_cpp_80s.txt > merged.txt
python3 tools/py/eqvscreen/match.py merged.txt; python3 tools/py/eqvscreen/verify.py merged.txt pairs.json 100000
gcc -O2 -o prefixeq tools/c/prefixeq.c && ./prefixeq 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF 1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA 30000000000
```

**Follow-up (Lean).** In the vampire family's terms, `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` runs the core with
F0 = 1RB and `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` the core with F0 = 1LA. Their E-event maps agree exactly after a
shift of the block by 4 (`VOrbit.orbit_la_rb`), and with the F0 = 1LC machine `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` by 2.
`O2.halts_iff`: the three halt together once the orbit is settled (stays in the table, or meets a halting entry). The
exact run of the third machine's orbit meets a halting entry at pass 731,899,010,930 with every context in the table,
so all three halt by that computation (trusted; a Lean proof needs the 2-adic checker run). The R15 pair is orbit O4:
`O4.halts_iff`.

## Method

**Signature.** Run every machine from blank tape for 10^9 steps (`tools/c/recseq.c`). Each time the head sets a new
record on the side opposite to the previous record, write down the side and both extents. This gives two sequences per
machine, R_i (how far right the head got before turning back the i-th time) and L_i. They depend only on the run, not
on the names of states or symbols, and they are mirrored by swapping R and L.

**Canonical form.** If two machines follow the same reduced system with counts related affinely (count' = a·count +
b, the turn index shifted, and a drift linear in i), their second differences satisfy Δ²R' = a·Δ²R. So each window
of 12 consecutive second differences is divided by its gcd and its sign is normalised; windows that are nearly
constant or geometric are dropped (every counter would match every other). Windows are hashed (`match.py`); two
machines sharing windows are candidates. `verify.py` then aligns the whole sequences (shift −60 to 60, same or
mirrored sides) and measures the longest run up to the end of the data over which Δ² of one is a fixed multiple of
the other. A pair is reported when both sides agree on at least 95% of at least 30 turns.

**Known relations.** `known.py` joins `related.json` (same table, same run, slowed, same tapes), the `together` list
of `reductions.json`, busycoq's equivalence classes (`notes/busycoq-eqv-scan-20261204/res.json`) and the sibling
notes of DeepMind's stack-reduction table. A pair is new when it joins two classes of that union.

**Checks for the candidates.**
- `tools/c/evcmp.c`: runs two machines turn by turn and compares their lists of 1-runs with a scale factor.
- `tools/c/tapeeq.c`: compares whole tapes at every left (or right) turn.
- `couple.py`, `jointorbit.py`, `jointbfs.py` (in `tools/py/eqvscreen/`): couple the two R15 machines' own trusted
  phase maps (`py/phases.py` of the first, `py/wordmap.py` of the second).

## Positive control and coverage

Signatures were computed for all 608 holdouts and 559 of the 688 busycoq partners of their equivalence classes (the
last 129 partners were cut off by the time limit; they matter only for the control). Recall on relations where both
machines make at least 32 turns in 10^9 steps:

| known relation | testable pairs | found |
|---|---|---|
| busycoq equivalence classes | 203 | 194 |
| same tapes (`related.json`) | 26 | 25 |
| proved together (`reductions.json`) | 2 | 2 |
| same run (`related.json`) | 2 | 2 |
| same table, other start (`related.json`) | 61 | 9 (expected: different runs) |
| DeepMind sibling notes | 28 | 2 (expected: siblings, not equivalences) |

**Coverage.** 197 of the 493 open holdouts make at least 32 turns on each side in 10^9 steps, and 342 make at least
14. The others (mostly exponential counters, whose tape grows slowly) give sequences too short to compare. For them
the same idea needs a deeper accelerated run, or an event other than a new record.

## Rerun against the machines decided since 4 December (21 December 2026)

Item 11 of `notes/brainstorm-30-dec21.md`; the companion embedding rerun is in
[EMBEDDING_SCREEN.md](EMBEDDING_SCREEN.md). With today's statuses, the components of `report.py 0.9 20` contain
none of the 34 holdouts decided since this screen ran (`tools/embed/decided_since_dec04.txt`); the only scored
pairs with a newly decided machine and a high score are pairs of two decided machines (for example the two
vampire-family halters `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` and `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`).

Deeper signatures: the turning-point sequences of the 152 open or newly decided machines whose tape stays under
30,000 cells at 10^9 steps were taken to 10^10 steps (`recseq 10000000000 20000`) and merged with the 10^9 ones of the
other machines. `match.py` then gives 4,508 candidate pairs (4,137 before), 486 of them between an open and a decided
holdout and 91 with a newly decided one. Scored by `verify.py`, 12 pairs reach score ≥ 0.9 over ≥ 20 turns, all of
them the PR 82/93 chaotic-bell cluster of the table above (halts known not to transfer); none involves a newly
decided machine, whose best score with an open machine is below 0.1. No new relation. Files: project folder
`embed-rerun-20261221/` (`rec_mix_1e10.txt.gz`, `pairs_od.json`, `reduced_open_decided_1e10.json`).

## Reproduce

```
gcc -O2 -o recseq tools/c/recseq.c
./recseq 1000000000 20000 < machines.txt > rec.txt          # one line per machine (about 1 h on 4 cores for 1,296)
python3 tools/py/eqvscreen/match.py rec.txt                 # pairs.json
python3 tools/py/eqvscreen/verify.py rec.txt pairs.json 100000   # verified.json
python3 tools/py/eqvscreen/report.py 0.95 30 verified.json  # new components with standings
python3 tools/py/eqvscreen/jointorbit.py 2000000            # the R15 pair, 2,000,000 joint phases (about 4 min)
```

The raw signatures, `pairs.json` and `verified.json` of this run are in the project folder
`eqv-screen-20261204/`; the follow-up scripts and the PR 93 dumps are in its `followup-pr82-pr93-f10/`.
