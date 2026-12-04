# One-counter closed tape languages: result (4 December 2026)

Item 12 of the 4 December list: the smallest step beyond regular closed tape languages, where each side of the
head is a finite automaton plus one integer counter. Tools: [`tools/occtl/`](../../../tools/occtl/).

**Result: no machine was decided. No open holdout, and none of the 127 decided controls, has a one-counter
language of the shapes searched.** Most of the negative statements are exhaustive. No verdict was wrong, because
none was given.

## The object

A configuration is abstracted to its state, its head cell, and for each side:
- the `k` nearest cells, kept exactly;
- `(q, c)` for the rest of that side. `q` is the state of a deterministic automaton reading the rest from the
  blank end towards the head, and `c` is a counter that grows by `a[q][x]` in {0, 1} per cell.

A closed set of such tuples that contains the blank start and no halting tuple proves non-halting. With counters
that saturate above a bound B the set is finite (mode T, a sound certificate). With exact counters (mode X), a
halting tuple reached with all counters at most B is reached by the same path at any bound. That rules the
abstraction out completely, including any relational invariant between the two counters (for example
"left count at least right count"), so the Spacer stage is only worth running on what survives X.

## What was run

1. **Fixed menu, all 568 machines** (498 open machines of the 515 list plus the 70 decided never-halting holdouts):
   windows k = 0..7, and 9 rest automata per side (count of 1s, length, inner zeros, number of blocks, the same
   with the last cell remembered, no counter, closed blocks), so 648 abstractions per machine, at B = 60.
   **Every abstraction of every machine reaches a halt in mode X**, except 13 that hit the 5-million-state cap on
   `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`. Spacer had nothing to work on.
   Per machine: [`one-counter-ctl-sweep.tsv`](one-counter-ctl-sweep.tsv).
2. **Learned automata, counterexample-guided** (`cegar.py`): a SAT solver chooses both automata and the
   increments; each halting path found by `occ2 X` blocks the automaton facts it used.
   On all 127 machines of the positive-control benchmark (`holdouts/benchmark`), at B = 40:
   - **2-state automata with any increments: exhausted for every window k = 0..4 on every machine.** No such
     language exists.
   - 3-state automata: the 100-second budget per machine was not enough to finish.
   Per machine: [`one-counter-ctl-bench.tsv`](one-counter-ctl-bench.tsv). Benchmark gate for N4: **failed (0 closed)**.
3. **The six N4 controls (regular or pushdown proofs), 3-state automata, 700 s each search:**

   | machine | k = 0 | k = 2 |
   |---|---|---|
   | 1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF (busycoq PR 112) | exhausted (100,955 candidates) | limit (149,929) |
   | 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA--- | exhausted (32,067) | exhausted (44,878) |
   | 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE | exhausted (129,548) | limit (101,315) |
   | 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD | exhausted (40,863) | exhausted (65,539) |
   | 1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE--- | exhausted (101,165) | limit (110,074) |
   | 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF | exhausted (33,568) | limit (96,651) |

4. **Sanity checks on random machines.** Of 3,400 random 4- and 5-state machines, 2,148 run 5,000 steps without
   halting, and mode T proves all of them. 874 of these needed a counter, because a bare window of up to 7 cells failed.
   So the tool works and the counter adds power on easy machines. Mode X never left a survivor among those for
   Spacer either.

Because the open sweep (1) found nothing and the gate (2) failed, the learned search was not swept over the open
machines. The fixed-menu sweep already covers them for the menu.

## Why it fails

In mode X the abstract halts come at depth about 90 breadth-first levels, with small counter values. The
abstraction loses the *local* structure of the tape beyond the window long before counting matters. That fits the
earlier result that no two-sided DFA with up to 11 states closes (`satctl.json`). A counter only helps once the
regular part is already nearly right, and for these machines the regular part needs automata much larger than 3
states. The proofs that do exist for the N4 controls use re-tokenised tapes (PR 112: tokens `1` and `10`, a 10-state
DFA on token pairs, plus assume-guarantee summaries), not a counter on raw cells.

## What would be needed for another try

- Counters on top of a *large* learned automaton: for example the n-gram CPS sets or the PR 112 token DFA, with
  the counter added as a refinement where that automaton's closure check fails. The search here cannot reach
  4 or more states in reasonable time.
- Counters over tokens (run lengths) rather than raw cells.

Neither is cheap, and the evidence above (zero survivors even at small sizes) suggests a low chance per machine.
