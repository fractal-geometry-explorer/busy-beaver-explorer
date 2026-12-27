# FAR certificates with computed automata

Tools for busycoq's FAR checker (`verify/CTL.v`, module `FAR`, BB6 branch). That checker keeps the tape on one side of
the head exactly (as a stack) and abstracts the other side by a DFA that is read from the blank far end toward the
head. The DFA may be any computable function, so a certificate can be a generated table or a program.
Upstream's `verify/SpaghettiS16FAR.v` (commit 69c20cb) builds its DFA from crossing histories of sampled round trips.
The goal here was to make that generator generic. The checker, the Coq output and an automatic tape grammar work. The
abstraction that decides which tapes to sample is still machine-specific, so **no new machine is proved yet**.

| file | what it is |
|---|---|
| `farclosure.h` | busycoq's FAR closure, event for event (`h2s`, `h3s`, `ret2`, `ret3`, `retL`, `pre23`, `pre32`, `pre33`, `pre3L`, `dfa_trans`), for a lazily computed DFA. `FARTRACE=1` prints the chain of events that reached a halt |
| `far_table_coq.py` | writes a closed DFA (a `.dfa` table from the tools below) as a Coq file: two primitive arrays and a lookup, checked by `FAR_decide_nonhalt_spec`; a mirrored certificate is turned back with `Flip.flip_halts_c0` |
| `spagport.cpp` | a C++ port of the generator in `SpaghettiS16FAR.v`, with exact labels instead of hashes, plus switches for ablations |
| `xfar.cpp` | learner 1: labels (crossing histories of the current and previous epochs, optional tape windows), edges seen in the run. `DFATEST=1` instead loads the hand-written DFA of `verify/M_1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LFHHH_1LB1RF.v` (the validation oracle) |
| `hfar.cpp` | learner 2: Hennie's crossing-sequence construction. Labels are (tape window at the epoch start, side, crossing sequence), and every locally consistent edge is added (`FULL=1`: whole-epoch sequences with a progress index). Also pairs the DFA with the exact far-end prefixes of the first `T0` steps, as upstream does |
| `sigfar.cpp` | learner 3: classes of right-hand words by their behavioural signature to depth d (exit state and, recursively, the signature of the rewritten word, for every entry state) |
| `ktfar.cpp` | learner 4: k-tails state merging on the prefix tree of all right-hand tapes of the run |
| `tokfar.cpp` | token front end: the DFA is a fixed tokenizer (cells, zero runs, one runs or run-length tokens with a cap) times a small token DFA, found by lazy depth-first search or taken as a window of the last k tokens with a count mod m. Swept over all open holdouts on 4 December 2026 without a closure (60/60 random non-halting controls close); notes in `/mnt/project-files/notes/tokfar-20261204.md` |
| `blkfar.cpp` | block front end: tokens are the blocks of DeepMind's stack reductions (`dSym` runs as digits, seen exactly below a cap and mod M above it; `sSym` runs as separators), times a window automaton (optionally with the set of tokens seen, the digit count mod m, or a digit sum mod m) or a DFS-searched token DFA. On the 127-machine benchmark of decided holdouts on 4 December 2026 it closed none and gave no wrong verdict (60/60 random non-halting controls close), so it was not swept over the open machines; notes in `/mnt/project-files/notes/blkfar-20261204.md` |
| `macfar.cpp`, `macrepwl.cpp`, `macsweep.py`, `macjob.py`, `maccheck.py` | macro-alphabet front ends (item 18 of the 23 December brainstorm): the tape is read as the words of the machine's own draft rule table (`tools/ruledraft` vocabulary) instead of raw cells or generic run tokens. `macfar` is the FAR closure with tokenizer (greedy longest match of the vocabulary words) times a window of the last blocks, a block being a run of one word with its length exact below a cap and mod M above it, times a block count mod m; this covers n-gram closed position sets over word tokens, because the other half is kept exactly. `macrepwl` is a RepWL/CTL-style closure over lists of literal cells and runs `w^n` of vocabulary words of different lengths. Both take `WARM=N` to start from a later configuration of the run (`farclosure.h` has optional start arguments for this). `maccheck.py` tests that a real run stays inside a `macrepwl` closure. Results of 23 December 2026: `/mnt/project-files/notes/macro-deciders-20261223.md` |
| `armc.cpp` | generator 6, abstract regular model checking (Bouajjani, Habermehl and Vojnar 2004) on whole configurations: a DFA over cells and head letters, iterated as `L := alpha(L u step(L))`, where alpha merges states with the same words of length <= K and the same intersection pattern with `B_D` (configurations that halt within D steps), minus `B_D`; optionally seeded with sampled configurations of the real run. A fixpoint is turned into a right-half FAR table (state = reverse-DFA state of the cells beyond, last cell) and checked with `farclosure.h`. Controls: 60/60 random non-halting 6-state machines close, no halter closes. Benchmark gate and sweep: `/mnt/project-files/notes/armc-20261205.md`. On 6 to 7 December 2026 it was swept at larger sizes (K = 0 and 4, D up to 20, 300 s, state cap 3e6) over all 496 undecided holdouts without a closure (failure modes: halt-cut and time); notes in `/mnt/project-files/notes/armc-big-open-20261207.md`. Mode letter `c` (7 Dec, lead 34 of leads-50-20261207) replaces the B_D ladder by counterexample-guided refinement: the bad set is B_d for a small d (`CEG_D0`, default 4); when a concrete step of the abstract run meets it, the trace is replayed backwards inside the stored abstract sets, and the first set it cannot be traced into becomes a new predicate language (padded; with `CEG_GEN=k` the coarsest k-merge of it that still misses the concrete step set). Results: `/mnt/project-files/notes/armc-cegar-20261207.md` |
| `gfar.cpp` | learner 5, the generic upstream scheme: automatic tags (an exact far-end prefix in which a block repeated `RCOP` times becomes a cycle, then the near end's distance mod P, and a positional cap), crossing histories, the real run's epochs, and an exploration of abstract far parts on synthetic tapes (`Y`: near parts taken from the run) |

## Validation

- **Hand-written DFA.** `DFATEST=1 xfar 1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF 10 0 2 0 0` closes: 296 DFA states,
  3,350 events. The mirrored run fails, as it should.
- **Upstream generator.** `spagport` closes for `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` in 5 s: 348 abstract
  states (the Coq file also explores 348; this was checked by evaluating its `explore` in Coq), 34,609 NFA subsets,
  42,785 DFA states with the prefix component, and 1,858,641 events.
- **Coq output.** The table of the hand-written DFA, written by `far_table_coq.py`, compiles with Coq 8.20.1 against
  busycoq BB6 69c20cb in under a second. Native compilation was off there, so `native_check_eq` fell back to the VM.

## What the ablations say (all on `spagport`)

| change | result |
|---|---|
| none | closes |
| no exact-prefix component for the transient | fails after 132 events |
| no extra edge at the bulk boundary | closes |
| tags from the automatic grammar (`GTAGS=1`), repeats compressed after 10 copies | closes |
| the same, compressed after 4 or 6 copies | fails (runs of equal digits get compressed too) |
| one constant top width instead of the hand-written width table (8, 12, 15, 19, 24 digits) | explodes at 8, 12 and 24 (over 10,000 abstract states); fails at 15 (1.2M events) and 19 (12.7M events) |
| abstraction = first X cells of the far part (X = 40 to 160), with or without cutting at a digit boundary, with 32 synthetic repeats | fails or explodes |

So the hand-written grammar can be replaced by an automatic one. What cannot yet be replaced is the width table: how
many top digits to keep, as a function of the junk length and of the top digits themselves. That table encodes the
machine's arithmetic (one round trip divides the number by 3 from its far end). The learners that use only the real
run never close, even on the Spaghetti machine. The closure visits far parts that the run never shows, so it reaches
tapes the automaton has no path for (`empty=` in the output), or it overgeneralises.

One structural point explains part of this. In FAR a right move pops the head cell and picks any DFA predecessor, and
the DFA cannot see the machine state. A label's crossing history therefore says nothing about the state in which the
head really enters a cell. Crossing labels help only when the tags beside them pin down the content.

## Usage

```
g++ -O2 -o spagport spagport.cpp && ./spagport                    # closes
g++ -O2 -o hfar hfar.cpp && FULL=1 ./hfar MACHINE 3000000 0 1 4 20 out.dfa
python3 far_table_coq.py out.dfa M_xxx.v EVENTS                   # Coq file for busycoq verify/
```
