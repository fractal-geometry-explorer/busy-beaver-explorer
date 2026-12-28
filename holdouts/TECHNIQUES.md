# Techniques that carry over between holdouts (10 December 2026)

A catalogue of what the per-machine and per-family work has taught that is not tied to one machine: faster engines,
ways of stating a machine's rules, Lean proof patterns, invariant searches, and the dead ends. Each entry says where it
came from, what it generalises to, and which open machines it might help. Part 7 lists concrete follow-ups.

This page is an index. It does not repeat [`../tools/README.md`](../tools/README.md) (every shared tool, one row each),
[`recent-proofs/technique-survey-nov26.md`](recent-proofs/technique-survey-nov26.md) (the eight proof shapes that decided
holdouts up to 26 November) or [`recent-proofs/techniques/`](recent-proofs/techniques/) (how the upstream busycoq PRs
work). It adds the lessons of 27 November to 9 December and says how the pieces fit together. Nothing here is a new
result; claims link to where they were checked.

Contents: [1 Engines](#1-engines-run-the-highest-level-description-you-have) ·
[2 Stating rules](#2-stating-a-machines-rules-clearly) · [3 Lean patterns](#3-lean-proof-patterns) ·
[4 Invariant search](#4-invariant-search-what-closes-and-what-does-not) · [5 Dead ends](#5-dead-ends) ·
[6 Process](#6-process-lessons) · [7 Follow-ups](#7-concrete-follow-ups)

## 1. Engines: run the highest-level description you have

The rule behind every large speedup this month: **once a level of description is proved (or at least checked), stop
simulating the level below it.** The ladder, from slowest to fastest:

| level | engine | typical reach | use it when |
|---|---|---|---|
| cells | `tools/c/tmrun.c` | 10^11 steps | baseline and ground truth for every other engine |
| runs of blocks | `tools/c/rleaccel.cpp`, `rleaccel_rec.py` (+ `rleaccel_reprobe.py`) | 10^37 (C++, 64-bit counts) to 10^82000 (recursive rules) | sweeps over long runs; counters inside counters |
| hub cycles | `tools/py/blockjump/` (generic since 6 Dec), `cjump.py` / `cjrun.c` (two binary counters at a hub) | 10^34 to 10^280 | a hub configuration the head keeps returning to |
| memoised regions | `tools/c/slicememo.cpp`, `regaccel.py`, `tools/py/chain2/` | 10^29 (exact) to 10^163 | one side of the tape is reused in the same contexts again and again |
| memoised stretches of tape | `tools/tapememo/` (any machine, no set-up) | 10^104 to 10^395 on 47 machines | the tape stays short (counters in counters); try it first, it takes seconds |
| proved map | `tools/sweep/gmp/` (any Lean-proved map), per-map C (`f10hunt.cpp`, `hunt_fast.c`, `r3orbit.c`) | 10^10 to 10^15 map steps | a `halts_iff` reduces the machine to an orbit of an explicit map |

Techniques inside the engines that transfer:

- **Split the tape and treat each side at its own level** (chain2, from
  `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`; [`../tools/py/chain2/README.md`](../tools/py/chain2/README.md)). The
  left side is memoised by region (hashlife style), the right side is a chain of finite transducers fed with the word of
  states the left side sends. Every assumed answer is checked, and a failure is replayed by plain simulation, so the
  run stays exact. Three cheap fixes took it from 10^39 to 10^163 steps: words interned by content, one cache per
  pivot, and a galloping search for the failing symbol. The C++ port `chain2x.cpp` is about 10 times faster with far
  less memory. *Generalises to* any machine with a lazy counter on one side and messy but repetitive traffic on the
  other: the F08 "counter beside a chaotic edge" family, and the shift-overflow counters where one side has a
  transducer chain. Already used for `1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB` (10^61). The screen of 10 December found that it does not fit F08 but does fit the shift-overflow counters (eight new records, 10^97 to 10^258).
- **O(1)-per-frame list maps** (F10, from `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` and
  `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`; [`F10-doubling/`](F10-doubling/README.md), `cpp/f10hunt.cpp`). The proved
  list map is run as a stack of frames, each updated in constant time, instead of rewriting the list: 10^8 records in
  1.5 s, and 5.5·10^11 records without a stop by 9 December. *Generalises to* every halts-iff on block lists: the four block-halving maps, the
  10/3 stack map, the Pascal list machine and the nested-remnant map.
- **Branch-free round maps** (BMO problem 8, `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`;
  [`c/hunt_fast.c`](1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/README.md)). When the branch of a round map is close to
  a coin flip, the CPU mispredicts it about half the time. Computing both branches and choosing with `cmov` gave 5
  times the speed (6.4·10^8 rounds/s). Rare rounds near the halting region leave the fast loop and are checked one at a
  time. *Generalises to* scalar maps with two or three cheap branches. *Does not pay* on block-list maps (10 December:
  a branch-free step for the unary-block maps gave identical results but ran 2.5 times slower, see the list below).
- **Divide and conquer on residues** (vampire family, `../bb6-vampire-family/c/orbit.c`; base 3 in
  `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/c/r3orbit.c`). If k rounds depend only on n mod b^k, compose the effect of
  k rounds once and apply it to huge n. *Does not apply* when a branch depends on high bits (the sign of a difference)
  as well as low bits. BMO problem 8 is such a case, so lookup-table Collatz speedups do not help there.
- **Compile the proved map instead of porting it by hand** (`tools/sweep/gmp/`). The Python transcription of a Lean map
  is compiled to bytecode and run on GMP integers. It is 1 to 23 times faster than the Python engine, and all 37 maps
  pass `difftest.py`. Use it for any new halts-iff map before writing a special-purpose C engine.
- **Memoise by (side, slice, state)** with one abstract repeating "crystal" per side (`slicememo.cpp`, DeepMind F08
  style). It reproduced a 10^28-step halt in two seconds, with the exact step count.

## 2. Stating a machine's rules clearly

The proofs that closed this month all started from a rule statement short enough to read. The forms that worked:

- **Event function on block lists, with glue and nested calls** (new on 9 December, from
  `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`; notes in
  `/mnt/project-files/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/localrun-termination/NOTES-model.md`). Write the tape
  near the head as a list of blocks `1^l 0 Y` and define one event `F(q, t, l, Y)`: run until the head leaves the
  current token. Then:
  1. List the *local* rules, whose result does not read into `Y` (11 of them here, found by fitting random tails).
  2. Decompose every *nonlocal* event as a few literal glue steps plus 1 to 3 nested events, each on a strictly shorter
     part of the tape. Only 5 nonlocal kinds were ever reached.
  3. Check the model against the machine on every short tail and on random long ones (46,656 plus 20,000 here).

  The model is then an accelerated block machine whose recursion is visibly well founded, which is what made
  termination provable (section 3). *Generalises to* any machine whose "local run" or "zone" is computed by a
  fuel-bounded cell simulator inside a proved map. Those are the `stuck` hypotheses listed in follow-up 1.
- **A map on abstract states, with `halt` and `stuck` as outcomes** (`../tools/lean/TM/MapOrbit.lean`). This is the
  standard final form: `next : S → Option S` plus a relation to configurations gives `halts_iff_orbit`. The `stuck`
  outcome makes the map honest when a case is not covered.
- **Chunk models: "halting needs a stuck model."** Write the run as 11 to 33 chunk rules and prove that the machine can
  halt only where the model gets stuck (the base-4 timer counters, `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` and
  `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` with its twin). This turns a halting question into a coverage question.
- **Particles and collisions** (defect gases, runner-and-wall, (1110)^n, G01 gliders; `../tools/defectgas/`,
  `../tools/particles/`). Give a particle table and a collision census, then prove "halts iff one particular
  collision", as for the four G10 defect-gas bouncers (`Collision.lean`). The particle diagrams viewer shows the model
  against the machine row by row.
- **Chains of small transducers for counters** (the log-growth counter of
  `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB`, the shok-ing pair-counter skip). Each digit is a finite transducer, and
  carries are signals passing along the chain. Periodic low digits can be skipped in blocks of 4^k events.
- **Linear cellular-automaton bulk** (CA fits, rule 102). Fit the bulk to a linear CA (a running XOR) and prove the
  bulk law in Lean once for a whole family (the nine CA-fit machines; the rule-102 end layer on six machines).
- **Laws for the whole family, stated once** (`TM/ClockPhase.lean` for clock-and-word R02, the stage law for the
  two-word sweepers, `not_halts_of_stage_changes` for eight tables). Prove the law generically and instantiate it with
  generated local rules for each table.
- **Decode first** (the 176-machine queue). Every first decode follows the same template: space-time picture, tokens,
  what one round does, where a halt could come from, and an outlook label. Recent decodes found cursor cores, two-stack
  token machines and queues of 01 runs this way.

## 3. Lean proof patterns

- **Generated rule lemmas, one per rule, kernel-checked.** `symtm.prove` and `symframe.prove_framed` (framed proofs are
  about 30 times smaller), `roundrules.py` (BMO problem 8: 14 tape lemmas, no axiom beyond the standard three),
  `modelrules.py` and its general form `tools/py/evmodel.py` (the block model above), `gen_clock.py` (R02). Write each rule as a symbolic run with its lengths as
  variables and let the generator write the proof. A hand-written proof is only needed for the induction that ties
  the rules together.
- **Removing a `stuck` or fuel hypothesis: measure as fuel** (new on 9 December, `ModelRun.lean` of
  `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`). The old `halts_iff` assumed that a cell-level local run inside the
  phase map never failed. The recipe that removed the assumption:
  1. Replace the cell simulator by the block model of section 2. It is a Lean function `ev fuel q t l Y` whose rules
     are the generated lemmas, with `ev_sound` against the machine.
  2. Bound the growth of the tape end per call (`e ≤ 4`) by abstract interpretation (`absint2.py`). Then take a
     lexicographic measure (size, kind rank) that falls on every recursive edge.
  3. In Lean, do not encode the abstract table. Give a few hand-stated output predicates (here three) and pass the
     measure as explicit fuel (`4·size + c`). `ev_total` is then plain induction on fuel.
  4. Re-check the new map against the old one on random inputs (3,000 here) and compile from scratch with
     `LEAN_CACHE=off`.
- **A partial map made total, with re-entry** (`tools/lean/TM/Hybrid.lean`, 10 December). When `stuck` means a case
  no rule covers and excluding it is Collatz-hard, give the map a fallback instead: at a stuck node run the machine
  one step at a time on the written-out configuration, and after each step read it back as a node
  (`Hybrid.verified` turns any decoder into a sound reader by comparing written-out configurations). A folder
  supplies `cfg`, `F` with its soundness, `toF` and a decoder; `halts_iff` and `hrun_orbit` come for free. Used by
  the three Hybrid.lean files of follow-up 1.
- **The run-length simulator stops exactly when the machine halts** (`tools/lean/TM/RLEIff.lean`, 23 December).
  `halts_iff_runP`: for every table, every word list and every sound jump rule, the machine halts from a
  configuration if and only if the simulator of `TM/RLE.lean` (with zero-step moves taken as one step) stops. No
  hypothesis. This is the table-independent part of a macro-engine halts-iff such as the F07 one for
  `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`; a folder adds its proved rules as the jump, and the theorem says only as
  much as those rules do. The proved word rules of that machine do not hold for the other F07 tables.
- **Safety side conditions by exact pushdown reachability** (the automatic exit-state tool, `NOTES-eng3.md` and
  `scratch/eng3/ctl/` in the same project folder). To show "a local run never exits in states other than C, for every
  tail": keep the tape left of the head **exactly as a stack**, cut the right side to its nearest K cells, and compute
  post* (Schwoon's saturation). K = 8 closed (2,644 automaton states) where K ≤ 7 and a SAT DFA search did not. The
  mirror (right side exact) failed for every K, because the side the machine wrote is the one that must stay exact. The
  certificate became a kernel-only Lean proof. It runs out of memory as one `decide +kernel`, but passes as 22 chunks
  of 50 control triples (130 s, 3.3 GB). *Generalises to* any "which states can a sub-run exit in" or "the sub-run
  never reaches X" question. It answers in seconds and needs no insight into the machine. It does not give termination
  or reach bounds.
- **Two machines halt together.** The library has five shapes; choose by how the runs differ:

  | the runs differ | use | example |
  |---|---|---|
  | rarely, then re-sync after a few steps | `TM/Sync.lean` (certificate trees), `TM/Resync.lean` (twin pairs with `halts_iff_of_noBreak`) | the `Twin.lean` files of the twin pairs |
  | by one inserted word the head crosses transparently | `TM/Insert.lean` + `TM/Rounds.lean` (`Good` split per round) | F11 insertion pair |
  | only left of a cut that behaves as a shield | `TM/Shield.lean` | F11 shield proof (`Eqv_F11Shield.v`) |
  | by unbounded amounts, with no local re-sync | one joint map on block lists | F10 doubled blocks (`F10.halts_iff`), R04 pair |
  | by the start state of one table | the same rules from both starts | the carry-wave trio, the G05/G07 same-orbit proof |

- **Re-run an upstream proof on a related table** (new on 10 December,
  [`recent-proofs/upstream-prs-143-146-dec10.md`](recent-proofs/upstream-prs-143-146-dec10.md)). DeepMind's busycoq
  proofs are accelerated simulators whose contact with the machine is a few step lemmas and one stepping tactic
  (`tm_step_one`, `exec_prog`); in PR 146 that is 580 of 11,900 lines. Swap in a related table and recompile: whatever
  still checks is a proof for that table, and whatever fails names the rule that differs. This reproduced, in an afternoon,
  DeepMind's own follow-ups #147 to #149 (opened a few hours earlier): the lockstep twin of PR 146 (a 133-line patch: the right-facing configuration had to be
  split into the twin's two states) and both tables started in state B (42 steps join PR 146's raw configurations,
  then 105 lines reuse its invariant through `perm_nonhalt`). For a new start state, search for the first
  configuration the engine can encode, then evaluate the engine's own entry checker from it with `vm_compute`.
  *Find candidates with* `tools/deepmind/neighbours/screen.py` (same table, other start, mirror, one transition) and
  the twin pairs of `EQUIVALENCES.md`. A one-transition change that a base rule uses breaks the port at that rule.
- **Close an accelerated simulator three ways** (PRs 143 to 146). (1) A *shifted cycle*: one checked run returns to
  the same small state with a wall counter shifted, made general by a lemma that the step treats every counter above
  a threshold alike and never looks inside a deep sub-structure except through a fixed summary (#143/#145). (2) *Run
  to the halt* with `halts (step s) -> halts s` (#144, 1.7·10^6 accelerated steps, far beyond our 8.8·10^12 raw
  steps). (3) A *symbolic engine with an invariant*: values exact or symbolic (base-3 towers with bounds and residues
  modulo 2^a·3^b·5^c), an entry run to the invariant, and one checked symbolic run per value of a small parameter
  (#146).
- **Checked accelerated simulators.** `TM/RLE.lean`, `TM/RSim.lean` and `TM/MacroRun.lean` let one evaluation stand in
  for 10^197282 steps (the 63 halt certificates). Use them for deep "no halt before N" statements as well.
  `TM/CarryRun.lean` is the one for tapes that repeat in blocks (6 to 16 cells) while the head steps back a little on its way: about
  2·10^7 moves a second, one move for a whole run of equal blocks. `tools/lean/far/Runs.lean` has its runs for many open machines,
  one line each: add a line, run `check.py`, then `inject.py`.
  `TM/Memo.lean` is the one for counters inside counters: it remembers what the head does in each part of a short tape
  (10^100 to 10^800 steps in half a minute where it suits; useless when the tape keeps growing without repeating).
  `TM/SharedTape.lean` is the one for a long tape that the head passes over many times and hardly changes: stretches of tape are
  stored once and every crossing is remembered (10^12 to 10^16 steps on 13 open machines; try `tools/c/sharedtape.cpp` for 20 seconds first). Its runs are in `tools/lean/far/SharedRuns.lean`.
- **Kernel only when it is cheap, `native_decide` when it is not, and say which.** Split big `decide +kernel` goals into
  chunks. Use the shared build cache (`/mnt/project-files/notes/lean-cache.md`), and run `LEAN_CACHE=off` once before
  queuing a patch.
- **Negative meta-theorems.** `TM/Tame.lean` proves that congruences plus polynomial sign conditions cannot trap
  certain Collatz-like orbits. Cite it rather than searching residues again.
- **To busycoq.** `tools/py/bbtools/lean2coq.py` translates the rule files of 602 holdouts. Four Coq equivalence files
  went upstream this way or were written alongside (R04, carry wave, F11 shield, SOC23).

## 4. Invariant search: what closes and what does not

| method | closed something | where it helps |
|---|---|---|
| abstract interpretation on a hand-made model (`absint2.py`) | the local-run exit states and growth bound of `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | once a model with a few call kinds exists |
| pushdown post* with one side exact (`tools/py/pdsexit/`) | the same exit states, independently; no uncovered meeting in the zone simulator of `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | safety questions about sub-runs |
| linear mod-m invariants (`invariants.py`) | early holdouts | a first screen; cheap |
| mod-2^M residue counters (busycoq PR 136) | upstream only | a map that adds amounts fixed by low bits and never divides; no decoded open holdout qualifies yet (`/mnt/project-files/notes/upstream-lessons/pr136-generalization.md`) |
| fuzz screens and lemma odds (`fuzzscreen`, `tools/lemmaodds/`) | nothing, by design | sorts lemmas into structural, hazard, vanishing hazard and mixed before anyone spends days proving them ([`LEMMA_ODDS.md`](LEMMA_ODDS.md)) |
| raw-cell regular languages: CTL, SAT CTL, n-gram CPS, FAR, ARMC, WFAR, one-counter CTL, rule-level closed sets, closedjump, morphic tapes | none of the open holdouts | see part 5 |

What the successes share is the conclusion of the 26 November survey: **track less than the orbit**. Prove one
monotone budget, one exit-state set or one growth bound, not the exact language of tapes.

## 5. Dead ends

Record these before retrying them. Each line gives the evidence.

- **Regular languages over raw cells** (CTL, SAT automata up to 11 states a side, n-gram CPS at every practical width,
  FAR, ARMC 0 of 76 on the benchmark gate, WFAR, one-counter CTL, pdfar, rlepds): no open holdout closed. The
  invariants that do exist need about a hundred states or counter arithmetic.
  The same holds at the level of sweeps (23 December, `F01_TRANSDUCERS.md`): for three F01 machines the 12-cell
  windows of the tape at turns stay fixed from 4·10^7 to 10^10 steps, yet "all windows are seen windows" is not closed
  under the proved sweep and turn tables, because a sweep's outcome depends on run lengths mod 3.
- **Finite-key abstract graphs for chaotic tails** (rule-102 end layer, `c/absg2.c`). The graph doubles every round
  (293,000 nodes at round 13), while real tails have about 7,000 keys. The invariant has to be a regular language over
  particle skeletons of unbounded length. That is the XOR-word engine now in progress (`rule102-endlayer/xorengine/PLAN.md`).
- **A SAT search for one DFA closed under the machine**: UNSAT at 4 states, no answer at 6 within minutes. Pushdown
  reachability is the better tool for sub-run questions.
- **Residues on Collatz-type maps**: halting classes occur at every modulus tried (BMO problem 8 to 3^j, the
  `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` recursion G, F05). See `TM/Tame.lean`.
- **Branch-free steps for block-list maps** (unary-block map GA, 10 December): identical results, 2.5 times slower. With
  four or more case bodies and list stores on the critical path, computing every case costs more than the mispredicts.
- **Lookup tables for round maps whose branch reads both high and low bits** (BMO problem 8): only one round at a time
  works, so tune that loop instead (branch-free, part 1).
- **Generic detectors swept over all open holdouts**: morphic tapes (0 of 47 candidates), closedjump (0), globcycle
  (1, already decided), the generic tape-pump screen (does not separate proved non-halters from lemma machines), the
  re-sync bisimulation on 23 candidate pairs (0).
- **Transplanting a proof where the holdout differs**: busycoq templates stop at exactly the rule where the holdout
  differs (139 copies), and PR 115 to 119 cores are 4 transitions from the nearest holdout.
- **Signatures without a mechanism**: the wall-carry mod-3 "invariant" was one zigzag counted once per lap.

- **Shifted cycles on rsim (10 December 2026).** The closing argument of busycoq PRs 143 and 145 (a checked
  accelerated period that returns with no count smaller) is now in the checked simulator:
  `tools/lean/TM/RSimCycle.lean` (`forever_of_cycle`, `cycle_ok`), search and results in `tools/shiftcycle/`. Run
  over all 478 open holdouts (30 s each) and deeper on the three G08 candidates: no hit. Every repeating period in
  these machines has a shrinking count, so they are counters, not shifted cycles. Keep the tool for new machines and
  for families where a decider reports a long-running bouncer.

## 6. Process lessons

- **An accelerated "halt" is a prediction until an exact run reaches it.** This week the halt evidence for
  `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` was withdrawn: the accelerator's stand-in step assumed a single-counter
  invariant that breaks at visible event 62,084. The state-C halt prediction for
  `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` was marked unconfirmed. Before recording a halt, confirm the stand-in step
  by exact replay, or prove it.
- **Cross-check every engine against plain simulation at checkpoints** (`tapeat.c`, `crosscheck/lean-ports`, gmp
  `difftest.py`). The generic blockjump gave false halts until jumps were forbidden from starting with the head
  outside the hub.
- **Long runs**: use `longrun` with its state in `/mnt/project-files`. In some threads a background command dies when the
  turn ends, so hold the turn with `longrun.py wait`, or hand the job to a thread whose chunks survive. Both the F10
  and BMO hunts lost about 2.5 hours to an unattended stall (`/mnt/project-files/notes/long-runs.md`).
- **Estimate the odds before a long hunt.** Expected hits per doubling of a random model tell whether a hunt can pay.
  F10's model gives about 1/(log2 r + 3) per doubling, so its sum diverges only like log log r
  ([`HALTING_ODDS.md`](HALTING_ODDS.md)).

## 7. Concrete follow-ups

1. **Remove the remaining `stuck` hypotheses with the block-model recipe** (section 3). These `halts_iff` theorems
   assume that a sub-simulator never answers `stuck`. Where `stuck` means "fuel ran out or the working room was too
   small", the recipe of `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` applies directly. Where it means "a case no rule
   covers", the pushdown tool can first show that the case is unreachable.
   - `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` (`Reduction.lean`, the zone simulator of `Zone.lean`; its README
     already names this as the next step)
   - `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` (`Reduction.lean`, the same zone simulator; `stuck` is working room
     or an uncovered meeting)
   - Done 10 December, as far as it can go: `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` (`halts_iff_model`),
     `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` (`Chain.lean`) and `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`
     (`ExitMap.lean`). None of the three is a fuel limit: `stuck` is a case no rule covers, and excluding it is as
     hard as the halting question (in `1RB1RE_0RC---…` fresh runs inside gaps get stuck about six times as often as
     they halt; in `1RB---_1LC0LD…` the stuck case is k catching up with n, which a halt needs too). Each now has an
     unconditional `halts_iff_hybrid` with **re-entry** (`tools/lean/TM/Hybrid.lean`): at a stuck node the run takes
     single machine steps and reads the configuration back as a node after each step, so it returns to the map at the
     next node the machine reaches. `1RB---_1LC0LD…` also has a kernel-only version. Making these maps total with
     more rules remains open (for `1RB1RE_0RC---…`, 17 kinds of stuck node occur in fresh runs inside gaps).
   - `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` was already unconditional (`Map.lean`, `orbit_dom` shows the
     orbit never meets `.small`).

   Each one removed turns a conditional reduction into an unconditional halts-iff.
2. **Package the exit-state pushdown tool** as `tools/py/pdsexit/`: machine, start-window family and K in;
   reachable exit states and a Lean certificate (chunked `decide +kernel`) out. Then run it over every Zone-style
   sub-simulator in follow-up 1 before any modelling.
   *Done (10 Dec):* [`tools/py/pdsexit/`](../tools/py/pdsexit/README.md) with the generic Lean library
   `tools/lean/TM/PdsExit.lean` (it regenerates the eng3 certificate of `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`
   unchanged). Its Zone driver finds **no uncovered meeting** in the zone simulator of
   `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` at K = 8, for every tail and block length (Python fixpoint, checked
   against every concrete zone entry of tails up to 11 cells; a Lean certificate of it is in progress). The zone
   simulator of `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` is not closed yet: it needs `decodeJ` and `decodeS` as
   stop predicates.
3. **Generalise `modelrules.py` into an event-model generator**: from a table of local rules plus glue and nested
   calls, write the Lean `ev` function, `ev_sound` and a fuel skeleton. The block model took one thread about five
   hours; most of that was writing out the rules, which a generator can do. *Done 10 December:* `tools/py/evmodel.py`. The
   table of the reference machine is `lean/model_spec.py` of `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` (about 40
   lines); it regenerates `ModelRules.lean` and the model half of `ModelRun.lean` byte for byte. Only the outcome
   predicates and the cases of `ev_total` stay by hand; the skeleton lists the outcomes seen on random tails.
4. **Port the branch-free loop to the other round-map hunters** (six-cell counter S events, the four block-halving maps,
   R03 cursor hunts, unary-block maps). *Done 10 December, negative:* no hunter changed. The S-event hunter (string
   memo) and the R03 cursor hunts (Python token tapes) have no scalar round map. The block-halving and unary-block maps
   (`blk.c`, `hvrun.c`) are block-list maps with 4 to 8 live cases per step, mispredicted about one step in five; a
   branch-free step for GA (m0, m1) matched the original exactly to 10^9 applications but was 2.4 to 2.6 times slower,
   because computing every case body (with 128-bit step counts) costs more than the mispredicts it saves. What could
   still help: macro-steps over repeating case patterns, or the top blocks kept in registers.
5. **Put every new halts-iff map on the GMP engine first** and write special C only after profiling. Use F10's
   frame-stack layout for list maps.
6. **Try chain2x on the F08 family** (counter beside a chaotic edge or wall, 30 machines) and on the shift-overflow
   pairs. The split engine needs only a lazy counter on one side.
   *Done 10 December 2026* ([`../tools/py/chain2/screen_f08_so/`](../tools/py/chain2/screen_f08_so/README.md)): no
   F08 machine fits (none passes 10^10 steps in 90 s, either orientation); 37 of the 94 shift-overflow counters pass
   10^13 in 90 s, and eight get new exact records, up to 4.48·10^258 steps. No halt.
7. **A rule for halt claims**: a `halts` verdict or a "very likely halts" odds row needs an exact replay of the
   accelerated stand-in step or a proof. Done (merge train #889): `test_halt_claims_confirmed` in `test_holdouts.py`
   checks that every halts verdict, halt-evidence odds row and recent title links to an entry in
   `halt_confirmations.json` or says unconfirmed or withdrawn.
8. **Screen every decided upstream proof for relatives** (10 December). For each busycoq or cryptids proof whose
   machine-facing layer is small, list holdouts that share its table up to renaming and start state, or that are lockstep
   twins, and recompile with the swapped table (section 3). PR 146 gave three (also DeepMind's #147 to #149); PRs 143 to 145 have no open relative.
9. **A shifted-cycle detector with an opaque deep part** (from #143/#145): extend `blockjump`'s cycle search so that a
   sub-structure is compared only through a summary, and large counters only above a threshold. First targets: the
   G08 bouncers whose zone repeats exactly (see the table in the PR 143-146 note).
10. **Symbolic tower values with {2,3,5}-adic residues** (from #146) for the base-k odometers of G06: the nested
    base-5 family and `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` (the same block-list countdown as #146, base 3).
