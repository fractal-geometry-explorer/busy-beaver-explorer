# What the proofs of 17 to 19 November 2026 teach

Between 17 and 19 November 2026, busycoq pull requests 78 to 109 decided 32 of the 608 holdouts: 29 by Alex Havrilla
of DeepMind (PRs 78 to 97 and 103 to 107), and three by our own retargeting of DeepMind's PR 93 engine (PRs 108 and
109, and PR 100 by valu42). All were compiled here (see `holdouts/external.json`). Each machine's explainer page now
opens with a plain-language section, "How the proof works". This folder keeps the technical side:

- [`techniques/`](techniques/): one note per group of proofs. It gives each proof's invariant, encoding, macro steps,
  what `vm_compute` decides and how big it is, what another machine would need for the same method, and candidate
  open holdouts.
- [`followup/`](followup/): four attempts to use the methods on open holdouts. Each lists what was tried and the
  evidence level of each result. None decided a machine.

**Update, 25 November 2026:** busycoq PRs 110 to 119 (23 to 25 November) use a newer method: recursive sweeps with a
small carry. See [`recursive-sweeps-nov23-25.md`](recursive-sweeps-nov23-25.md). It covers each proof, a comparison
with our folders, and a screen of the open holdouts for transfer (script in [`tools/`](tools/)).

**Update, 30 November 2026:** busycoq PRs 122 to 125: a translated cycler after 1.6·10^12 steps, an exact cycle in counter space, and a generated (not stored) pushdown automaton. See [`upstream-prs-122-125-nov30.md`](upstream-prs-122-125-nov30.md).

**Update, 8 December 2026:** busycoq PRs 132 to 137 (Alex Havrilla): an era transducer with a capacity invariant for four renamed copies of one system, a halt proved with the counter tracked only modulo 2^M, and a halt proved inside another start's machine. See [`upstream-prs-132-137-dec08.md`](upstream-prs-132-137-dec08.md). Using the last idea, `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` is now decided: its run joins the closed family of its proved same-table sibling at step 77,699,191 (tools in [`tools/sibling-fam/`](tools/sibling-fam/)).

**Update, 12 December 2026:** busycoq #150 to #155 and the maintainer's five rewrites (#64, #132 to #136, #143 to #145). FireflySentinel's #152 to #155 decide four machines with nested half-tape visits, one integer carried through the word, and a linear invariant. No other holdout has the same visit rules. The rewrites are 3x to 30x shorter because each abstracts by what the next step cannot inspect. See [`upstream-prs-150-155-dec12.md`](upstream-prs-150-155-dec12.md) (screen in [`tools/visit-rules/`](tools/visit-rules/)).

**Generalization, 12 December 2026:** a detector for visit letter systems and a lazy visit simulator built from the #152 to #155 idea, validated against raw runs on 12 machines. It is about 10^6 times faster on the #152 to #155 machines, but only 1x to 17x on the 8 new candidates, whose work happens in variable-width words. See [`visit-carry-generalization-dec12.md`](visit-carry-generalization-dec12.md). Follow-up the same day: variable-width letters and round batching and a non-greedy parser take 7 of the 8 new machines to 10^194 to 10^311 steps in 60 s, and all 7 share one letter scheme ({11, 1010, 1011} on one side, {00, 01} on the other). Still no decisions.

**Update, 21 December 2026:** the ten upstream proofs merged 17 to 20 December (busycoq 157, 158, 159, 156, 137, 53, 66, 92, 102, 106), with each one's decider shape and three cheap screens of the 460 open machines (relatives, PR 156's automaton against our FAR learners, tape-word fingerprints). No decisions. Leads: PR 66's block-word evaluation for the G06 event system of `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`, a class-learning FAR generator for certificates like SOC93's, and the PR 100 cost cache for the PR 93 family's halt hunts. See [`upstream-template-screen-dec21.md`](upstream-template-screen-dec21.md).

**Update, 12 December 2026 (second batch):** busycoq `Long49.v` (a rational price on the whole right half-tape that one round never raises above 32), #156 (halting would give a finite derivation of a flagged return; infinite descent shows there is none), and the maintainer's consolidations `Long56.v` and `Sk1Class1_M5_Binary.v`, plus DeepMind's Lean port #105. Of all open machines only the Long49 sibling `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` is close: all but 5 of Long49's 222 lemmas compile unchanged on it. See [`outside-proofs-dec12b.md`](outside-proofs-dec12b.md) (tools in [`tools/long49-port/`](tools/long49-port/)).

**Update, 13 December 2026:** busycoq `SOC_Long49b.v` decides the Long49 sibling we named as the best port target (6,593 lines; its new tool is the `gear`, a digit of any radix proved from one step per phase and composed into mixed-radix towers), and `Eqv_Long45.v` ties two holdouts in 69 lines through one 12-rule stack machine with complementary frames. No other open machine runs that stack machine. See [`outside-proofs-dec13.md`](outside-proofs-dec13.md).

**Explainer, 14 December 2026:** [`pages/holdouts/long49-gears.html`](../../pages/holdouts/long49-gears.html) shows both proofs step by step on the machines (letters as gears, the Long49b gear tower, Long49's price checked on every round to step 1.2·10^9) and lists the gear screen's 20 open machines. Built by [`tools/long49-explainer/`](tools/long49-explainer/README.md).

**Update, 14 December 2026:** DeepMind's cryptids PR 108 adds Lean reductions (not verdicts) for seven open machines. The schemas alone say little (random configurations pass them by halting), but the three same-table machines get an exact 18-rule rewriting system whose inner phase is proved to terminate by a Z3-found weighted-automaton potential, so their question becomes the sequence of wall events. See [`deepmind-pr108-dec14.md`](deepmind-pr108-dec14.md).

**Update, 14 December 2026 (second):** DeepMind's cryptids PR 109 adds 19 one-sided word-stack reductions (not verdicts), with the same schema as PR 68. The 19 files cover 10 tables; 13 of the reductions are plain run-length codes with no automaton, and every same-table relation among them is already on our pages ([`deepmind-pr109-dec14.md`](deepmind-pr109-dec14.md)).

**Update, 17 December 2026:** busycoq PR 157 proves that `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` and its two same-table siblings never halt. It uses one invariant with a recursive budget on the counter's zero runs, so it never computes a top event ([`busycoq-pr157-dec17.md`](busycoq-pr157-dec17.md)).

**Update, 17 December 2026 (second):** busycoq PR 158 proves that `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` never halts. Our missing leaf-versus-block bit becomes a linear inequality between a call's value and the block it lands in, with a residue credit mod 3 ([`busycoq-pr158-dec17.md`](busycoq-pr158-dec17.md)).

**Update, 23 December 2026:** DeepMind's cryptids PR 121 reduces `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` to a power-of-two test on one number, `1 + V(L)`. Only a short tail of the stack matters, and no small modulus rules out a halt ([`deepmind-pr121-dec23.md`](deepmind-pr121-dec23.md)).

**Update, 27 December 2026:** cryptids PR 123 proves that `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` and its renamed table started in B, `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`, never halt. Its reusable parts are an induction on fuel that never needs "the counter reaches its overflow", frames split by how many hits fall inside, and time windows for the next hit. Best next target for the method: `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` (timers that must not run out together). See [`cryptids-pr123-dec27.md`](cryptids-pr123-dec27.md).

**Update, 28 December 2026:** four new busycoq proofs (BB6 `9400a31`). SOC5255Group.v settles the four machines on the table of `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` with a word map, an amortized score over two or three rounds, and forbidden-window certificates. BB164.v (`1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`) uses requests and replies between rows, a finite row protocol and an induction on cost. The FIBv8 files (`1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`, `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`) prove positivity of power series with sum-of-squares certificates. BlockWords.v is a shorter Rocq version of cryptids PR 123. Common thread: an amortized budget with a finite certificate, never a growing margin. Candidates: the other clock-and-word tables, the 4/3 and 3/2 stacks, the stack-map machines. See [`busycoq-bb6-dec28.md`](busycoq-bb6-dec28.md).

**Technique matching, 23 December 2026:** [`technique-matching-dec23.md`](technique-matching-dec23.md) ranks the 466 open machines by how close their run to 10^8 steps is to a machine decided since 1 December. The similarity recovers proofs mostly between near-identical tables. The three closest open machines are known relatives; twelve more are new leads at about three in ten, in two clusters (PR 136 next to the clock-and-word-map machines, the Sk1Class1 proofs next to the wall counters). Tools: [`../../tools/technique-match/`](../../tools/technique-match/).

**Survey, 26 November 2026:** [`technique-survey-nov26.md`](technique-survey-nov26.md) classifies every technique
that has decided a holdout, lists what failed and on which machines, and ranks eight new techniques to try.

**Halt hunts, 26 November 2026:** [`halt-hunt-ranking-nov26.md`](halt-hunt-ranking-nov26.md) estimates the expected
number of halts per doubling of the run for eight machines with proved visit maps, calibrated on the one that
halted, and ranks the hunts. The replay tool it uses is [`tools/segreplay`](../../tools/segreplay/README.md).
Its ensemble check is explained in [`followup/contrast-merge.md`](followup/contrast-merge.md) (27 November): all
states of a level merge onto a handful of orbits, so 1,000 copies are about three trials; measured on all states, both
machines halt at the estimated rate, and no predicate separates halting states from the others.

**Invariant transfer, 26 November 2026:** [`followup/invariant-transfer.md`](followup/invariant-transfer.md) tests
technique D of the survey. The invariants of 236,071 proved tables were tried on the 509 open holdouts in three
screens (same table at another start, transitions that go quiet, lockstep runs of 2,138 neighbour pairs). Nothing was
decided; four pairs give reductions of the form "the holdout cannot halt before one local context occurs". Tools and
data are in [`tools/transfer/`](tools/transfer/).

**Carry screen, 26 November 2026:** [`followup/lap-carry-transducers.md`](followup/lap-carry-transducers.md) tries
proposal C of the survey. A sweep's carry is its crossing sequence, so it needs no learning; a screen of all 608
finds two open machines with a small exact carry over full sweeps, and a closure checker that closes on none of
them. Nothing was decided.

**Cryptids pull request 42, 27 November 2026:** [`cryptids-pr42-nov27.md`](cryptids-pr42-nov27.md) reads the two new
Lean proofs (1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE and 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF), compares the
11 ported proofs with their Rocq twins, and screens the 501 open holdouts for the two signatures the new proofs rest
on (a finite end controller beside a write-only bulk; an exact run grammar with return shapes). Nothing was decided.

**Contract tables by SAT, 27 November 2026:** [`followup/contract-sat.md`](followup/contract-sat.md) encodes the
proof object of the write-only note (classes of half tapes with contracts, an exact window at the regular end) for
a SAT solver. The search is exact; no open holdout has a table with 8 classes and a window of 12 cells in either
direction, and the table of the machine DeepMind proved was not recovered. Tools: [`tools/contractsat/`](tools/contractsat/).

**Write-only test, 27 November 2026:** [`followup/write-only-test.md`](followup/write-only-test.md) tests the
write-only property of cryptids pull request 42 directly, on the 12 end-controller candidates and then on all 501
open holdouts, at one end and at every boundary of the tape. Five candidates fail, one fails on one end word, six
pass for a reason that gives no proof. A decider built on K-cell call summaries fails on both proved machines; the
note says what classes of half tapes it would need. Nothing was decided. Tools: [`tools/writeonly/`](tools/writeonly/).

**Maintainer rewrites, 27 November 2026:** busycoq's maintainer merged 40 more pull requests into BB6 (head 70a1ffc), rewriting almost all of them first (about 241,000 submitted lines became 116,000). [`maintainer-rewrites-nov27.md`](maintainer-rewrites-nov27.md) lists the seven patterns of the rewrites (one check shared by renamed or one-cell siblings, certificates discovered in the prover instead of stored, direction-generic lemmas, round-trip checks, the heavy check kept out of the library), what they mean for our open pull requests (#100, #102 and #108 are one table at three starts and fit the shared PR 93 engine), and a sibling screen of the open holdouts against all 101 decided tables. No verdict changed and nothing new was decided.

**Second brainstorm, 27 November 2026:** [`technique-brainstorm-2-nov27.md`](technique-brainstorm-2-nov27.md) lists
nine further techniques after the first round's eight decided nothing, ranked by cost and odds, each with target
machines and a cheap first test. Nothing in it is computed.

## The methods, in short

| method | proofs | what it needs |
|---|---|---|
| Fast engine on run-length tapes of macro words, each rule proved sound, run to the halt | PR 82, 84, 93, 100, 108, 109 | a halting run that the engine can reach (2.5 million engine steps for PR 93) |
| Lap on linear forms: after an exact run with binary counts, one lap maps C(N, m) to C(aN + b·s(m) + cm + d, m + k), and every branch is decided the same way under a band invariant | PR 78, 79, 80, 86, 95 | a run that settles into a lap of fixed shape |
| Wall of capacity m: only parities and one inequality are tracked, never the exact Collatz-like orbit | PR 97 | a parity grammar closed under the step, with no halting branch |
| Odometer jumps: b^k counter ticks in one operation, then an exact executor to the halt | PR 83, 89 | closed-form drains, and a carry grammar |
| Memoised left contexts: a reflecting crystal wall plus tables of half-tape summaries, and in PR 91 a tower of 14 walls | PR 88, 91 | few reachable contexts at each layer |
| Token simulators with a crystal and an arbitrary carried word, hub maps such as n = 2m + p going to 3m + q, fuel queues | PR 85, 87, 90, 94, 96, 104 | a hub map that is total, or a fuel inequality |
| Stack and potential certificates | PR 81, 92, 103, 105, 106, 107 | a finite table of cases plus a linear potential |

The nine engine machines are four tables (P, Q, T3 and T4), each started in different states.

## Follow-up on open holdouts (19 November 2026)

Nothing was decided. These results are computed (exact accelerated runs checked against direct simulation), not proved.

- **T4-engine variants** ([`followup/t4-variants.md`](followup/t4-variants.md)):
  - 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF and 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF are one table, started in A and (mirrored) in C. That table is PR 93's T3 with E and F merged and the PR 109 detour. All of PR 93's rules hold for it, and a Coq proof skeleton compiles in 65 s, missing only the final evaluation.
  - The engine ran to fast step 10.97 million and 15.36 million with no halt; T3's own halt comes at 2.45 million.
  - For 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF and 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE, the rules the change breaks have no local restatement that fits the engine.
- **PR 97 walls** ([`followup/wall-capacity.md`](followup/wall-capacity.md)):
  - For 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA, a parity-only invariant cannot work. With free residues, a halting chain of 60 phases exists, and the configuration `1^14 0^z B>0` with z = 2082616591761832409 halts after about 4.4·10^57 steps. The run from blank tape starts the same shape with z = 11.
  - For 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC, no halt was found among 5,360 walls up to 200 cells. The parity abstraction does not close.
- **PR 78 laps** ([`followup/attractor-lap.md`](followup/attractor-lap.md)):
  - An exact word simulator with symbolic counts records every branch condition.
  - 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC has a three-level orbit: highway, era map C(L) to C(L+2), and regimes with K = 2^(8+r) + 5. The branch path changes every era, so no fixed lap exists.
  - 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE and 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- are growing counters with no fixed-shape hub.
- **Summary certificates, finite-state version** ([`followup/rlepds-nov26.md`](followup/rlepds-nov26.md)), technique B of the
  survey: `tools/c/rlepds.cpp` decides none of the 509 open holdouts; the note says why cryptids PR 37's round is out of reach.
- **PR 42 return shapes** ([`followup/return-shape.md`](followup/return-shape.md)), no closure: an automatic
  version of the PR 42 proof shape closes on that machine in a second and on none of the 501 open holdouts.
- **Counter programs from pattern counts** ([`followup/pattern-counts.md`](followup/pattern-counts.md)), technique C
  of the second brainstorm, negative: the program built from n-cell pattern counts reaches the halt on all nine
  machines with known proofs that were tried, and on 48 of the 49 targets. A rearrangement test (same counts, other
  order) refutes the vocabulary for 434 of 469 open machines; the rest are mostly Collatz-like. Tools: `tools/patcount/`.
- **PR 89 odometers** ([`followup/odometer.md`](followup/odometer.md)), no halt reached:
  - 1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE--- to 1.6·10^712 steps;
  - 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD to 1.2·10^1572 steps (closest approach: an empty block next to a block of 49 copies);
  - 1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE--- to 1.4·10^515 steps. That machine is the F05 core table with E1 = 1RF and F0 = 0LD, mirrored and started in E, and it halts exactly when E reads 1 with a 1 on its right.
  - 1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---, the same table started in A, ran to 1.6·10^522 steps.
- **Base-5 family as digit strings** ([`followup/digit-strings.md`](followup/digit-strings.md)), technique D of the
  second brainstorm, no invariant: the block sizes of the forty machines on the core
  1RB0LC_0RC0RB_1LD0RE_0LE?LF_1LA0LB_??--- are patterned in base 5 (periods 2, 6, 18 from a factor 2/3), but drifts
  occur in which more than a hundred leading digits cancel exactly, so no digit condition keeps a drift away from 0.
  Tools: [`tools/digit-strings/`](tools/digit-strings/).

The scripts behind the follow-up are kept in the project's shared files, not in this repository.

**Tokens before classes, 27 November 2026:** [`followup/token-grammar.md`](followup/token-grammar.md) cuts the tape
into run tokens before closing over call summaries. Learned classes over tokens still derive a false halt; naming
each tail by the call that produced it re-proves 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF in 0.2 s with a
certificate that an independent checker accepts. No open holdout was decided. Tools are in
[`tools/tokens/`](tools/tokens/).

**Frontier-window decider, 27 November 2026:** [`followup/frontier-window.md`](followup/frontier-window.md) tries
"split only the end words" from the write-only note. An exact window of 32 cells at the left frontier plus call
summaries on 8-cell classes proves 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE automatically, with a certificate
that a separate checker accepts and no learned classes. It does not close the second machine of cryptids pull
request 42 by itself; with classes named by their call (`fwnamed.cpp`, the idea of the token follow-up) the same
tool closes both. Screens of the 501 open holdouts with either kind of class find no closure. Tools are in
[`tools/frontier-window/`](tools/frontier-window/).

**Alk's warm-start proof, 28 November 2026:** [`followup/warm-history-ngram.md`](followup/warm-history-ngram.md)
studies busycoq pull request #121, a 58-line Rocq proof of 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF: busycoq's
n-gram decider with tape histories, started after 30,000 steps of the history machine instead of from blank tape.
Re-implemented here, it needs both the histories and the warm start. Screens find no transfer: 90 settings on each of
the 501 open holdouts, and busycoq's own CPS_LRU and RWL_mod deciders (re-implemented) on the 20 holdouts whose table
busycoq already decides from another start state. Tools are in [`tools/warm-ngram/`](tools/warm-ngram/).

**Nested counter levels by grammar compression, 4 December 2026:** [`followup/levgram.md`](followup/levgram.md)
writes each run as the depth of the carry at every arrival of the head at a tape end and compresses that history
with Re-Pair. Counters with levels at a tape end give ruler-like histories with one rule per level. On the 493 open
holdouts the screen passes 95, including every machine of the hand-decoded R01 (45) and R11 (7) families and none
of R02, R03, R05, R06, R07, R09, R10, R12 or R14. Leads: the unanalysed block list
1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD (deepest carries of the sweep), and 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---,
whose carry statistics match the binary-odometer list of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---. Decides nothing.
Data in `holdouts/levgram.json`; tool `tools/py/bbtools/levgram.py`.

**Halt certificates, 4 December 2026:** [`followup/halt-certificates.md`](followup/halt-certificates.md) makes a halt
found by `rleaccel_rec` a Lean theorem with no hand work. `tools/lean/TM/MacroRun.lean` is the macro run with every
move proved, and `tools/py/bbtools/rleaccel_halt.py` writes the certificate. All 63 known five- and six-state halters
that `rleaccel_rec` reaches were certified, up to 10^197282 steps. No holdout was decided: none of the 39 halting
holdouts is reached by `rleaccel_rec`.

**Hit screen, 27 December 2026:** 445 open machines were tested for the two facts that made cryptids PR 123 possible: rare dangerous trips, and regular times between them. 63 open machines have the first, none was found with the second for the trips that decide it. Its fuel induction and its size-limited class of words are the parts to reuse ([`hit-screen-dec27.md`](hit-screen-dec27.md)).
