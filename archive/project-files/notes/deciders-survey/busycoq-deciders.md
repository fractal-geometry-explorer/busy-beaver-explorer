# Generic deciders in busycoq and how the BB(5)/BB(6) proofs use them

Research note, 24 Nov 2026. Sources: local clone of `fractal-geometry-explorer/busycoq` (`master` = meithecatte's busycoq,
and the `BB6` branch = mxdys's BB(6) partial proof, commit 33209bc), the bbchallenge wiki dump of 17 Nov 2026
(`notes/bbchallenge-wiki-20261117.xml`), the BB(5) paper (arXiv 2509.12337), and our earlier decider reruns in
`deciders-rerun/`. Nothing was pushed or posted.

## 1. The short answer

Almost every machine is settled by three generic ideas, in this order:

1. **Simulate and look for a loop** (halting, cyclers, translated cyclers / Lin recurrence). This alone settles about
   97% of the BB(5) enumeration.
2. **Closed tape languages (CTL)**: find a regular set of tapes that contains the start, is closed under a step and
   contains no halt. n-gram CPS, RepWL, CPS_LRU, FAR, WFAR and MITM-DFA are all ways of guessing such a set. This
   settles almost all of the rest.
3. **Inductive / accelerated simulation** (shift rules, bouncers, counters proved by induction: busycoq's Bouncers,
   mxdys's Inductive, RWLAcc, RRBA). In BB(5) this was barely needed; in BB(6) it carries tens of thousands of
   machines that CTL cannot.

Everything left after these is a "holdout" and gets an individual proof, usually from a *proof template* that is
re-instantiated per family.

## 2. BB(5): the two pipelines

### 2a. Original busycoq (`master`, `verify/` + `beaver/`)

Untrusted Rust deciders (`beaver/src/decider/*.rs`) emit certificates; a Coq-verified checker (extracted to OCaml)
accepts them. Run on the bbchallenge seed database of 88,664,064 machines (counts from `README.md`):

| decider | Coq file | Rust | what it detects | decided |
|---|---|---|---|---|
| Cyclers | `verify/Cyclers.v` | `cyclers.rs` | the exact configuration repeats | 11,229,238 |
| Translated cyclers | `verify/TranslatedCyclers.v` | `tcyclers.rs` | the same tape window repeats at a record edge, shifted | 73,860,624 |
| Backwards reasoning | `verify/BackwardsReasoning.v` | `backwards.rs` | every way of reaching a halt dies within a bounded depth when run backwards | 2,035,576 |
| Bouncers | `verify/Bouncers.v` | `bouncers.rs` | the head sweeps over growing periodic blocks `w^n` by a linear rule | 1,406,032 |
| left undecided | | | | 132,594 |

Individual proofs on top: Skelet #1, 10, 15, 26, 33, 34, 35 and the five "Finned" machines (`Skelet*.v`, `Finned*.v`).

### 2b. Coq-BB5 (mxdys, the published proof)

Coq-BB5 enumerates in Tree Normal Form (181,385,789 machines) and runs each through a fixed pipeline.
Numbers from Table 3 of the BB(5) paper (my fetch of that table was a summary, not verbatim; the rows sum to the total):

| stage | what it detects | nonhalt | halt |
|---|---|---|---|
| Loops (`Decider_Loop.v`) | halting, or Lin recurrence (translated cycle), at step limits 130, 4,100, 1,050,000 | 126,994,099 | 48,379,711 |
| n-gram CPS (`Decider_NGramCPS.v`) | closed set of local windows (n-grams), with fixed-length or LRU history | 6,005,142 | 0 |
| RepWL (`Decider_RepWL.v`) | closed set of tapes written as words with repeat counts capped (`w^{≥k}`) | 6,577 | 0 |
| FAR | finite-automaton CTL, one side DFA, the other derived NFA | 23 | 0 |
| WFAR | weighted automata (counts), handles bouncer/counter balance | 17 | 0 |
| long halters | plain simulation up to 47,176,870 steps | 0 | 183 |
| sporadic | individual proofs (the busycoq Skelet/Finned files, plus Skelet 17) | 13 | 0 |
| 1RB-reduction | | 24 | 0 |

Note what *didn't* survive into Coq-BB5: cyclers, backwards reasoning, bouncers and halting segment were all
subsumed by Loops + n-gram CPS + RepWL.

## 3. BB(6): the `BB6` branch

`README.md` there describes the design: "proven correct deciders" settle most TNF machines, individual proofs
(about 3,000 machines) settle the rest, and an equivalence-class step (`Eqv_v2.v`, `Eqv_v3.v`) lets one proof cover a
whole class. The holdout list is "about 607" classes, our `BB6_holdouts_608.txt`.

### 3a. The root pipeline, `verify/Enumerate62.v`

Each TNF node is passed through `decider` in this order (first success wins):

1. `TC_state.decide` (halt + translated cycler) at step budgets 50 / 100 / 200
2. `NG` n-gram CPS with n = 1, 2, 3
3. `TC_state` at 2,000 steps
4. `NG` with history, `RWL_mod` (RepWL) with block sizes 2, 3, 4, 6
5. `TC_state` at 100,000 steps
6. `NG` with longer history, `CPS_LRU` with block sizes 2 to 12, then a few mixed NG / CPS_LRU / RWL_mod settings
7. `TC_state` at 1,000,000 steps
8. otherwise Unknown

The repo does not record how many machines each root stage settles (the README says the full run takes "about a
month" and is not built by `make`).

### 3b. Second pass: the same deciders with per-machine parameters

Machines the root pipeline leaves Unknown are proved one lemma per machine, each calling a decider with tuned
parameters. Counting distinct machine strings per file (`verify/*.v`, my count):

| decider (file family) | Coq core | what it detects | machines |
|---|---|---|---|
| CTL with tuned params: `CTLv1/2`, `NG_v1`, `CPS_LRU_v1-4`, `RWL_mod_v1-5`, `CTLCertv1` | `CTL.v` / `CTL62.v` | n-gram CPS, CPS_LRU, RepWL-mod, RNGS, MITM-DFA (explicit DFAs) | ~201,000 |
| Inductive, halting (`IndHaltv1-2`) | `Inductive.v` | accelerated simulation to a proven halt | ~13,400 |
| Inductive, non-halting (`Indv1-7`) | `Inductive.v` | "Nested Repeater" tape compression + rules found by specialising known rules; did Finned, helix, some bell-eats-counter and sync-bouncer-counter | ~6,300 |
| RRBA (`RRBAv1-10`) | `RRBA.v` | recursive record-breaking analysis: shift-recursive counters, sync bi-counters (Skelet 10-like) | ~5,000 |
| RWLAcc, halting (`RWLAccHaltv1-9`) | `RWLAcc.v` | macro-machine simulator with shift and bouncer rules | ~4,700 |
| translated cycler, big budget (`TCv1-3`) | `TC.v` | Lin recurrence up to 2^60 steps | ~430 |
| (UB)RRBA halting | `RRBA.v`, `Inductive.v` | record-breaking, halting only | ~290 |
| FAR (`FARv1-4`) | `CTL.v` (`RWL_mod_FAR`, `CPS_LRU_FAR`, `RNGS_mod_QSym_FAR`) | one-side DFA from a CTL generator, other side derived NFA | ~545 |
| LongAcc / LongLoop | `LongAcc.v`, `LongLoop.v` | long-period loops with acceleration | ~100 |

Equivalence files (`Eqv*.v`) map another ~6,400 machines onto a proved representative.

### 3c. Third pass: proof templates (the holdout work)

About 300 further files are templates for one mechanism, re-instantiated per machine with a small certificate:
SOC/SOBC/SOMDC (shift-overflow counters), SBC (sync bouncer counters), BEC (bell eats counter), FractalType*,
Cubic*, Loop4*, Sk1* (Skelet 1-like), CounterClass*, FIB*, Bell*, plus the `PR_*` files and the per-PR proofs
contributed by others (ours included). `README.md` lists the Rocq tactics they share (`es`, `ind`, `follow`, ...).

## 4. Can any of this be applied to our 608 holdouts?

**As they are, no.** The 608 are by construction what is left after every decider above has run, many with heavy
per-machine parameter search. Our own reruns confirm it:

- `deciders-rerun/` on 257 of the 608: translated cycler to 2·10^9 steps, RepWL, n-gram CPS sweeps and backwards
  reasoning to depth 3,000. **0 decided.** One machine only ran out of budget in backwards reasoning rather than
  failing: `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`.
- `notes/satnote.md`: SAT search for a two-automaton CTL on 558 open machines found none up to 11 DFA states per side
  (513 machines) or 6 NFA states.
- The wiki reports MITMWFAR as too slow on BB(6) holdouts, and Enumerate.py with extreme parameters solved 11 of an
  earlier 2,728.

**What could still pay off** (in rough order of value per effort):

1. **Proof templates, not deciders.** Each template in §3c is a decider for one family with a parameter search.
   Matching our families (`plan/families.md`) to existing templates is the most productive route: e.g. the F02
   shift-overflow counters against the SOC/SOBC/SOMDC templates, F03 binary counters against CounterClass/BEC,
   F06 Skelet 1-like counters against `Sk1*`. This is what the upstream PRs have been doing.
2. **Inductive.v with hints.** It supports "Fixed Length Repeater" and "Others" modes that take human hints, and it
   extracts to a native `./decider` (`make && make decider`). For machines where we already know the block
   structure (F01, F05, F09), supplying the repeater words as hints is a cheap experiment the generic run never did.
3. **mxdys's newer FAR method** (`ccz181078/TM`, branch `FAR`, not in our scope here): it decided 113 of 1,534
   holdouts on first application. Worth checking whether it has been rerun on the current 608 with larger
   automata; the repo is outside this session's GitHub access.
4. **Backwards reasoning with a bigger budget** for `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`, the one machine that hit
   the budget instead of failing. Low odds but cheap.

Pure CTL-style deciders (n-gram CPS, RepWL, FAR, DFA SAT) look exhausted for this set: the remaining machines need
arithmetic (when a counter rolls over, when a block runs out) that a regular language cannot track.
