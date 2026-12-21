# What the Chilczuk proof (id 31480) teaches, and where else it could work (13 Nov 2026)

## The method in one paragraph
1. **Encoding.** At chosen checkpoints the tape is `zone | w^N | T | u^M | tail`: a short irregular zone plus two
   unbounded periodic runs. Checkpoints are the moments the zone shows one of a few "canonical" patterns (6 here,
   found by search, not by understanding the zone).
2. **Lemma A (periodicity).** The zone is a finite-state engine: after a fixed number of sweeps it is back in the
   same pattern having eaten P copies of w and added dM copies of u, for all N and M. Found by running a symbolic
   simulator once with N, M as variables.
3. **Lemma B (conversion).** With r < P copies left, one symbolic run to the next checkpoint; the new counts are
   affine in M, and the next node depends only on (node, r, parity of M).
4. **Domain and closure.** State = (node, r, parity), with **every** M ≥ 500 allowed. A BFS over states (385 nodes,
   4 of them families with one more symbolic count k) closes. Nothing about M beyond its parity is tracked, so no
   Collatz-type question arises: no class halts.
5. **Formalisation.** Each lemma is split at checkpoints every 25–200 sweeps and each piece is replayed by busycoq's
   reflexive symbolic executor `es'`; closure arithmetic by `lia`. Their own simulator is not in the trust base.

## Why our search on the same machine failed
- We tracked residues of the stack size and let the queue grow; they keep M free and only split by residue when a
  check needs it (affine classes, "peel" the base point when it behaves differently).
- We used an unsound threshold for the engine lemmas; they record every assumption of the symbolic run as a linear
  constraint and check the constraints at the extreme points of use (their earlier checker `verify3`, which only
  checked the smallest M, was also wrong and was replaced).
- We had 3 engine cycles from 30 epochs; a BFS over all classes finds 6 and a second stack word.

## General lessons for our other machines
- "The next epoch depends on residues" is not evidence of a Collatz problem. First ask whether **any** class halts.
  If none does, a finite cover probably exists; if one does, we get either a halting proof or a real cryptid.
- Don't decode the engine. Treat it as a black box, find its recurrence by symbolic simulation, and let the BFS
  enumerate its patterns.
- Allow one extra symbolic count (a "family") when the junction word grows; that is what closed their last cases.
- Mutation-test the closure checker (they inject 9 defects and check all are reported).
- For Lean/Coq, replay through checkpoints with a verified symbolic executor instead of verifying our own tool.

## Candidates in our list (open, in no busycoq PR as of 12 Nov)
Fit = bounded engine + two or three periodic runs + phases that swap or rebuild them.

### Strong fit
| machine | what we already have | missing piece |
|---|---|---|
| 1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC (G08) | both regimes proved in Lean for all sizes; cycles grow ~8x | transitions between regimes (= lemma B) and closure |
| 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA (G09) | sweeps proved; two blocks swapped, x7 per round | the right-end turnaround as a rule, closure |
| 1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB | sweeps proved; small counter eats a block, rebuilt 4/3 larger | counter cycle (lemma A), rebuild (lemma B), closure |
| 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA (G06) | lemma A already in Lean: 84 trips trade 5 d's for 31 c's, any number of periods | resets by r = m mod 5 and closure. The newer tracker calls it a cryptid, so a halting class may exist |
| 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA | both bulk phases proved for all lengths | the short left zone as a function of the length's residue, closure |

### Plausible, needs the "family" extension or more decoding
| machine | note |
|---|---|
| 1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB--- (G10) | `w^n … a^k`, n+1 and k−1 per bounce, then a long rebuild |
| 1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD--- (G02) | `a^n S b^k`, same shape; the rebuild of S is long. Both are "Chaotic Bell Class 3", where relaxed rules are reported to halt |
| 1RB0RF_1RC0LD_1RD0RA_1LB1LE_0LB0RE_0RD--- and 1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE (G09) | phases proved as one-cycle rules; level-to-level map missing |
| 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD (G08) | main regime proved; phase ends and nested phases only observed |
| 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA--- (G07) and 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- (G05) | every rule seen is proved and none halts, x10/3 per epoch; but the list of runs has unbounded length, so several symbolic counts |
| 1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC (G07) | levels of (ones, words), +15 ones per word, rebuild 1 word per 7 ones; unbounded number of levels |

### Poor fit
- The five "counter eating a reservoir" machines (G07) and the bouncers with a chaotic zone or wall: the zone is a
  slowly growing chaotic counter, not a finite engine, so there is no lemma A.
- The cryptids with a kernel `halts_iff`: some class really does halt.
- Nested ternary / base-4 / base-5 block counters (G01, G03, G06): tapes of the right shape with small blocks do
  halt, so a domain "all sizes ≥ c" cannot be closed.

## Effort (rough guesses, not measurements)
The author took 16 days for one machine, starting without tools, and about 225 CPU-hours of Rocq.
With a reusable pipeline (symbolic simulator with recorded constraints, BFS prover, class-based closure checker):
- pipeline once: 2–4 days of a thread (our `bbtools.symtm` and G09's `py/decide/fs.py` are a start);
- per strong-fit machine: about a day to learn whether it closes, hits a halting class, or blows up;
- formal proof of one that closes: days of CPU if it has hundreds of nodes, hours if it has a handful.
A cheap first test for every candidate: run the engine symbolically from each residue class and look for a halt.
