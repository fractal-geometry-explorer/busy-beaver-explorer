# DeepMind's word-run reductions as runnable programs (cryptids PR 61)

DeepMind's cryptids PR 61 (merged 4 December 2026, `BusyBeaver/BB6/Accelerations/WordRunReduction/`) proves
`IsWordRunCryptid` for 23 BB(6) machines. All 23 are open here: the 22 of the leads list and
`1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB`, whose analysis lives in `bb6-1RB1RA_1LC1LD/`. Each proof defines a
macro step `stepMacro` on states (mode, two stacks of word runs), an invariant `ValidState`, and a start `s0`, and
proves: blank tape reaches `s0`; from a valid state, `stepMacro` either returns a valid state that the machine reaches,
or returns `none` and the machine halts within 32 steps. So each machine halts if and only if the `stepMacro` orbit of
`s0` reaches `none`.

This folder turns those definitions into programs, without Mathlib and without translating them by hand, and runs
screens on them (lead 15 of the 5 December list).

## How the programs are made

- `extract.py` cuts each proof file (and its `Part*.lean` files) into top-level declarations, keeps `inductive`,
  `structure`, `def`, `abbrev` and `instance`, drops theorems, replaces each `decreasing_by` proof with `sorry`, and
  compiles the result on Lean v4.35.0-rc4 core with `prelude.lean` (the computable part of `Defs/WordRun.lean`) and
  the computable part of `Common.lean`. Declarations that do not elaborate without Mathlib (tape encodings, `Cfg`,
  the machine itself) are dropped one round at a time. `stepMacro` and `s0` must survive, and they do for all 23.
- `driver.py` adds a small stdin/stdout protocol and compiles a native binary: `I` prints `s0`; `S state` runs one
  `stepMacro`; `T n k state` runs n steps printing every k-th state; `V state` evaluates DeepMind's `ValidState` (for the
  12 machines where it is executable); `W` prints the orbit checkpoints stated in the proof file.
- `build.sh` does all 23 (about 2 minutes on 4 cores) and runs `witcheck.py`.

**Check.** The proof files state 809 orbit checkpoints (`iterWordMacro stepMacro n s0 = some s_n`, proved there by
the kernel). `witcheck.py` runs each extracted program from `s0` and compares: **809 of 809 agree**. The programs are
the proved definitions, compiled, not a port.

```
CRYPTIDS=/path/to/cryptids LEANBIN=/path/to/lean-4.35.0-rc4-linux/bin WROUT=/tmp/wordrun-out ./build.sh
WROUT=/tmp/wordrun-out python3 wrscreen.py orbit 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---
```

(`WROUT` must be outside this repository: Lean refuses files below a different lake root.)

## Results (5 December 2026)

Full numbers: [`results-20261205.json`](results-20261205.json).

**1. One pair halts together.** `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` and
`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` have byte-identical reductions: the two proof files differ only in the
machine's name, the F0 transition, and one step count inside one soundness case (6 steps against 8). `Mode`, the token
types, both stack specifications, `ValidState`, `evalCfg`, `stepMacro` and `s0` are the same text. Both machines
therefore halt exactly when the same orbit reaches `none`, so **one halts if and only if the other does**. This is the
F03 pair of [`holdouts/EQUIVALENCES.md`](../../../holdouts/EQUIVALENCES.md), where a local re-sync could not be found:
DeepMind's invariant supplies the context in which F0 is read. The combining argument is not yet a single Lean
theorem (the two files keep their definitions private); a proof would put both soundness sections over one copy of
the definitions.

The two orbits also agree state for state for the first 3,000 macro steps here (checked), as they must.

**2. Two more groups share one rule set but not an orbit.** `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`,
`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` and `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` (already known as one table
with three starts) have identical definitions except `s0`; so do `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` and
`1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`. Their orbits share no state in the first 50,000 (trio) and 100,000 (pair)
macro steps, so these stay separate questions. No other two reductions are equal.

**3. Orbits.** No halt. Macro steps run in 150 s per machine:

| machine | macro steps | frames at the end | bits in the counts | halting states found inside the invariant |
|---|---:|---:|---:|---|
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | 100,000,000 | 42 | 28 | 633 of 12,112 valid |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | 100,000,000 | 47 | 20 | 415 of 10,889 valid |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 2,700,000 | 2,336 | 1,008,890 | invariant not executable |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | 61,500,000 | 11,944 | 0 | invariant not executable |
| `1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA` | 10,200,000 | 337,188 | 16 | invariant not executable |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | 4,000,000 | 76 | 28 | 0 of 7,317 valid; door open (DFA check) |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | 50,800,000 | 108 | 13 | invariant not executable |
| `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | 83,900,000 | 5,970 | 5,022 | invariant not executable |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | 100,000,000 | 32 | 25 | 409 of 10,878 valid |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | 53,400,000 | 49 | 28 | 505 of 12,396 valid |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | 52,600,000 | 54 | 25 | 505 of 12,396 valid |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | 100,000,000 | 40 | 17 | invariant not executable |
| `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` | 100,000,000 | 12 | 77 | 1 of 17,782 valid |
| `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` | 600,000 | 1,834 | 208 | invariant not executable |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 2,800,000 | 2,382 | 1,044,795 | invariant not executable |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | 51,300,000 | 38 | 29 | screen aborted (stack overflow in the invariant) |
| `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE` | 100,000,000 | 51 | 22 | 127 of 11,088 valid |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | 4,200,000 | 75 | 27 | 0 of 7,438 valid; door open (DFA check) |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 2,700,000 | 2,337 | 1,009,480 | invariant not executable |
| `1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB` | 100,000,000 | 11,387 | 22 | invariant not executable |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | 99,000,000 | 51 | 34 | invariant not executable |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | 100,000,000 | 40 | 30 | 407 of 12,516 valid |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | 100,000,000 | 36 | 22 | 407 of 10,719 valid |

A macro step is one `stepMacro` call (a sweep or part of one), not a machine step; the proofs do not count machine
steps per macro step, so no machine-step bound is claimed. The three machines of the shared table grow by about 0.37
bits of count per macro step (one count becomes huge); most others stay at a few dozen frames with small counts,
the signature of binary counters (the README of PR 61 says the same for its guiding example).

**4. Halting doors inside DeepMind's invariant.** A cheap non-halting proof would follow if no state satisfying
`ValidState` had `stepMacro = none`. For the 12 machines whose invariant is executable, `wrscreen.py doorsV` perturbs
counts and tokens of orbit states, keeps the perturbed states that satisfy `ValidState`, and asks whether they halt at
the next step. Such a state is a genuine halting configuration reached from a valid one, so a hit shows that the
invariant alone cannot prove non-halting. 9 machines have hits. The two with none are the shared-rule pair
above, whose invariant is a pair of DFAs (31 and 21 states) on the two stacks: computing the reachable DFA states
shows that `ValidState` admits the halting case (mode `mER`, empty right stack, left DFA state 6 or 21). So for all 11
the halting door is inside the invariant, as expected for genuinely hard machines.

**5. Translated cycles.** None. The N1 screen (`wrscreen.py cycles`, first 100,000 macro steps) found 5 repeating
shapes with a constant count change, all with a negative component: finite drains, not cycles.

## What was not done, and why

The leads list asked for a translation into `tools/rsys`. That format needs rules written as guards and updates; these
`stepMacro`s are general recursive functions (for example `bumpZeroR`, which walks down the right stack carrying a
zero), with up to 7,000 lines of definitions. Using the compiled definitions as an oracle gives exact runs and the
screens above without a hand translation; `absint`-style closed-set screens would still need the translation.

The equivalence of finding 1 deserves a Lean proof (both soundness sections over one copy of the definitions, plus the
general "valid orbit ⇒ halts iff it reaches `none`" lemma), which needs Mathlib.
