# What busycoq pull requests 143 to 146 teach (10 December 2026)

On 9 December 2026 Alex Havrilla (Google DeepMind; his commits use an `@google.com` address) opened four busycoq pull
requests, each deciding one holdout. All four compile here (Coq 8.20.1 on BB6 e4a955c, closed under the global
context; logs in `/mnt/project-files/upstream-watch/busycoq-prs/143-146/`) and are recorded in
`holdouts/external.json`. This note explains how the proofs work and what carries over to our open machines. The
proofs and their engines are DeepMind's work. This note only reads them and reuses them.

**Result of the transfer: an independent cross-check of busycoq #147 to #149.** We ran #146's proof again on three
related tables (Coq on busycoq's definitions, closed under the global context). DeepMind had already opened pull
requests #147 to #149 for the same three machines, with the same construction, a few hours earlier. Those pull
requests decide the machines. Details are in section 5.

| machine | relation to #146 | proof here | Coq 8.20.1 |
|---|---|---|---|
| `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | the lockstep twin (same tape, states split) | #146's file with a 133-line patch (`coq/twin146.patch`) | 145 s, coqchk OK (21 min) |
| `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` | #146's table started in state B | 105 lines on top of #146 | 56 s after #146 |
| `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | the twin's table started in state B | 105 lines on top of the twin port | 57 s after the twin |

| PR | machine | verdict | lines | compile here |
|---|---|---|---|---|
| 143 | `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC` | never halts | 18,581 | 104 s, coqchk 139 s |
| 144 | `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` | halts | 8,287 | 254 s (coqchk stopped at 1,500 s) |
| 145 | `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` | never halts | 21,958 | 124 s, coqchk 235 s |
| 146 | `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | never halts | 11,900 | 138 s, coqchk 1,096 s |

## 1. The shape all four share: a proof-carrying accelerated simulator

Every file has the same four layers.

1. **A compressed tape as a Gallina datatype.** Counts are binary `N`, never unary:
   - #143/#145: stacks of blocks `SBr z a k`, a tagged right tape `RTape` that ends in a wall `RWall km`, and an
     `FChain`, a chain of nested halving/quartering counters.
   - #144: run-length items `Iz k`, `Ia1`, `Ic0`, `It0 d`, with a lazily carried prefix `Pref`.
   - #146: tokens `VZ0 | VD2 | VP20 k` (runs of the digit pair 2,0) with a head flag and a tail flag.
2. **A computable macro step on that datatype**, with many special cases: carries, sweeps, drains, fused super-steps,
   "fast roll" odometer jumps.
3. **One soundness lemma per macro-step branch, proved against `tm`.** Contact with the machine is confined to a few
   hundred lines: the step lemmas `tm_A0 … tm_F1`, one tactic `tm_step_one` that picks the matching step lemma, and
   `exec_prog n`. In #146 these are lines 1871 to 2450 of 11,900. Everything above that layer is pure arithmetic on
   the datatype.
4. **A closing argument evaluated by `vm_compute`:**
   - #143/#145: a **shifted cycle**. 269,818 macro steps (#143) reach `BSRt fc (rtCycle (2000 + 60593))`. A checker
     then shows that 5,762 more macro steps lead from any such state to `rtCycle (3907 + base)`. Two lemmas make that
     one run cover every case. `shiftK` says the macro step treats every wall count `km ≥ 500` the same way, up to
     the offset. `hasRefFC`/`shiftFC` say the step never looks inside the deep part of the chain `fc`, only at
     three numbers on top (`cOut = 141`, `topAr = 5`, `topRm1 = 7`), so the deep part can be any chain with that
     summary. `progress_nonhalt` closes the proof.
   - #144: **iterate to the halt.** `stepB_sound : BStateHalts (stepB s) -> BStateHalts s`, and
     `runB_N 1736693 BInit0` evaluates to the halting state. Our own runs had gone 8.83·10^12 steps without a halt.
   - #146: **a symbolic engine and an invariant.** `stepTowerSym` runs the token machine with values that are either
     exact (`SVConc`) or symbolic (`SVSym`). A symbolic value has base-3 power towers with lower bounds, interval
     bounds, and residues modulo 2^a·3^b·5^c (Carmichael λ, memoised `zMod`). The entry run from blank tape
     (207,463 symbolic steps) reaches a configuration with five counters `x, t0..t4` that satisfies `InvM5`. Fifteen
     symbolic runs, one for each value 3 to 17 of a small parameter `r`, show that every `InvM5` configuration moves
     on to another one.

The engines are written once and specialised by data. #143 and #145 share one engine; #145's table is #143's
started in E and mirrored. Their sections have identical names, and only the encodings and the cycle constants
differ.

## 2. How the invariants were probably found

The files do not say. Their constants suggest the method:

- **#143/#145:** run the macro simulator, watch for a state whose small part recurs while one counter grows, and
  read off the period (5,762) and the shift (1,907). The threshold 500 and the summary of the opaque chain are what
  the macro step needs to be blind to everything else. This is the macro-level version of a translated cycler.
  Our README had already seen the recurrence: "the zone right of the tail repeats exactly every 13 visits to the
  right end".
- **#146:** run the symbolic engine from the entry state and collect the shapes it reaches. The shapes are five
  counters plus a parameter `r` in 3..17. `InvM5` states the bounds and residues that keep the engine on known
  branches. The "strict" entry and exit checkers then check that each case returns to the same family.

In both cases the invariant lives at the level of the accelerated simulator, not at the level of cells. The
simulator is cheap to write once its soundness lemmas exist, so the search for an invariant is a computation.

## 3. What transfers, and where

| idea | needs | our open machines where it may apply |
|---|---|---|
| **Re-run a proof on a related table** (section 5) | the proof touches the machine only through a few step lemmas | lockstep twins and same-table/other-start relatives of every decided machine (`tools/deepmind/neighbours/screen.py` finds them) |
| **Shifted cycle behind an opaque deep part** (#143/#145) | a macro step that is shift-equivariant in large counters and reads only a bounded summary of a deep structure | G08 bouncers with an exactly repeating zone: `1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---` (queue of counters), `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` (several periodic regions), `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` (odometer on separators) |
| **Symbolic values with tower bounds and {2,3,5}-adic residues** (#146) | a map whose values are towers b^x and whose branches depend on residues and coarse sizes | the base-k odometers in G06: the nested base-5 family `1RB0RC_1LC0RD_0LD0LC_1RE0LA_…` (5 open), `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` (base-3 separators, the same block-list countdown as #146), `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` (base-4 counter on block lengths) |
| **Verified accelerator run to a halt** (#144) | a halting candidate whose halt lies beyond plain and RLE simulation, and a carry algebra (here base 3/2) that the accelerator can apply in O(1) | the probable-halters in `HALTING_ODDS.md` whose accelerated runs stopped before a halt; G10 "list of block pairs" machines |

Two limits:

- **The engines are big because they are generated.** 8,000 to 22,000 lines for one machine. Upstream's maintainer
  asks for short proofs that reuse existing tools (`notes/busycoq-upstream-style.md`). A port should reuse the
  original file, not copy it. That is why our two start-B files are 105 lines on top of #146 and the twin port.
- **A macro engine fixes the machine's local rules.** A one-transition change that the base rules pass through
  breaks them. `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` (#146's table with F1 = 1RB) fails at the far-end rule
  `step_B_cons_three_nil_gen` (line 2253), which uses F1.

## 4. DeepMind's newer cryptids reductions (main 1c83855, 7 to 9 December)

Since our survey of 6 December (`holdouts/DEEPMIND_NEW_REDUCTIONS.md`), cryptids added 12 `HasTransducerReduction`
proofs (PRs 82 and 83, `Defs/Transducer.lean`). 25 files are now in `Accelerations/TransducerReduction`.
Odometer reductions now number 29 files, after 7 more in PR 85. Segmented reductions grew by batches 2 to 5. A
transducer reduction says that the run from blank tape is governed by a closed word-stack transducer. It has 2 to 8
modes and finite token alphabets on each side, with words of at most 8 cells. The alphabets are strictly sub-Kraft
(not every tape is an encoding), the stack expansion bound is 512..2048 steps, and there is one halting exit gate.
Like the other reductions, it decides nothing on its own. What it adds is a certified finite alphabet for each side.
That alphabet is the first layer that an engine like #143's or #146's needs (section 1, item 1). #146's machine has an odometer
reduction in cryptids (`Accelerations/OdometerReduction`, via the stack reduction of cryptids PR 56). The busycoq
proof then needed the symbolic tower engine on top of it. So the reductions are the right starting point, and the
work left is the closing argument.

## 5. The three new proofs

**The twin.** `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` writes the same tape as #146's machine step for step,
until it halts (Lean, `TwinTape.lean`). The twin's C is #146's C after B reads 0 and E after D reads 0. The twin's E
is #146's F, and its F is #146's C. The twin halts only in E on a 0 at the right edge. So #146's proof can be run
again with the twin's table: change the step lemmas and `tm_step_one`, and see what breaks. Exactly one thing did.
#146's right-facing configuration `cfg_B` (state C reading the right tape) is the twin's state E everywhere except
in `step_B_singleton_gen`. There, B has just read 0 at the far end and the state is the twin's C. Splitting it into
`cfg_B` (state E) and `cfg_Bc` (state C) was the whole change. Every other lemma, the 207,463-step entry run and the
15 invariant cases re-checked unchanged. This also shows that the twin's halting configuration (E reading 0 at the
edge, #146's `cfg_B _ []`) arises only through `step_B_singleton_gen`, where the twin is in C.

**Start in B.** `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` is #146's table started in state B (states renamed A→C,
B→A, C→B). `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` is the twin's table started in B. From blank tape both reach
#146's raw configuration `REra true [VZ0] false` after 42 steps. From there #146's symbolic engine reaches an `InvM5`
configuration after 263,397 steps (found with `vm_compute` in 55 s). The new file proves the 42 steps, runs the
entry checker from the new start, reuses `invM5_step_of_cases` and `m5_cases_all`, and transfers the result with
busycoq's `perm_nonhalt`.

Files: `holdouts/<machine>/coq/` (`build.sh` fetches PR 146 at 962556a and builds from a BB6 checkout; `build.log`).
The twin's folder has the patch and `port.py`, which makes it. Clean rebuilds at BB6 e4a955c pass. coqchk passed
for the twin (21 min); for the two start-B proofs it was still running when this note was written.

**Upstream: DeepMind got there first.** Alex Havrilla opened busycoq pull requests #147, #148 and #149 for exactly
these three machines on 9 December 2026, between 22:10 and 22:31 UTC, a few hours before this port. Each is a full
11,900-line copy of #146 with the same changes as ours: the twin's step lemmas, the right-facing configuration in
state E, the B-start entry `REra true [VZ0] false` and 263,397 entry steps (94 and 105 changed lines against #146).
So our files are an independent cross-check, and nothing goes upstream from here. They differ only in size: two of
ours import #146 instead of copying it.
