# 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD

bbchallenge id 147121, a BB(6) holdout (group G06). Family: **doubling phases on a growing junk tape**.
**It never halts (Lean, 25 December 2026).**

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1LA | --- |
| C | 1LD | 0LA |
| D | 1RE | 0LE |
| E | 0RF | 1RE |
| F | 1LB | 1RD |
## It never halts (Lean, 25 December 2026)

Theorem `never_halts'` in `../1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/lean/Never.lean`; `native_decide` for one finite check, the rest by the kernel.

Take the tape each time the head is in C at the left end of the written cells of the mirrored machine, that is, at the right end here in
state E. Every second cell is 1 and the
others spell a word over 0 and 1, read here from the far end of the tape towards the head. Write `ps(b, w)` for the
running parities of w, started with b, with the last one written twice.

* Crossing (`cross_word`), for a word that ends in 0: `w -> 1 1 ps(1, w)`.
* Round (`round_word`), for a word that ends in 1: `U 1 0^(2k+1) 1 N -> U 0^(2k+3) ps(0, N)`, where N has no odd run
  of 0s between two 1s. Several rounds with N = 1 are taken together (`drain_word`).
* The far end of the word is a wall `(110)^n`. The machine halts only if a round finds no odd run of 0s, and the wall
  has one in each block.

`Cert.lean`, in the same folder, proves: if an automaton passes a finite check (the rules lead from accepted words to accepted words, and
each accepted word starts with a block of the wall), the machine runs for ever from every accepted word. `WallData.lean`
holds an automaton of 156,979 states that passes; it accepts the word of the run at step 10,804.

This machine is the table of `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` started in state F, in a mirror. One automaton settles both
machines. How it was found is in that folder's README.

**A second proof, checked by the kernel alone (28 December 2026).** [cryptids pull request 124](https://github.com/google-deepmind/cryptids/pull/124), by Alex Gu, open, proves in Lean that this machine and its twin never halt,
also with a closed set of words, but with two automata of 10,254 and 20,176 states and `decide +kernel` in place of `native_decide`. At commit `4684fec7` it builds here with
Lean 4.35.0-rc4 in 3 minutes: axioms `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` accepts the two machine files and the shared ones; both tables are ours. The same author's
Coq version, [busycoq pull request 170](https://github.com/ccz181078/busycoq/pull/170) (open), also compiles here (29 December, Coq 8.20.1, under 2 minutes, no axioms, `coqchk` accepts it).

## What it does

The left end of the tape stays put; the action is at the right end. A **phase** starts when the head, in state E,
reaches a new cell at the right end of

    L 1 0 1^P 0 (10)^Q 1^5 E> 0^inf          (Q = 2 at the start of a phase)

* `round` (`lean/Rules.lean`): `L 1 0 1^(p+7) 0 (1010)^(q+1) 1^5 E> 0^inf` -> `L 1 0 1^(p+5) 0 (1010)^(q+2) 1^5 E> 0^inf`
  in 28q+64 steps, for every p, q and every tape L: (P, Q) -> (P-2, Q+2) for P >= 7 and even Q >= 2;
* `rounds` (`lean/Rounds.lean`, induction): k rounds, (P+2k, Q) -> (P, Q+2k).

A phase with P ones costs about 3.5 P^2 steps. When the ones run out the head walks into the tape left of the block
and starts the next phase: often with P = 9, sometimes with `P' = 2P + 11`, which can repeat (37, 85, 181, 373,
757, ..., 3,145,717: 16 doublings in a row). With odd Q the round rule does not hold (the head turns into the ones;
checked on small cases) and the phase ends differently; this happens rarely.

What decides the next phase is the tape left of the block, a long irregular mixture of short words (`1^3 0`,
`1^7 0`, `1110`, ...) that the phase ends rewrite and that grows with the phases. No regular structure has been
found in it.

### What decides doubling or reset (`py/phase_ends.py`)

For each of the first 36 phases the tape after the rounds is copied and the phase end is run on it alone, recording
how far left of the block the head goes. Two kinds:

* **Short ends** read at most 56 cells and give P' = 2P + c, c set by those cells. The 14 cells `1110 11111 0 1010`
  give c = 11 and are left in place again, so the doubling repeats (37, 85, 181, ...; phases 28 to 36); other
  contexts gave c = 27, 15, 19, 5, -11, 31, 19.
* **Long ends** (24 of the 36) cross the whole tape left of the block, run into the blank tape beyond it, and give
  P' in {9, 29, 41, 65, 169}, whatever P was. They rewrite the whole left tape; the irregular words come from them.

So a doubling streak lasts while the cells next to the block allow a short end. Not yet done: the rules for the
short ends with symbolic Q (symtm stops with `NeedSplit` on `(10)^q`: the phase end turns the 10's into 1111's by
zigzag passes, which needs an induction of its own), and a description of what a long end leaves.

## The whole run is two sweeps (`lean/Sweeps.lean`, `py/sweeps.py`)

Every move of the machine belongs to one of two sweeps, and each sweep rewrites the tape by a rule of a few cells.
All of these are Lean theorems for every tape around them (`lean/Sweeps.lean`, by `rfl` and `TM.cross_r`).

**Left sweep**, state C, head moving left. Reading the tape right to left, in chunks:

| cells (left to right) | become | then | Lean |
|---|---|---|---|
| `b 1` (head on the 1) | `1 ¬b` | left sweep two cells further | `c_11`, `c_01` |
| `1 0 1 0` (head on the last 0) | `1 1 1 1` | left sweep four cells further | `c_1010` |
| `1 1 0` | `1 0 1` | right sweep from the new 0 (turn *a*) | `c_110` |
| `0 0` | `1 1` | right sweep (turn *b*: the left end of the tape) | `c_00` |
| `0 0 1 0` | | **halts** after 6 steps | `c_halt` |

**Right sweep**, state E, head moving right: ones are passed (`e_1`); a word `0 1^k 0` with k odd becomes
`0 (10)^((k-1)/2) 1 1` and the sweep goes on (`e_odd`); with k even the sweep turns into a left sweep (`e_even`,
turn *e*; `e_00`, turn *e0*, is k = 0: the right end of the tape).

Consequences:

* **Where it can halt** (`run_halts_only_at_pattern`, kernel-checked): the run from blank tape halts only if it
  reaches state C reading 0 with `1 0 0` to its left. The right sweeps can never halt (the cell behind them is
  always a 1).
* A left sweep never changes the parity of its position (its chunks have even length). It crosses a word `1^k 0`
  with k >= 2 when the word's 0 has the other parity, and stops at the first one whose 0 has its own parity (a
  *stopper*). No rule writes two zeros side by side, so `0 0` occurs only at the two ends of the tape, and the
  halting pattern needs the left end: the leftmost word `1 0`, reached by a left sweep of the wrong parity.
* **The left end of the tape is `(111110)^n`** and gains one word each time a left sweep reaches it. Its first word
  is a stopper for the parity that would halt there, so that parity cannot even enter it; the other parity crosses
  it, turns at the blank tape (`c_00`) and the right sweep restores it, one word longer. `c/leftend.c` measured
  3·10^10 steps: 181 left sweeps reached the left end, all safely; the region has n = 112 words at the end; and of
  the 172,806 other turns of left sweeps after the first 10^5 steps, none came nearer to the region than 318 cells.
  So the question was whether a left sweep of the wrong parity can ever cross the whole irregular tape between
  the block and this region.

`python3 py/sweeps.py check` runs the sweep rules and the machine side by side (3,000 turns = 800,174 steps, all
equal).

### The phase end as a walk into the left tape (`py/sweeps.py walk N`)

In sweep terms a phase end from `X 1^5 0 (10)^Q 1^5 E> 0^inf` (the end of the rounds, Q = P - 3) always starts the
same way: four round trips use up the word `1^5 0` next to the block (turns *a* at depths 4, 3, 2, 1, each left
sweep turning the `(10)^Q` into `1^(2Q)` and the right sweep turning it back). Then the left sweep enters X with a
parity fixed by the block, and everything depends on where its first stopper is:

* **short end**: a stopper within a few dozen cells. The sweeps bounce on it in pairs (turns *a* at depths d, d+1),
  eat it from the right, and the ones join the block: P' = 2P + c with c set by the eaten words. The doubling chain
  is the case `Y 1^7 0 1^5 0 (10)^2 | 1^P` -> `Y 1^5 0 (10)^2 | 1^(2P+11)`: one word `1^7 0` is eaten per doubling
  (a run of 17 such words lay next to the block when the chain 37, 85, ..., 3,145,717 started); Y is not read.
* **long end**: X has no stopper of that parity. The sweep crosses all of X, rewrites it on the way (pairs
  `b 1 -> 1 ¬b`), turns at the left end, and the right sweep rewrites it back; the next phase is decided after one
  or more of these whole-tape round trips (up to about 20), which is why P' then does not depend on P.

`walk` lists, for each phase, P, P', and the depths at which the left sweeps stopped (`edge` for the left end). Its
phase starts are found on the tape itself, so it also sees a few starts that `phases.py` skips (P = 23 and 7 after
phases 15 and 19).

## A halt needs the regular stretch to run out, in Lean (25 December 2026)

`lean/WallProof.lean` (`native_decide`): `halts_needs_short_end`, if the machine halts from blank tape, then at some time after step
300,000 the head has at most 16 written cells to its left and the situation is not one of 42 listed turns. In each of these turns
12 cells of the regular stretch (period 6) lie at most 4 cells to the right of the head (`turns_regular`, kernel). So the left end cannot give a halt as long as its first words are intact, for whatever comes from the irregular tape: the argument about the parity of the left sweeps, made by hand until now, is covered by a theorem.
That the stretch cannot run out is the proof above.

The certificate is two automata of 85 and 102 states, one reading each half of the tape from its far end; their closed set has 13,751
situations, 62 of them exits. In the run all 42 turns occur, and no other situation that close to the end occurs from step
6,452 to step 3·10^9 (`tools/c/short_end.cpp`, a direct count). Both Lean files are written by
`python3 tools/py/dfapair_exit.py 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD L 6 6 5 6 4 3e5 2e6 holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/lean`.

## Status

Decided: it never halts (above).

* Lean: `lean/Blank.lean` (halting configurations, no halt in 10^4 steps by the kernel, 10^7 by `native_decide`),
  `lean/Rules.lean`, `lean/Rounds.lean` (above), `lean/Sweeps.lean` (the sweep rules, and: it halts only at
  `0 0 1 C>0`).
* `py/phases.py` (exact accelerated simulator `py/tsim.py`, rounds skipped by the Lean rule for even Q only): 156
  phases, more than 3*10^13 steps (the phase with P = 3,145,717 alone is about 3.5*10^13), no halt. P = 9 starts 69
  of them.
* The only halting transition is B reading 1; the rounds cannot halt, so a halt would come at a phase end, and
  only at the left end of the tape (above).

## For later

* Prove the doubling phase end `Y 1^7 0 1^5 0 (10)^2 | 1^P -> Y 1^5 0 (10)^2 | 1^(2P+11)` in Lean from the sweep
  rules (symtm still stops with `NeedSplit` on `(1111)^q`; chaining `e_odd`, `c_1010` crossings by hand should work).

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/lean/check.sh
python3 holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/py/phases.py 156 1
python3 holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/py/phase_ends.py 36   # depth of each phase end, 20 minutes
python3 holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/py/sweeps.py check     # sweep rules = machine, 1 s
python3 holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/py/sweeps.py walk 30   # phase ends as walks, 10 minutes
gcc -O2 -o leftend holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/c/leftend.c && ./leftend 30000000000   # 3 minutes
```

## Pages

- [`explainer.html`](../../pages/holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/explainer.html)
- [`proof-status.html`](../../pages/holdouts/1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`](../1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/README.md): rename A→F, B→E, C→A, D→B, E→C, F→D and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->

## Do the runs of ones have a limit? (25 December 2026): no limit in sight

The inner runs of ones grow with the tape: 2,171 ones at step 10^7 and 3,758 at step 10^8.
Computed with `tools/c/run_growth.cpp`; details in [WALL_SCREEN.md](../WALL_SCREEN.md).
