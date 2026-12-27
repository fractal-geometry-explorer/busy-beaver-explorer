# 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 72232. One of the six-state holdouts whose halting from blank tape is open. Its pages are [`pages/holdouts/1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/explainer.html`](../../pages/holdouts/1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/explainer.html) and [`pages/holdouts/1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/proof-status.html`](../../pages/holdouts/1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/proof-status.html), built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LC |
| B | 1RC | 0LF |
| C | 0LD | 0RC |
| D | 1RA | 1LE |
| E | --- | 1LA |
| F | 0LC | 1LF |

Family: **One machine and its shadow, 3-cell binary counters (G12 family 3a)**.


## Decided upstream (3 December 2026): never halts

[busycoq pull request 135](https://github.com/ccz181078/busycoq/pull/135) (Alex Havrilla; merged 10 December 2026 into BB6 eb0feec as part of the shared `verify/SOC199.v`, theorem `TM135.nonhalt`, rebuilt here: Coq 8.20.1, 571 s, closed under the global context) proves `nonhalt : ~ halts tm c0`.
Compiled here on 8 December 2026 (Coq 8.20.1, BB6 69c20cb, 763 s, closed under the global context). The proof writes the tape, at the start of each sweep cycle (an 'era'), as a list of three fixed words (V, K and Q), checks by computation that an executable step function sends each such list to the next one exactly as the machine does, and proves for every list a checkable invariant (`good199B`) that the step function preserves and that keeps a next era defined. The run from blank tape reaches such a list after a short checked start, so the machine never halts. The same engine (about 28,000 lines) is used for all four machines Alex Havrilla submitted on 3 December (pull requests 132 to 135).

## What it does

`1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` (T) with its states renamed (A→D, B→A, C→B, D→C), so its run from blank tape is T's run from blank tape in state B (`lean/Family.lean`, `lean/Link.lean`). The mechanism (a hierarchy of binary counters with 3-cell digits) is described in T's folder; this run has the same structure with other contents.

## What is established

**Proved in Lean, kernel only:**

- **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (E0); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)
- **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)
- **M3 is T with its states renamed.** `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF` is `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` with the states renamed A→D, B→A, C→B, D→C (every transition, halts included), so its run from blank tape is the run of `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF` started in state B on blank tape: one 1 fewer at the left than T's own run after its first step. `m3_iff`. (`lean/Family.lean`)
- **T and M1 make the same run until a 0 sits within two cells left of A reading a 1.** The two machines differ only in the 1-transitions of A, B and E, which all write 1 and move left. The seven-state machine S = `1RB1LE_1RC---_1RD0LF_0LA0RD_---1LG_0LD1LF_---1LD` is the part they share (B split into B entered from A0 and E entered from A1). Every step S makes, both make on the same tape (`shadow`); in S, B entered from A0 always reads a 0, because A is entered only by D0 = 0LA (`star_good`); so S stops only where A has read a 1 and then meets a 0 one cell (S's E0) or two cells (S's G0) further left, and there exactly one of T and M1 halts and the other goes on with B0 = 1RC (`deviation`). Hence S halts iff T or M1 halts (`star_halts_iff`), and if neither halts they make the same run step for step (`same_run`). (`lean/Family.lean`, `lean/Link.lean`)

**Proved in Lean with `native_decide`:**

- **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)
- **T and M1 agree for the first 10^7 steps.** S runs 10^7 steps from blank tape without stopping (and 10,000 checked by the kernel), so by `shadow` the two machines have the same tape and head at each of those steps. (`star_runs_native`, `same_first_steps`, `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`/`lean/Link.lean`)

**Trusted computation (C/Python, not Lean):**

- **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 152 cells have been visited and 99 of them hold a 1. (`holdouts/triage.json`)
- **No halt in the first 10^11 steps.** `tools/c/tmrun.c` runs 100,000,000,000 steps without a halt; the head reached 189 cells on the left side and 174 on the right (record positions). (`tools/c/tmrun.c MACHINE 100000000000 records 1000000`)
- **T and M1 agree for the first 10^11 steps.** The C simulator runs S for 10^11 steps without a stop; with the Lean simulation theorem this means the two machines make the same run through 10^11 steps (which is why their record outputs were identical). (`tmrun 1RB1LE_1RC---_1RD0LF_0LA0RD_---1LG_0LD1LF_---1LD 100000000000` (7.5 minutes))

**Trusted computation (C/Python, not Lean), 5 December 2026:**

- **Epochs and stretches of its own.** The run has T's shape with other numbers. F reaches the left end over a run 1^n with n = 3k+1 growing by 3 per epoch, the epoch lengths double, and within a stretch the steps per count (epoch length / 2^k) are constant up to a vanishing term: about 31.48 (n = 22 to 40), 26.00 (n = 43 to 58), 50.377 (n = 43 to 73, after a partial reset of the left counter from n = 58 to n = 40 at step 27,121,137) and 30.875 (n = 76 to 88, from step 1.39·10^9). This is presumably the same race of two counters as in T (see T's README: the right counter is never reset, and a stretch changes when it fills first), not checked for this run. (`tmrun 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF 20000000000 at F L 100000`, T's `py/epochs.py`, `py/epochs_2e10.txt`)

**Open:**

- **Does it halt from blank tape?** Not known. It halts iff T started in state B halts (proved); the rules of T's higher counter levels are not known, so there is no argument either way.

## For later

Reduces to T started in state B: the same decoding work as for T, then rerun from this start.

## Reproduce

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF 100000000000 records 1000000
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`](../1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F; it is this table started in state D

<!-- end of related machines -->
