# 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

Nobody knows whether this six-state, two-symbol Turing machine halts when started on a blank tape: it is one of the holdouts left open by the bbchallenge project. It has a twin that behaves the same way step for step, up to a fixed delay. This page lists what is established, sorted by what each result rests on; the macro structure is not yet found.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1RC | 0RF |
| C | 0RD | 0LC |
| D | 1LE | 1RA |
| E | 1LC | --- |
| F | 0LD | 0RE |

**Verdict.** **The question is open, and the machine is not yet understood.** It halts only when E reads a 1, which never happened in 2·10^10 steps. Its twin (3a `..._0LD0RE`, 3b `..._1RB0RE`) does the same thing whenever F reads a 0 with a 1 on its left (Lean), and that is the only way F has read a 0 in every run, so the two machines very probably halt or run forever together.


## Decided upstream (12 December 2026): never halts

[busycoq pull request 152](https://github.com/ccz181078/busycoq/pull/152) (FireflySentinel; upstream on 12 December 2026 as BB6 00d1ef0 `verify/Long56.v`, theorem `TM1.nonhalt`; rebuilt here: Coq 8.20.1, 36 s, closed under the global context) proves `nonhalt : ~ halts tm c0`.
Compiled here on 12 December 2026 (Coq 8.20.1, BB6 b1156ea, 19 s, closed under the global context, coqchk OK). The proof studies 'visits': the head enters a half-tape at its first cell and leaves one cell beyond it, having replaced the half-tape by another. Seven local rules reduce visits to longer half-tapes to visits to shorter ones. Written with the 4-cell letters D = 1100, o = 0110 and i = 0010, a visit acts as a binary increment on words over o and i, and a visit to D x is D followed by two visits to x. Each epoch of the run then becomes an explicit map on words, driven by an integer counter; the proof checks by computation that the first words keep the counter in a safe range, and proves an invariant on words (a fixed prefix and suffix with a linear balance condition) that the map preserves and that implies safety for all later epochs. All four machines FireflySentinel submitted on 11 December (pull requests 152 to 155) use this same method.


DeepMind's cryptids also proves it in Lean (pull request 105, merged 12 December 2026 as main d2b8e4c: `BusyBeaver/BB6/NonHalt/M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.lean`, theorem `is_not_halt`), a second, independent formal proof. Compiled here on 24 December 2026 with Lean 4.35.0-rc4 at their main b4d84c3: `is_not_halt` rests only on `propext`, `Classical.choice` and `Quot.sound`, and the transition table is this machine's.

## What it does

Twin of 3b `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`; they differ only in F0 (3a: 0LD, 3b: 1RB). From `L 1 F>0 R` both
reach `L 1 1 B> R` (3a in three steps through D1 = 1RA and A0 = 1RB, 3b in one; proved in Lean), so as long as F
reads a 0 only after a 1 (true in every run so far) they make the same run, 3a two steps slower per F0.

The machine halts only when E reads a 1; E has only read 0s. The tape is made of the words `1^2 0^2`, `1^2 0^3`,
`1^2 0`, `1 0^3`. The right end grows in bursts where each new cell costs about 4 times the previous one; the head
revisits the left end in groups of three at irregular times (3a: 606; 10,065; 231,515; 1,173,873; 301,884,839).
The macro structure has not been found. The family's scripts are in `holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/`.

## What is established

**Proved in Lean, kernel only:**

- **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (E1); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)
- **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)
- **The twins agree on F0 after a 1.** From `L 1 F>0 R` both machines reach `L 1 1 B> R` (3a in three steps through D and A, 3b in one): `f0_after_1`. All other transitions of the two machines are the same, so a run in which F reads a 0 only after a 1 is the same run in both machines, 3a taking two extra steps per F0. (`lean/Rules.lean`, `holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/py/gen_rules.py`)
- **Shift rules.** Five shift rules for all n and any surrounding tape, e.g. B crosses `(1100)^n` leaving `(0011)^n`, D crosses `(11000)^n` leaving `(11110)^n`. (`lean/Rules.lean`)

**Proved in Lean with `native_decide`:**

- **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)

**Trusted computation (C/Python, not Lean):**

- **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 324 cells have been visited and 193 of them hold a 1. (`holdouts/triage.json`)
- **No halt in the first 2·10^10 steps.** Direct simulation with `tools/c/tmrun.c`. (`tmrun 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE 20000000000`)
- **F reads a 0 only after a 1.** In the first 10^9 steps of both machines every F0 has a 1 on its left, and every time B reads a 1 the next cell is a 1 too (so F, entered from B, reads a 1). E always reads a 0. Not proved for the whole run: it would need an invariant of the tape (a CTL proof). (`holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/c/ctx.c`)

**Heuristic:**

- **Growth shape: exp/fixed.** Left of the start, the visited part of the tape stopped growing in the second half of the run (bounded so far, or growing so slowly that no record fell in the last half). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.072). (`tools/py/bbtools/triage.py`)
- **Growth.** The right end grows in bursts in which each new cell costs about four times as long as the one before (3a: cells 296 to 320 between steps 3.1·10^8 and 9.2·10^8); the head comes back to the left end in groups of three visits at irregular times (3a: 606; 10,065; 231,515; 1,173,873; 301,884,839). The tape is made of the words `1^2 0^2`, `1^2 0^3`, `1^2 0`, `1 0^3`.

**Open:**

- **Does it halt from blank tape?** Not known. No macro description of the run is known yet.

## One visit function, shared by four machines (14 November 2026)

A *visit* of B at cell q is the run from the head arriving at q in state B until it first reaches q-1. On
the tape it is a function V of the half tape from q on, and in the run from blank tape it only ever uses seven window
rules (found by `zvis`, which derives them by local simulation and checks the tape against direct simulation):

    V(0 1 S)     = 0 0 S                  V(0 0 0 S)       = 0 1 1 S
    V(0 0 1 0 S) = 0 1 1 0 V(S)           V(0 0 1 1 0 S)   = 0 1 1 0 0 V(S)       V(0 0 1 1 1 0 0 S) = 0 1 1 0 1 1 0 V(S)
    V(1 1 0 0 S) = 1 1 0 0 V(V(S))        V(1 1 0 1 1 0 0 0 1 1 0 S) = 1 1 0 0 1 1 0 0 0 1 1 S

The same seven rules, for the same windows, come out for 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE, 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE and 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA
(mirrored for the two machines starting `1RB---_0LC0RB`). The two pairs differ only in what happens between visits at
the end of the tape. `1100` is a *doubler* (a visit that crosses it becomes two), as `1010` is for
[1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF](../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md); the tape is runs of `1100` separated by `0110` and a few other words, with a prefix that
settles and an irregular tail.

**Words (second pass).** Cut into 4-cell words, the tape is almost only `1100`, `0110` and `0010` (at top visit 150 of 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE: 16,683, 12,379 and 4,303 of 33,394 words; about 30 words are others).
On these the seven rules are the same counter as for [1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF](../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md): `V(0110 W) = 0010 W`,
`V(0010 W) = 0110 V(W)`, `V(1100 W) = 1100 V(V(W))`: digits 0 and 1 and a doubler. The other rules are the
misaligned cases, the defects of that machine. A run-compressed tape would not help the simulation: only a fifth of the
cells are in runs of four or more equal words (the longest run is 15 words); the digits are irregular.

Run: `zvis 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE B1C - run 0 1200` reaches top visit 201 in 20 minutes with no halt; the tape is then 1,590,358 cells
long and the visit counts reach 77,778 bits. The tape grows by about 5% per top visit, so this engine cannot go much
further; a tape kept as runs would be needed. Not decoded: the rule for one top visit, and which windows would halt.

## The run is one map (8 December 2026)

A visit of B on a half tape `S` runs until the head first steps left of `S`'s first cell; it ends in state C with a
half tape `V(S)`. `lean/Visit.lean` (written by `holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/py/genvis.py`)
proves in the kernel, for every half tape behind the window and every tape on the left:

    V(01 S) = 00 S            V(000 S) = 011 S            V(0010 S) = 0110 V(S)        V(1100 S) = 1100 V(V(S))
    V(00110 S) = 01100 V(S)   V(0011100 S) = 0110110 V(S) V(11011000110 S) = 11001100011 S

and the outer loop: with `111` and blank tape on the left, a visit of `S` is followed by a visit of `0 V(S)` one cell
further left, with `111` and blank tape on the left again; the first one starts on `11` (step 14 in 3b, 16 in 3a).
So the whole run is the orbit of `S ↦ 0 V(S)` from `11`, and `nonhalt_of_visits` says the machine never halts if
every visit on that orbit ends. The rules and the loop are the same for both twins, step counts aside.

On word tapes (`0110`, `0010`, `1100`, then blank) the rules are a closed calculus, a binary counter in which `1100`
doubles what lies beyond it: `V(0110 W) = 0010 W`, `V(0010 W) = 0110 V(W)`, `V(1100 W) = 1100 V(V(W))`,
`V(blank) = 0110 blank` (`py/visit_lang.py` checks it against both machines and checks an 11-state automaton of word
tapes closed under the seven rules). The top tapes are `(00110)^k X`, the map passes through the prefix
(`V(00110 S) = 01100 V(S)`), and X cycles through four stages. In 3·10^6 steps 99.7% of all visit tapes are word tapes
and the rest carry at most two short defects. What is open is the defect region next to the prefix: a SAT search for
a closed automaton (read from the head, up to 21 states) covering the top orbit with only these seven windows found
none. Scripts and notes: `/mnt/project-files/g12-family3/twin/`.

## Reproduce

From the repository root:

```
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/lean/check.sh
python3 holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/py/gen_rules.py 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE H162010 | diff - holdouts/1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/lean/Rules.lean
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE 20000000000
```

## For later

More than a day's work remains: identify the configurations at the left-end visits and the map between them (the
irregular return times suggest a Collatz-like map), and prove the invariant "F reads a 0 only after a 1" (e.g. with a
CTL certificate) to make 3a ⇔ 3b a theorem.

Round 3 (not a result): the twin invariant was tried as a window CTL of the seven-state machine
`1RB1RF_1RC0RG_0RD0LC_1LE1RA_1LC---_1RB0RE_---0RE` (3b with F split into "F entered from B1", which halts on 0).
`bbtools.ctl` finds closed sets for K ≤ 7 but all of them allow that halt, and for K = 8, 9, 10 the search does not
close within its round limit. The bad event needs `B> 1 0`, i.e. a factor `1 0 1 0` met by the right-moving states;
in 3·10^8 steps the tape right of the head is made of `1 0^2`, `1 0^3`, `1^2 0^2`, `1^2 0^3` (no `1 0 1` factor)
except next to the head, so a hand-made CTL whose right automaton is that word language plus a few cells near the
head is the next thing to try.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`](../1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/README.md): rename A→D, B→E, C→B, D→C, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`](../1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE/README.md): 9,444,317 configurations, the last at step 9,999,998 here and step 9,444,316 there

<!-- end of related machines -->
