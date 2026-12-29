# 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA

bbchallenge id 49956, a BB(6) holdout (group G06). **It never halts (Lean, 25 December
2026).** Family: sweeping transducer on a block word, with a wall at the far end and a doubling chain at the near end.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 0RC |
| C | 0LD | 1LC |
| D | 1RE | 1LB |
| E | 1RF | --- |
| F | 1LE | 1RA |

## It never halts (Lean, 25 December 2026)

Theorem `never_halts` in `lean/Never.lean`; `native_decide` for one finite check, the rest by the kernel.

Take the tape each time the head is in C at the left end of the written cells. Every second cell is 1 and the
others spell a word over 0 and 1, read here from the far end of the tape towards the head. Write `ps(b, w)` for the
running parities of w, started with b, with the last one written twice.

* Crossing (`cross_word`), for a word that ends in 0: `w -> 1 1 ps(1, w)`.
* Round (`round_word`), for a word that ends in 1: `U 1 0^(2k+1) 1 N -> U 0^(2k+3) ps(0, N)`, where N has no odd run
  of 0s between two 1s. Several rounds with N = 1 are taken together (`drain_word`).
* The far end of the word is a wall `(110)^n`. The machine halts only if a round finds no odd run of 0s, and the wall
  has one in each block.

`Cert.lean` proves: if an automaton passes a finite check (the rules lead from accepted words to accepted words, and
each accepted word starts with a block of the wall), the machine runs for ever from every accepted word. `WallData.lean`
holds an automaton of 156,979 states that passes; it accepts the word of the run at step 22,047.

The same table started in state F, in a mirror, is the holdout `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`; the automaton also accepts its
word at step 10,804, so that machine never halts either (`never_halts'`).

### How the automaton was found (`cert/run.sh`, a minute and a half)

Every word behind ten blocks of wall is allowed. From these the search follows all the words that can be left with
fewer blocks, as exact regular sets, one crossing after the other. Three things keep it small:

* words already seen are taken out, and so are the words that are back behind ten blocks within three crossings
  (computed backwards beforehand, `back.cpp`);
* a set of more than 10,000 states is replaced by a larger, simpler one (`rgram` in `reg.hpp`), but only if no word of
  a long test list that needs too many crossings to come back gets in;
* the sets are kept apart by the number of blocks lost.

After 16 crossings nothing is left; at most eight of the ten blocks were lost. The test list is random, so another run
can end with another automaton. None of this has to be trusted, because Lean checks the result.

**A second proof, checked by the kernel alone (28 December 2026).** [cryptids pull request 124](https://github.com/google-deepmind/cryptids/pull/124), by Alex Gu, open, proves in Lean that this machine and its twin never halt,
also with a closed set of words, but with two automata of 10,254 and 20,176 states and `decide +kernel` in place of `native_decide`. At commit `4684fec7` it builds here with
Lean 4.35.0-rc4 in 3 minutes: axioms `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` accepts the two machine files and the shared ones; both tables are ours. The same author's
Coq version, [busycoq pull request 170](https://github.com/ccz181078/busycoq/pull/170) (open), also compiles here (29 December, Coq 8.20.1, under 2 minutes, no axioms, `coqchk` accepts it).

## What it does

The head sweeps the whole tape; at each end the tape is a word over `1` and `a = 10`, which every sweep rewrites
(early on: `1^6 a 1^10 a 1^7`, `1^8 a^6 1^11`, `1^2 a^4 1^12 a^5`, ...). Between the sweeps there are long stretches
spent at the left end, after which one block of ones fills much of the tape (`1^102` at step 11,869, `1^1730` at
3,472,160, `1^49142` at 2,820,772,373).

### The left end: transfer and doubling chain (proved)

Write G for the left end `0^inf 1 1 1 0 1 0 1 1 0` with the head in C on a 0.

* **Transfer** (`transfer`, `lean/Rules.lean`): `G (10)^(2j+1) 1^3 R -> G (10)^(2j+3) 1 R` in 28j+64 steps, for
  every j and every tape R. Two ones become two more copies of `10` and the tape grows by two cells on the left.
  n transfers cost n(28j+14n+50) steps (`transfer_n`, `cost_eq`, `lean/Transfer.lean`): a block of m ones is
  emptied in about 3.5 m^2 steps, which is nearly all of the running time.
* **Doubling** (`double7`, `chain7`): `G 10 1^x (10)^3 1^5 0 1^7 0 R -> G 10 1^(2x+12) (10)^3 1^5 0 R` for even
  x >= 2. The item `1^7 0` is used up; c items in a row give c doublings, 2^c (x+12) - 12 ones (`chain`, `dbl_eq`).

Observed chains (ones in the block, counting the first one of the following `(10)^3`): 181, 373, 757, 1525, 3061,
6133, 12277, 24565 (steps 4.9e6 to 2.8e9); later 3061, ..., 786429 (ending at step 2.9e12) and 3061, ..., 786421
(5.8e12).

### Not decoded

How many items `1^7 0` stand after the block is decided by the sweeps over the rest of the word (`1^3 0`, `1^5 0`,
`1^7 0`, `a^k`, ... in changing periodic patterns). They act like a fixed transducer applied at each pass; its
rules have not been extracted. The machine halts only from the head in D on a 0 followed by `1` or by `0 0`.

## Status

Decided: it never halts (above). Also proved in Lean: the transfer and the doubling chain, for all parameters. Trusted: no halt to 7.3e12 steps
(`c/transfer.c`, which applies the transfer in closed form; checked against the plain machine by
`py/check_transfer.py`). Others report simulations to 2.4e14 steps. Trusted, 4 December 2026: `tools/c/rleaccel.cpp`
(4b, 20 minutes) reaches 192,033,068,474,630 steps with no halt (7,232,200,000 macro steps, 258 proved cycle rules,
442 jumps, tape 17,787,144 cells). DeepMind's stack reduction (modes A, B, C, E, one block per step) has no era
rules; the doubling chain above is the only closed-form era known.

## For later

* Extract the transducer of one sweep (left to right in F/A, right to left in C/D/B) as symtm rules on the items
  `1^(2i+1) 0` and `a^k`, and find how a run of items `1^7 0` is produced. The length of each chain, hence the
  giant blocks, would follow.
* `c/transfer.c` still steps through the sweeps cell by cell (5e6 cells wide at 7e12 steps); a run-length tape
  with the sweep transducer would go much further.

## Pages

- [`pages/holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/explainer.html`](../../pages/holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/explainer.html)
- [`pages/holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/proof-status.html`](../../pages/holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/lean/check.sh
gcc -O2 -o sweeps holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/c/sweeps.c && ./sweeps 3000000000 1000
gcc -O2 -o transfer holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/c/transfer.c && ./transfer 10000000000000 150 1000
python3 holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/py/check_transfer.py
holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/cert/run.sh      # finds the automaton again
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`](../1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/README.md): rename A→C, B→D, C→E, D→F, E→B, F→A and exchange left and right; it is this table started in state F, in a mirror

<!-- end of related machines -->

## A halt needs the regular stretch to run out (25 December 2026)

`lean/Shield.lean` and `lean/ShieldProof.lean` (`native_decide`), found by the screen in [WALL_SCREEN.md](../WALL_SCREEN.md): `halts_needs_short_end`. If the
machine halts from blank tape, then at some step from 1,000,000 on

- the head is at most 24 cells from the blank tape on the right;
- none of the listed regular stretches of 24 cells (period 6) lies between;
- the situation is none of 60 listed turns. In each of these, 22 cells of period 6 lie on the left of the head, at most 1 cells away.

The proof is a closed set of 2,655 situations, 92 of them exits. It is written by

    python3 tools/py/shield_exit.py 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA R 6 6 4 24 16 40 1e6 4e6 holdouts/1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/lean

A separate direct count (`c/shield_count.cpp` in the folder of `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`, with left and right exchanged) finds 7,560 situations near that end without
a block from step 10^6 to 1.5·10^10, all of them listed turns. So the run has not come to an exit. The machine stays open.
The same table started in another state is `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` (left and right exchanged), which has the same kind of theorem for its own run.
Whether the stretch can run out is open.
