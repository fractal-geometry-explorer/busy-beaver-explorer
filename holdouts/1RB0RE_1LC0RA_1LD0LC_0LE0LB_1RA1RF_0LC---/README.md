# 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a trusted computation, not a kernel proof. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 45361. **Halts** after 522,975,366,622,261,878,650,607,520,574,962,508,840,246 steps (outside GPU run, Rocq-checked checker). A bouncer that drives a counter of block pairs; a carry that reaches the tail stops it.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1LC | 0RA |
| C | 1LD | 0LC |
| D | 0LE | 0LB |
| E | 1RA | 1RF |
| F | 0LC | --- |

## Result: it halts (outside computation, 1 December 2026)

**It halts from blank tape after 522,975,366,622,261,878,650,607,520,574,962,508,840,246 steps** (about 5.23·10^41,
the halting step included), in bounce 283,650,751,296,585,167,871, in state F reading 1. Found by
[shok-ing/bb6](https://github.com/shok-ing/bb6/tree/main/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---) (commit `c2b0868`) with an exact GPU run from blank tape to the halt.

What it rests on:

- **Rocq, compiled here** (Rocq 9.1.1, 45 s, `Print Assumptions` closed for all five main theorems): the machine
  implements the counter below bounce by bounce, and `machine_halts_oracle` says that if every GPU record's claim
  about the low pairs holds (`ok_claim`), the extracted checker's halt is a halt of the machine at exactly the step it
  reports. The extracted checker was built here; on their length-30 test tape it gives 3,671,874,324 steps, and a
  simulator written here independently gives the same.
- **Trusted, not checked here**: the 671,838 GPU records (one per period of 4^24 or 4^25 bounces, Merkle root
  `dc3e83ad…`). They spot-checked 29 periods through the proved checker and re-ran about 1,900 records, the last
  1,836 with a different engine and base word. Re-running all of them is about 70 RTX 5090 hours.
- **Lean, here**: `lean/Anchor.lean` checks the starting configuration at bounce 348 (step 768,762) by
  `native_decide`; `lean/Stage.lean` states the pair rule and checks its period facts for depths up to 6.

## What it does

Write `a = 010`, `b = 011` (reading left to right; the earlier notes below used `c = 100`, `d = 101`, the same
blocks read from the other end). From bounce 346 on, every bounce starts with

    0^inf <E  b^w  P_0 P_1 ... P_(k-1)  (ab)^g  T_v  0^inf
              wall      counter         unused  tail

- The **wall** `b^w` grows by one block per bounce and sends a signal into the counter: `O0` when w is odd, `E` when
  it is even.
- The **counter** is a row of pairs `bb`, `ba`, `ab`, `aa` (`Q0..Q3`). Each pair updates and passes a signal on or
  stops it; the head turns back where it stops:

  | signal in | pair `xy` becomes | passes on |
  |---|---|---|
  | `O0` | unchanged | `O1` if y = a, `O0` if y = b |
  | `O1` | x flipped | if x was a: `O1` if y = a, `O0` if y = b; if x was b: nothing |
  | `E`  | if x = a, y flipped | if x = b: `E`; if x = a: `E` if y was a, nothing if y was b |

- The lowest k pairs return every 4^k bounces (checked here to k = 6, `Stage.lean`; proved for all k in their
  `Period.v`), and a row of `ab`/`aa` pairs passes 3^k signals up per period. So the counter takes one more pair
  each time the bounce count grows by about 4/3, from the unused `ab` pairs, while the **tail** `T_v` grows into
  them from the other side (about two pairs every nine signals that reach it).
- The unused pairs run out near bounce 1.1·10^20. At bounce 1.543·10^20 a carry runs up the whole counter into the
  tail (contact), leaving four pairs at the junction that are neither counter nor tail; at bounce 2.837·10^20 one of
  the later carries into that junction ends in F reading 1.

## How the proof works, and what transfers

1. *A macro model proved by finite tables*: each (signal, pair) crossing is a fixed window of cells, so "one bounce
   is one counter update" is a finite check plus an induction over the row (their `Counter.v`, `Sweep.v`).
2. *Skipping the low digits*: a signal word acts on one pair as an affine map on 3 bits whose fourth power is the
   identity, so the lowest B pairs are periodic with period 4^B and send up the same word every period. That word
   is computed once (3^24 signals) and only the pairs above it are simulated.
3. *A proved step-count formula* (26 per wall pair and per pair reached, plus 4 per change in the number of `a`
   blocks, minus 3), so the step count needs no cell-level run.
4. *Trust split*: the GPU is an oracle for the low pairs' per-period effect; everything else is done by a checker
   extracted from Rocq.

The same pattern (a bouncer feeding a digit-wise transducer counter whose low digits are periodic, with halting
decided where the counter's top meets something else) fits several open holdouts; see
[`../recent-proofs/techniques/pair-counter-skip.md`](../recent-proofs/techniques/pair-counter-skip.md). The
closest is this machine's partner **1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---**: the same table started in another
state, whose run is this run with `1010` inserted in the tail. shok-ing proved it halts too (1 December 2026), after
1,047,664,076,384,998,016,388,098,204,077,682,431,819,579 steps, by re-using this machine's counter and running only
what differs; the inserted word parts the tails at visit 101, so it halts in a later bounce (see its README).

## Earlier notes (8 November 2026)

Words `c = 100`, `d = 101`. Step 2·10^9:

    0 c^11883 d [A0] 1 d^5646 00 1 d 00 c^3 1 d 00 c 1 d^2 00 1 d 00 1 d 00 1 d^2 00 c 1 d ... (1 d 00)^n

**Proved** (`lean/Rules.lean`): fourteen shift rules; in particular going left C turns `(100)^n` into `(101)^n` and
D leaves it, A and E cross word pairs going right, B crosses the tail word. Only F1 halts; F is entered only from E1
(1RF): halts iff `E> 1 1`. CTL K = 3..6: halts remain; n-gram CPS 3..7 fails; no invariant mod 2..12; no halt in
10^9 steps here (and 4.37·10^15 with the region-memo accelerator).

## Pages

- [`pages/holdouts/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/explainer.html`](../../pages/holdouts/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/explainer.html)
- [`pages/holdouts/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/proof-status.html`](../../pages/holdouts/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/lean/check.sh
# the outside proof (Rocq 9): git clone https://github.com/shok-ing/bb6 && bash bb6/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/rocq/build.sh
gcc -O2 -o family holdouts/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/c/family.c && ./family 30 106 && ./family 30 108
```

Test tapes run here with `c/family.c` (steps before the halting transition; m = 106 is shok-ing's tail, larger m
inserts `0101`s). These short tapes reach contact before an inserted word can reach the tail's active end, so they do
not show that the partner's tail parts from this one at visit 101:

| L | m = 106 | m = 108 | m = 110 |
|---:|---:|---:|---:|
| 30 | 3,671,874,324 | 3,671,874,860 | 3,671,875,396 |
| 31 | 2,487,553,879 | 2,487,554,391 | 2,487,554,903 |
| 32 | 2,487,557,103 | 2,487,557,639 | 2,487,558,175 |

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---`](../1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
