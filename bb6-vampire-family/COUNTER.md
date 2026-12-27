# The context as a counter with borrows, and why it does not shorten the halting run

Written 21 December 2026 for item 23 route (a) of the 21 December brainstorm: "decode the context rewrite as a counter
with carries so the halting pass can be computed symbolically, without the 35 to 90 GB `vstream` state".

**Result: the decode works, the shortcut does not.** The context is a small stack of digits that each pass counts down
by 2 or 3, with borrows and two halting underflows. But which of the two it does is the bit b = q mod 2 of the huge
block length n, and that bit behaves like a fair coin, independent of the counter. So the halting pass is still a
question about the parity sequence of a 3n/2 map, and computing it still needs the n-sized state. The counter is never
more than 12 cells and was never the memory problem.

## The decode (`py/counter.py`)

Write a context `1 0^x1 1 0^x2 1 … 1 0^xr 1` as the stack (x1, …, xr) of the zero gaps between its 1s, dropping the
last gap (always 0). So `1` = (), `11` = (0), `10001` = (3), `1011` = (1, 0), `1111011` = (0, 0, 0, 1, 0). The top of
the stack is the end next to the head, and it has one of two shapes:

- **A(P, x)** = P + (x): the context ends in `1 0^x 1`.
- **B(P, x)** = P + (x, 0): the context ends in `1 0^x 1 1`.

The generic rewrites (a is the offset: the next E-event has n' = m + a, with m from the E-pass):

| from | b | to | a | in words |
|---|---|---|---|---|
| A(P, x), x ≥ 2 | 0 | B(P, x − 2) | 5 | take 2 from the top digit, push a 0 |
| A(P, x), x ≥ 3 | 1 | A(P, x − 3) | 8 | take 3 |
| B(P, x), x ≥ 2 | 0 | A(P, x − 2) | 5 | take 2, pop the 0 |
| B(P, x), x ≥ 2 | 1 | A(P + (x − 2), 3) | 2 | take 2, push a 3 |

When the top digit is too small for its rule (0 or 1, or 2 with b = 1 in shape A), the rewrite reaches into the
digits below: a borrow. Borrows that reach deeper move more cells into the block (a = 11, 14, 17), and long runs of
small digits can collapse at once (for example (0, 1, 0, 1, 0, 1, 0) with b = 0 goes to the empty stack). The two
halting entries are borrows that run out of stack: (0, 0, 0, 0) = `11111` and (0, 0, 0, 1, 0) = `1111011`, both with
b = 1. The rewrite does not read F0, so all three variants share this counter.

**Checked by computation, not proved:** `python3 py/counter.py check` tests the four generic rules against direct
simulation of the rewrite (`family.rule`) on 312 cases (8 prefixes, top digits 2 to 11): no mismatch.
`python3 py/counter.py borrows` lists the 148 borrowing rewrites among the 163 stacks reachable from `1` with at most
13 cells; every other rewrite there is generic. The borrow law itself is listed, not reduced to a formula. (The 99
table entries the orbits use are proved in Lean, `Core.tbl_sound`, as before.)

## Why it does not remove the big state

The counter only decides *what to do with* the bit b; it does not produce b. b = q mod 2, where q is about n/2, so b
is bit 1 of the block length (up to a fixed shift by parity), and n multiplies by about 3/2 each pass.

- **b looks like a fair coin, independent of the counter.** Along the first 100,000 passes of orbit O2
  (`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---`), the mean of b is 0.5001, consecutive bits agree 0.4994 of the time,
  and P(b = 1) is between 0.486 and 0.517 in each of the ten most visited contexts (`python3 py/counter.py bits 100000`,
  4 s). So the context carries no information about the next bit.
- **The fair-coin model already predicts the halting times.** The README's Markov model of the counter driven by fair
  bits halts at about 8.9·10^-13 per pass, so a typical first halt near 10^12 passes. The four reported halts are at
  7.3·10^11 to 1.96·10^12 passes. Nothing in the counter makes the halt come early or at a computable time; it comes
  when the coin flips happen to drain the stack four digits deep.
- **So the halting pass needs the actual bits.** b at pass k depends on n_0 mod 2^(k+2) through the whole orbit
  (2^k n_k = 3^k n_0 + B_k). Getting bit 1 of n_k for k near 10^12 is the parity-vector problem of a Collatz-type map;
  no method is known that avoids carrying a number of order k bits. The best exact method we have is still
  `vstream.c`'s: keep X_j = n_j mod 2^(K − j + 1), at most about 0.37 K bits. That is 34 GB for O1 and O2 and about
  90 GB for O3 and O4, and the counter contributes nothing to it.
- **Checkpoints do not shrink either.** n_j exact is 0.585 j bits and X_j is K − j bits; only the first and last few
  percent of the run have a state under the project folder's limits, so a mid-run state can't be saved durably.

## What this leaves

- On this kind of machine (4 cores, 15 GB memory, about 60 GB local disk): O1 fits on local disk (34 GB peak) but
  needs about 4 days of uninterrupted uptime, because its mid-run state can't be checkpointed to the shared folder.
  O3 and O4 (about 90 GB) do not fit.
- The counter is still useful for explaining the machines: the halt is a fair-coin random walk of a 4-deep borrow
  counter, which is why the four orbits halt after about 10^12 passes rather than never.
