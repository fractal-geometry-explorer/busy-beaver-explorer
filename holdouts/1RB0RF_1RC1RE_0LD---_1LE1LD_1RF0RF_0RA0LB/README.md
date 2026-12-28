# 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB

A unary counter beside a chaotic region: the left half of the tape is one block of ones (length 3 mod 4, growing by multiples of 4), the right half is blocks of ones of odd length separated by single 0s, rewritten every round trip.

**It halts** (Lean theorem with `native_decide`, 25 December 2026). The halting step is 29,551,751,003,255,464,
about 2.96·10^16 (exact count by a program, not part of the proof).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1RC | 1RE |
| C | 0LD | --- |
| D | 1LE | 1LD |
| E | 1RF | 0RF |
| F | 0RA | 0LB |

## What it does

**The tape.** At a left turn: `0 1^n 0 1^a 0 1^b 0 …`, n = 3 mod 4 (n = 1,231 of a 2,299-cell tape at 2.9·10^6 steps),
a, b, … odd (148 blocks of 1, 52 of 3, 38 of 5, 16 of 7, … at that turn; one block 6 is the only even one). At a right
turn: `1^n 0 1^5 0 1^3 0^3 1^5 0 …`: blocks of ones separated by odd runs of 0s.

**The sweeps (proved, `lean/Rules.lean`).**

| rule | from | to | what it does |
|---|---|---|---|
| `f_ones` | `L 1 F> (1)^n R` | `L (1)^n 1 F> R` | Rightward: F crosses a block of ones (3 steps a cell). |
| `d_ones` | `L (1)^n D> 1 R` | `L D> 1 (1)^n R` | Leftward: D crosses a block of ones. |
| `f_01` | `L F> (01)^n R` | `L (00)^n F> R` | Rightward: F erases the ones of a run of 01. |
| `d_1110` | `L (1110)^n D> 1 R` | `L D> 1 (1101)^n R` | Leftward: D turns each 1110 into 1101. |
| `f_0111` | `L 0 F> (0111)^n R` | `L (1110)^n 0 F> R` | Rightward: F, a 0 behind it, turns each 0111 into 1110. |

**Emergent behaviour (observed).** n grows by 4, 8, 12 or 20 at some round trips and stays about half the tape; the
right region shows no frozen or translating part (its first blocks cycle through a few patterns, `1 1 7 1 1 7 1 1 5`,
`1 3 1 1 5 1 5 1 1`, `1 1 3 3 1 3 1 1 7`, the rest is irregular).

**Halting.** C1 halts; C is entered only from `B>0 1`. In 10^9 steps B reads a 0 29,488,351 times, never with a 1 on
its right (`c/prehalt.c`).

## Why it halts

**The left side only counts.** It is a block of ones that grows by two at every visit, and it sends the head back the same way each
time. So the right side receives one fixed word: the token `e` for ever. A token is one visit seen from the right side: `a` (the
head enters in A and leaves in D) or `e` (it enters in F, then once or twice more, and leaves in D).

**The right side is linear.** Cut it into pairs `10` (written 0), `11` (written 1) and single cells `0` (written D). A pair turns the
word it receives into the word it passes on, by a running parity. Read a word as a power series W over the field with two elements
(coefficient 1 for `a`):

| in front | word passed on |
|---|---|
| `10` | (1 + x W) / (1 + x) |
| `11` | W / (1 + x) |
| `0` (D), W = e^i a … | drop `e^i a`; the few cells behind the 0 are rewritten by a short direct run |

After any number of levels the word W' there satisfies x^d (1+x)^m W' = W + C for a polynomial C. Multiplying by a power of 1+x takes
one shift and one XOR per binary digit of the exponent, so the word 80 million levels deep comes out of a divide and conquer in
seconds.

**The halt.** The cells behind a D form one of 713 short words during the run. At level 81,776,887, counted from the start, the short
word is `DD111D1` (cells `0 0 11 11 11 0 11`) and the next token is `a`: A reads 0, B reads 0, C reads 1. That is C1, the halt.

**The proof.** `lean/Feed.lean` proves what a pair and the left side do, `lean/Series.lean` the algebra, `lean/Linear.lean` that the
calculation is sound, and `lean/Halts.lean` runs it on 2^27 letters: `halts : HaltsFromBlank`. The run uses `native_decide` and three
bit identities use `bv_decide`, so the theorem rests on Lean's compiler as well as on its kernel.

**The proof in Coq** (busycoq pull request 165, https://github.com/ccz181078/busycoq/pull/165, opened 28 December 2026, not merged):
`verify/M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.v`, 860 lines, `halt : halts tm c0`. The same algebra, on 2^26 letters, without the table
of short words, evaluated by Coq's kernel (`vm_compute`, about 4 minutes in Coq 8.20.1). It assumes the primitive 63-bit integers and functional
extensionality. `TM42.eqv` in busycoq's `Eqv_Misc.v` then gives the halt of `1RB1RD_0LC---_1LD1LC_1RE0RE_0RF0LA_1RA0RE`.

**The halting step** is number 29,551,751,003,255,464 (the halting transition included). By then the right side has received 62,552,698
complete tokens and the head reads the fatal 1 at 111,118,365 cells right of the start. The count uses an identity: the steps a pair spends on t tokens are
8t + (number of `a` passed on) - (number of `a` received), plus 2 if it went from `10` to `11`, minus 2 if back. The numbers of `a` cancel
from one level to the next, so only the number of tokens at each level is needed, and `c/steps.cpp` finds those by walking back from the
halt. The same count for earlier moments agrees with the raw machine at all 195 moments up to step 1,584,169 (`py/steps.py`) and at steps
108,594,635, 988,827,155 and 3,930,989,647.

**What it was not.** Under other words of `a` and `e` the same right side can halt early: a word of 48 tokens does it in 4,801 steps. When
the tokens are drawn at random, a halt comes after about 2·10^7 levels on average (16 halts in 3.4·10^8 simulated levels), so a halt here is what one expects.

## For later

A Coq proof without axioms: replace functional extensionality by letter-by-letter equality, and the 63-bit integers by an ordinary data type.

## Files

| path | what it is |
|---|---|
| `lean/Rules.lean` | the sweep rules, generated by `py/rules.py` (kernel-checked) |
| `lean/Feed.lean`, `lean/Series.lean`, `lean/Linear.lean`, `lean/Halts.lean` | the halt (`lean/check_halt.sh`, about a minute) |
| `c/linear.cpp` | the same calculation in C++ (2 seconds) |
| `c/steps.cpp`, `py/steps.py` | the exact halting step, and its test against the raw machine |
| `py/rules.py` | writes `lean/Rules.lean` with `tools/py/bbtools/symtm.py` |
| `py/observe.py` | the observations above: turn tapes, block lists, shifted comparisons, head path, pre-halt counts |
| `c/prehalt.c` | entries into the halting state over 10^9 steps |

## Status

Halts: `halts`, `lean/Halts.lean`; also `halt` in busycoq pull request 165 (Coq, not merged). Earlier bounds: Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`; `lean/Rules.lean`: the sweep rules, kernel only. C (`tools/c/triage.c`): no halt in 1,000,000,000 steps.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.5; right: sqrt,
exponent 0.501). After 1,000,000,000 steps: 43,516 cells visited (16,876 left of the
start, 14,974 right), 38,421 ones.

- left, step 984,072,719: `D>0 1^22800 0 1^5 0 1^3 0 1^7 0 1 0 1 0 1^7 0 1 0 1^5 0 1 0 1^11 0 1^3 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1^9 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1^17 0 1 0 1^3 0 1 0 1^3 0 1 0 1^5 0 1 0 1 0 1^7 0 1^7 0 1^7 0 1^21 0 1^3 0 1^3 0 1^3 0 1^5 0 1 0 1^3 0 1^3 0 1 0 1^5 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1`
- left, step 999,714,555: `D>0 1^22992 0 1^5 0 1^3 0 1^7 0 1 0 1 0 1^7 0 1 0 1^5 0 1 0 1^11 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1^3 0 1^7 0 1^3 0 1^3 0 1^5 0 1^7 0 1^3 0 1 0 1 0 1^3 0 1^5 0 1^9 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1^5 0 1 0 1 0 1^7 0 1^11 0 1 0 1 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1^3 0 1^7 0 1^`
- right, step 976,656,073: `1^22800 0 1^5 0 1^3 0^3 1^5 0 1^3 0^3 1^5 0^3 1^5 0^5 1^9 0^7 1^3 0^3 1^5 0 1^3 0 1^3 0^7 1^3 0 1^3 0 1^3 0 1^5 0^3 1^15 0^3 1^3 0^3 1^3 0^3 1^5 0 1^3 0 1^7 0 1^7 0 1^7 0^9 1^13 0 1^3 0 1^7 0^3 1^5 0^13 1^3 0^3 1^13 0 1^3 0^3 1^5 0 1^3 0^3 1^5 0 1^3 0^3 1^5 0^3 1^3 0 1^3 0 1^3 0 1^3 0 1^5 0^3 1^9 0 `
- right, step 992,324,112: `1^22876 0 1^3 0^3 1^5 0^3 1^5 0^5 1^5 0 1^5 0 1^3 0^3 1^7 0 1^5 0^5 1^5 0^5 1^7 0^3 1^3 0 1^3 0^3 1^5 0 1^3 0 1^3 0 1^7 0 1^9 0^3 1^3 0 1^3 0 1^3 0^9 1^3 0^3 1^9 0 1^13 0 1^3 0 1^3 0 1^3 0^5 1^7 0^9 1^5 0^9 1^5 0^3 1^3 0 1^3 0^7 1^3 0^5 1^5 0 1^7 0 1^3 0 1^7 0^5 1^5 0^5 1^3 0^3 1^3 0 1^5 0 1^9 0 1^3`

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 16, history 1 up to width 15, history 2 up to width 15, history 3 up to width 15, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Closed-set attempts with explicit automata (December 2026, before the halt was found)

Details: [`holdouts/recent-proofs/followup/fuzzscreen.md`](../recent-proofs/followup/fuzzscreen.md), fourth to sixth follow-ups.

- **Facts measured on the run.**
  - Right of the head the tape is in *R-form*: single 0s between odd runs of 1s.
  - Left of the head it is in *L-form*: odd runs of 0s and odd runs of 1s of length 3 or more, after the big block.
  - At every visit to the left end, the whole tape is the block, then R-form, then a short right-end tail.
  - About 1 sweep in 100 reaches the right end.
  - Over 10^9 steps, F never has `000` inside the tape to its right. Every `00` right of F lies within 21 cells of the right end. A halt needs `F> 0001`.
- **The tools.**
  - `tools/c/dfa_ctl.cpp` is a closed-set search over explicit side automata, and writes a certificate if the set closes.
  - `py/sidelangs.py` builds the automata: exact run counters, the minimum block length, and a coupled length counter. Optionally it also adds the measured end-zone words from `data/` and per-tail caps.
  - `c/` holds the collectors and `c/ctl_observe.cpp`.
- **Why it does not close.**
  - The bulk is handled.
  - What fails is the right end. Just before a sweep reaches the tail, F erases a stretch of `(01)^n`. That stretch is unbounded: it reaches 17 in the run and is still growing. Erasing it lets the abstraction build tails that the real run has not shown, such as an extra 0 in front of a known tail.
  - A list of measured tails is therefore not enough. Caps on the stretch in front of each tail are not either: the abstraction pumps it past them.
- **What would be needed:** a regular description of all right-end tails together with the single-1 stretches in front of them, or a direct proof that a right-end visit never makes `000`.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 0 right, 1 two right.

## Pages

- [`pages/holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/explainer.html`](../../pages/holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/explainer.html)
- [`pages/holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/proof-status.html`](../../pages/holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/lean/check.sh
holdouts/1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/lean/check_halt.sh      # the halt; about a minute
```
