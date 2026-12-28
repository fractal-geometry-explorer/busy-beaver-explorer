# 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a Lean proof that uses native_decide. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 29825. A six-state holdout of group G05 (growth class fixed/sqrt). **It halts** (Lean with `native_decide`, 28 December 2026). It is
[1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF](../1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/README.md) (bbchallenge
id 147837) in a mirror, started one step later, and its run is that machine's run with one extra 1 at the far wall;
the analysis is in that machine's folder.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0RA |
| C | 0LD | 0LC |
| D | 1RD | 1RE |
| E | 1LF | 0LE |
| F | --- | 0LB |

## It halts (28 December 2026)

`halts : HaltsFromBlank`, Lean with `native_decide`. The head returns to the blank end of the tape N times, where N has 18,559 digits (`lean/halt/returns.txt`), and the next pass halts.

- The evaluator, its fourteen rules and the bridge to this machine: `tools/lean/TM/Return*.lean`, `lean/Returns.lean` (kernel).
- The run, in 16 parts: `lean/halt/run.sh DIR`. `states.sh` writes the word on the tape after 10^e returns for 15 values of e (not trusted, up to 340 MB each), `parts.sh` proves each part with `native_decide`, `chain.py` puts them together. The check took 20.5 hours of one core (times and axioms: `checked.txt`); in that run the words 7 to 15 came from `c/returns.cpp`, which writes the same files.
- The same halt in C++: `c/returns.cpp`.

It is the recursion of busycoq's `Return436.v`, which proves the halt of `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`, the same table started in another state. That halt comes after a count of 380 digits; the two runs part at return 1,995,189,120.

## The same table as 1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF

Swap left and right and rename the states (this machine's A, B, C, D, E, F are the other machine's F, A, B, C, D, E):
the tables become identical. Only the start state differs: this machine starts in the other's state F. Its first
step (`A0 -> 1RB`, the other's `F0 -> 1LA` in the mirror) writes a 1 and enters the other's state A, so from step 1
on it runs the other machine from a tape holding one extra 1 next to the head.

That 1 rides along: `c/twin.c` runs the other machine from blank tape and from the tape with the extra 1, side by
side. At each of the 32,539 left-end records of the first 10^9 steps (the other machine's growing side is the left)
the two tapes agree except for one extra 1 at the end of the wall at the far end, and the step counts differ by 56
(constant since step 4,194,242, the last time the head reached the wall); with this machine's first step, 57. The
generated first look below agrees: its records come 57 steps after the other machine's, with one more 1 and one
more cell.

So everything said there holds here in the mirror: a sea of `1010` with a dozen particles pushed by a 2-bit gadget
like a counter with carries; a halt needs an **E-run** (E erasing 1s leftwards; Lean, kernel,
`halt_needs_erun` in `lean/Halt.lean`, the mirror of the other's `halt_needs_drun`), and E-runs have only happened
when a rare trip reached the wall. The two machines can only behave differently on such a trip, where this
machine's last wall block is one 1 longer.

## One question under one condition (9 December 2026)

**Lean, kernel** (`lean/Insert_1RB0RA1LC0RA0.lean` in
[the other machine's folder](../1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/README.md#one-question-under-one-condition-9-december-2026)):
`halt_together`, if `GoodPair` holds, this machine halts from blank tape if and only if
`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` does. `GoodPair` says that the extra 1 can be followed through the
other machine's run (crossed by the head in the state it entered, or slid along a block of 1s) forever;
`tools/c/inscheck.c` checks it for the first 10^11 steps. It is not a local fact: the extra 1 meets last blocks of 2
and 1 cells at steps 46,929 to 46,939 and 2,160,641 to 2,160,651, where only the cells of the wall left of the block
make the runs rejoin, and an adversary at the right end reaches halting visits. So the pair is one question under
one condition, and the condition is about the same rare wall trips as the halting question.

## The Return436 route, and GoodPair fails (19 December 2026)

busycoq's `verify/Return436.v` (BB6 ce302d9, from PR 159 by wildfire032) proves that
`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` halts after 4·cycles+3 returns (cycles has 379 digits) with an
evaluator on compressed words. This machine fits the same evaluator without GoodPair:

- **Same seed plus one 1.** From this machine's start (the other machine started in F), the run reaches the other
  machine's seed word with one more 1 at the right end, `... Dn 0 (W1 (W1 (W1 Nil))))` instead of
  `... (W1 (W1 Nil))`, after the same 10 returns. All of Return436.v's reductions hold for any word, so its `solve`
  works on this seed unchanged. The Coq wrapper compiles (renaming plus mirroring by `Perm (flip tm) tm' ren`, the
  new seed reached by `esx`, then `solve_ok`, `terminal_ok`, `on_blank`); only the return count is missing.
- **GoodPair is false.** `py/return436/goodpair_split.py` runs both seeds through the evaluator and compares the
  tapes. They are equal except for the extra 1 up to return 1,995,189,119 after the seed: the other machine ends
  `...011`, this machine `...0111`. At the next return the other machine's last block becomes `...01` and this
  machine's becomes `...0101`. They do not rejoin (checked at later returns up to 10^10). That is far past the
  10^11 steps that `inscheck.c` checked. So `halt_together` gives nothing, and the two halting questions are separate.
- **No halt at the other machine's count.** At 4·cycles+3 returns, where the other machine halts, this machine's
  next return comes back normally.
- **Search.** `py/return436/search.py` (a Python port of the evaluator that reproduces the other machine's exact
  count) follows this machine's run as far as the proven reductions reach. One return near 10^1021 crosses the whole
  tape and needs 164,226 evaluator steps (later ones up to 212,402), against the 2,000 that `single` allows in
  Return436.v. Raising that fuel is a 4-line change, and the other machine's proof still checks in 2m52s. With large
  fuel the run continues: **no halt up to 10^6248 returns** (19 December). The halt is at a count with 18,559 digits (above).

## Status

It halts (Lean with `native_decide`, see above). GoodPair is false, so `halt_together` does not carry the other machine's halt over. Lean: `halt_together` with the other machine under `GoodPair` (kernel, the other machine's folder); `halt_needs_erun` (kernel, `lean/Halt.lean`); the halting configurations (`step_none_iff`), no halt in
10,000 steps by the kernel, in 10,000,000 by `native_decide` (`lean/Blank.lean`). C: no halt in 10^9 steps
(`tools/c/triage.c`); the comparison with the other machine over 10^9 steps (`c/twin.c`, trusted). The cycle rules
and the long runs are in the other machine's folder.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/lean/check.sh
gcc -O2 -o twin holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/c/twin.c && ./twin 1000000000
```

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.0; right: sqrt,
exponent 0.516). After 1,000,000,000 steps: 65,135 cells visited (56 left of the
start, 49,806 right), 34,221 ones.

- right, step 973,442,783: `1^7 0 1^2 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 989,347,259: `1^7 0 1^2 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 14, history 1 up to width 13, history 2 up to width 9, history 3 up to width 10, LRU history up to width 2 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: E with 0 two left, 0 left, 1 under the head.

## Pages

- [`pages/holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/explainer.html`](../../pages/holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`](../1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
