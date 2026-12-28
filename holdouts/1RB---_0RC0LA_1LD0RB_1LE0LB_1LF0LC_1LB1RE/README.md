# 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE

bbchallenge id 55079, group G08 (two-sided square-root growth). Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0RC | 0LA |
| C | 1LD | 0RB |
| D | 1LE | 0LB |
| E | 1LF | 0LC |
| F | 1LB | 1RE |

## What it does

A two-sided bouncer that keeps its tape in two encodings of one list of numbers j₁, j₂, …:

- at the **left end** the tape is *dense*: blocks `1^(4j+3)` separated by single 0s;
- at the **right end** it is *sparse*: the words `x = 0101` and `y = 0001`, block j written `x^j y`.

The rightward pass is a straight translation: C walks right and turns each `1^(4j+3) 0` into `(1010)^j 1000`
(read from the other side, `x^j y`), the same number of cells (`pass_block`). The leftward trip is a zig-zag: the
head eats one sparse word, runs right to the end of the dense block it is building and comes back. It does not
rebuild the same blocks: the list is scrambled on each round trip, like a carry rippling through it, and a few cells
are added at each end. Over many trips the list looks random (the space-time diagram is noise), and the width grows
like the square root of the step count (35,832 cells after 10⁹ steps).

The machine halts only when A reads a 1, which happens exactly after `A> 0 1` or `1 B> 1` (`halt_A`, `halt_B`).

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/BoundRun.lean` (`native_decide`, `lean/check_big.sh`), on `lean/P139962/EndRun.lean` (kernel): no halt in 4.9·10¹² steps, by 10⁶ checked whole round trips read in the mirror (section "Whole round trips in Lean, through the mirror").
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the rightward pass over any dense block (`pass_block`,
  `pass_pair`, `pass_end`) and the two halting situations (`halt_A`, `halt_B`).
- `lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, every configuration two steps before a
  halt is `A> 0 1`, `1 1 D> 1` or `1 1 F> 0`.
- `py/forms.py` (heuristic, our code): the dense/sparse forms at every turn of a run, and the lists j (`show`). In the
  first 5·10⁶ steps (464 round trips), 72,012 of the 72,345 blocks strictly inside the dense lists have length 4j+3
  (235 have 4j+1, 98 are even: made near the left end and carried along).

## What is open, next steps

The question itself. The content behaves like a cellular automaton; window closed tape languages (K ≤ 7, tried for
the whole group) and run-length languages with run lengths mod 4 (tried here, K ≤ 11 runs) still allow a halt.
Next: derive the leftward zig-zag as a transducer on the words x, y (it reads the sparse list right to left with a
small carry state) and look for a regular invariant of the composed map, i.e. an automaton on the list of j's that
is closed under one round trip and excludes `A> 0 1` / `1 B> 1`.

**Later**: this machine is unlikely to yield to a structural proof without a new idea; it was set aside after the
first pass.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 16, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## The round trip as an XOR rule

The rewrite of the list of 4k+3 blocks is decoded on [1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#the-round-trip-as-an-xor-rule-leansweeplean-leanbulklean), whose tapes this machine shares: cut the tape into 4-cell letters s = `0111` (a block starts) and c = `1111` (it goes on); a round trip replaces the letter word by its running XOR, so backwards in time it is the XOR cellular automaton (rule 102), z_before(n) = z_after(n) XOR z_after(n-1). On the list of numbers: read in pairs (a, b), each pair becomes a zeros and then b + 1. Only a thin layer at the far end of the tape is not decoded, and a halt can only come from the ends. This machine sweeps the other way, so the check mirrors it first; its table is not a renaming of that one, so the Lean rules there are not about this machine.

Checked on this machine's run with `python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/ca_check.py 200000000 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE`: 4,072 round trips to 2·10^8 steps, 8,144,928 letters, no exception.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/lean/check.sh
python3 holdouts/1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/py/route.py        # rewrites lean/Route.lean
python3 holdouts/1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/py/rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/py/forms.py 5e6 # the two forms along the run
holdouts/1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/lean/check_big.sh   # BoundRun.lean, compiled code, about 11 minutes
```

## The round trip as a running XOR, in Lean (`lean/XorMirror.lean`)

Generated by `tools/cafit/xorport.py` (6 December 2026). This table is the table of
[1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---](../1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md) read in a mirror (`is_mirror`, checked on all twelve entries). That machine's proof that a
round trip replaces the word of 4-cell letters by its running XOR (`Sweep.lean`, `Bulk.lean`, generated by
`tools/cafit/xorbulk.py`) is copied unchanged into `lean/P139962/`, and `XorMirror.lean` carries `left_sweep` and
`right_sweep` over with the mirror lemmas of `tools/lean/TM/Insert.lean`. Here the letters are cut by a *rightward*
sweep and rebuilt by a *leftward* one. Backwards in time the letter word evolves by rule 102, which is what the CA fit
found. Kernel only; the ends of the tape are not covered.

## The right-end layer, in Lean (`lean/EndMirror.lean`)

The end layer of [1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#the-right-end-layer-pyendlayerpy-leanendruleslean) is this machine's too, read in a mirror: the sweep that meets the groups runs leftward, in E (first slot of a pair) and F (second slot), and the sweep back runs rightward in B. `lean/EndMirror.lean` (kernel only, generated by `py/endrules.py write` of that machine) carries the seven sweep rules at the defects of the group form and the halting pattern `halt_even_touch` over from [1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---](../1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md), whose `EndRules.lean` is copied unchanged into `lean/P139962/`, with the mirror lemmas of `lean/XorMirror.lean` (`is_mirror`, `mirror_steps`): each theorem `X_mirror` is the twin's theorem `X` for the mirror image of its configurations. `py/endlaws.py check 30000 1` and `cover 100000 1` of that machine run on this machine's table: the recursion laws are exact on 30,000 random front patterns, and computed from the laws alone `G` equals the simulated round trip on all of the first 100,000 tails reached with every parity input (the only tail outside the laws is `2_0 1$`). So an invariant of the reachable tails proved for the model applies to this machine through these rules.

## The right end can halt (26 December 2026)

A sequence of 93 bits from the bulk makes the right end of this machine halt ([1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#the-right-end-can-halt-26-december-2026), `py/endhalt.py check` there). So no invariant
of the right end alone, for every content of the bulk, can prove that the machine never halts. The question from blank
tape stays open. The complete run was followed to about 3·10^21 steps (17,179,869,384 round trips, `c/longend.cpp` there) without a halt,
and near misses are as frequent as with random bits. If that goes on the machine halts in the end, but after more than about
10^35 steps (a heuristic estimate, see the link).

## The D1 pair halts together

This table and the table of [1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE](../1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/README.md) differ only in D1 (`0LB` here, `1LD` there). From
`0 D>1` this machine's three steps `D1 0LB`, `B0 0RC`, `C0 1LD` end where the twin's one step does, so the runs agree
as long as `1 D>1` (D on a 1 with a 1 on its left) never occurs. The twin's `lean/D1Tie.lean` proves (kernel only)
that either run avoids `1 D>1` exactly when the other does, and that then the two machines halt together
(`halts_iff`). Neither run meets `1 D>1` in its first 2·10⁹ steps (the twin's `c/d1check.c`); here that configuration
continues to `1 1 D>1`, which is on the halting route, or to `0 1 D>1`, which is not. So a proof for this machine that also
excludes `1 D>1` decides both.

## Whole round trips in Lean, through the mirror (27 December 2026, `lean/P139962/EndReduce.lean`, `lean/P139962/EndRun.lean`, `lean/BoundRun.lean`)

**No halt in the first 4.9·10^12 steps (Lean with `native_decide`, 10^6 round trips).** By `is_mirror` (`lean/XorMirror.lean`)
this machine's run from blank tape is, read in a mirror, the run of the table of 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (copied in `lean/P139962/`)
started in state F instead of A. That run reaches the checkpoint `K [s, s] u0` of the end reduction after 347 steps here, with
its own right end `u0`, so `lean/P139962/EndReduce.lean` is the end reduction of
[1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#halting-reduced-to-the-right-end-leanendreducelean-14-december-2026) for that table and start
(`initF`, kernel only), and `lean/P139962/EndRun.lean` the checked simulator of whole round trips on it (`go_sound`), both written by
`py/endreduce.py write` and `py/endrun.py write` in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---. `lean/BoundRun.lean` runs 10^6 round trips with
compiled code (`lean/check_big.sh`, about 11 minutes; the step sum, a lower bound of about half the true count, is 4,914,828,324,724),
and `run_long` carries the result back through the mirror (`mirror_steps`). The right end that is run cell by cell never
has more than 71 cells.
## 10^18 steps (27 December 2026, `lean/ParityRun.lean`, `lean/ParityFar.lean`)

Lean proves that the first 10^18 steps have no halt: `blank_runs_1e18` in `lean/ParityFar.lean` (`lean/check_far.sh`, compiled code,
about 5 minutes), and `blank_runs_1e13` in `lean/ParityRun.lean`, which `lean/check.sh` checks. From step 17,597 on, `2^k` round trips are made at once:
the letters, as a number, are divided by `1 + z^(2^k)` over GF(2), and the bits that the zone at the left end gets in that time come from a recursion over halves
(`tools/lean/TM/ParitySweep.lean`, explained in the README of [`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md)). It is a bound, not a step towards an answer.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`](../1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---/README.md): rename A→F, B→E, C→A, D→B, E→C, F→D and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](../1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md): rename A→F, B→D, C→E, D→A, E→B, F→C and exchange left and right; it is this table started in state D, in a mirror

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`](../1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/README.md): 9,588,057 configurations, the last at step 10,000,000 here and step 9,588,056 there

<!-- end of related machines -->

## Exact long run (stack family "halving", December 2026)

`c/chunkrun.c` runs the machine exactly with 16-cell chunks whose transitions (state, entry side, content) are
computed once by single steps and memoised: about 1.5·10^9 steps a second, ten times `tools/c/tmrun.c`. It agrees
with its own single-step mode (`PLAIN=1`, same tape hash after 1,234,567,891 steps) on this machine and the seven
other sweeping machines of the family. **No halt in the first 200,000,000,008 steps** (trusted; 251,527 ones,
tape hash 18bbf4dfb348172e). The run is registered as the longrun job `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE-chunkrun-1e13` (to 10^13 steps, checkpointed;
`python3 /mnt/project-files/tools/longrun/longrun.py run 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE-chunkrun-1e13 --who ...`).

```sh
gcc -O2 -o chunkrun holdouts/1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/c/chunkrun.c && ./chunkrun 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE 200000000008 1e10
```
