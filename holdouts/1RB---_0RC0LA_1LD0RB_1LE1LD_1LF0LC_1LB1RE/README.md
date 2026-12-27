# 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE

bbchallenge id 24506, group G08. Whether it halts from blank tape is **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0RC | 0LA |
| C | 1LD | 0RB |
| D | 1LE | 1LD |
| E | 1LF | 0LC |
| F | 1LB | 1RE |

## What it does

A two-sided bouncer that keeps its tape in two encodings of one list of numbers j₁, j₂, …:

- at the **left end** the tape is *dense*: blocks `1^(4j+3)` separated by single 0s;
- at the **right end** it is *sparse*: the words `0101` and `0001`.

The rightward pass is a straight translation: C walks right and turns each `1^(4j+3) 0` into `(1010)^j 1000`, the
same number of cells (`pass_block`). The leftward trip is a zig-zag that rebuilds dense blocks, but the list is
scrambled on each round trip, and a few cells are added at each end. It shares states A, B, C (and so this pass)
with `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE`, analysed in its own folder; only D differs.

The machine halts only when A reads a 1, which happens exactly after `A> 0 1` or `1 B> 1` (`halt_A`, `halt_B`).

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10⁴ steps (kernel) and 10⁷ (`native_decide`).
- `lean/BoundRun.lean` (`native_decide`, `lean/check_big.sh`), on `lean/P54866/EndRun.lean` (kernel): no halt in 4.9·10¹² steps, by 10⁶ checked whole round trips read in the mirror (section "Whole round trips in Lean, through the mirror").
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the rightward pass over any dense block (`pass_block`,
  `pass_pair`, `pass_end`, and `pass_b` seen from B) and the two halting situations (`halt_A`, `halt_B`).
- `py/turns.py` (heuristic, our code): the tape at every turn. In the first 5·10⁶ steps, 303,706 of the 306,037
  blocks strictly inside the dense tapes have length 4j+3.
- `c/visits.c` (trusted, our code): in the first 2·10⁸ steps the machine is in state A 23,410,519 times, always on a 0.

## What is open, next steps

The question itself. The content behaves like a cellular automaton; window closed tape languages (K ≤ 7, tried
for the whole group) and NGramCPS (n ≤ 10, tried here) still allow a halt. Next: write the leftward zig-zag as a
transducer on the sparse words and look for a regular invariant of the composed map that excludes `A> 0 1`.

**Later**: unlikely to yield to a structural proof without a new idea; set aside after the first pass.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right; F with 1 two left, 1 left, 0 under the head.

## The round trip as an XOR rule

The rewrite of the list of 4k+3 blocks is decoded on [1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#the-round-trip-as-an-xor-rule-leansweeplean-leanbulklean), whose tapes this machine shares: cut the tape into 4-cell letters s = `0111` (a block starts) and c = `1111` (it goes on); a round trip replaces the letter word by its running XOR, so backwards in time it is the XOR cellular automaton (rule 102), z_before(n) = z_after(n) XOR z_after(n-1). On the list of numbers: read in pairs (a, b), each pair becomes a zeros and then b + 1. Only a thin layer at the far end of the tape is not decoded, and a halt can only come from the ends. This machine is that table in a mirror, started in another state, so the Lean rules there hold here after renaming the states and exchanging left and right (not restated in Lean); the check mirrors it first.

Checked on this machine's run with `python3 holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/ca_check.py 200000000 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`: 4,158 round trips to 2·10^8 steps, 8,493,113 letters, no exception.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/lean/check.sh
python3 holdouts/1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/py/rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/py/turns.py 5e6 100   # every 100th turn of the first 5·10⁶ steps
holdouts/1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/lean/check_big.sh   # BoundRun.lean, compiled code, about 11 minutes
```

## The round trip as a running XOR, in Lean (`lean/XorMirror.lean`)

Generated by `tools/cafit/xorport.py` (6 December 2026). This table is the table of
[1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---](../1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md) read in a mirror (`is_mirror`, checked on all twelve entries). That machine's proof that a
round trip replaces the word of 4-cell letters by its running XOR (`Sweep.lean`, `Bulk.lean`, generated by
`tools/cafit/xorbulk.py`) is copied unchanged into `lean/P54866/`, and `XorMirror.lean` carries `left_sweep` and
`right_sweep` over with the mirror lemmas of `tools/lean/TM/Insert.lean`. Here the letters are cut by a *rightward*
sweep and rebuilt by a *leftward* one. Backwards in time the letter word evolves by rule 102, which is what the CA fit
found. Kernel only; the ends of the tape are not covered.

## The right-end layer, in Lean (`lean/EndMirror.lean`)

The end layer of [1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#the-right-end-layer-pyendlayerpy-leanendruleslean) is this machine's too, read in a mirror: the sweep that meets the groups runs leftward, in E (first slot of a pair) and F (second slot), and the sweep back runs rightward in B. `lean/EndMirror.lean` (kernel only, generated by `py/endrules.py write` of that machine) carries the seven sweep rules at the defects of the group form and the halting pattern `halt_even_touch` over from [1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---](../1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md), whose `EndRules.lean` is copied unchanged into `lean/P54866/`, with the mirror lemmas of `lean/XorMirror.lean` (`is_mirror`, `mirror_steps`): each theorem `X_mirror` is the twin's theorem `X` for the mirror image of its configurations. `py/endlaws.py check 30000 2` and `cover 100000 2` of that machine run on this machine's table: the recursion laws are exact on 30,000 random front patterns, and computed from the laws alone `G` equals the simulated round trip on all of the first 100,000 tails reached with every parity input (the only tail outside the laws is `2_0 1$`). So an invariant of the reachable tails proved for the model applies to this machine through these rules.

## The right end can halt (26 December 2026)

A sequence of 93 bits from the bulk makes the right end of this machine halt ([1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#the-right-end-can-halt-26-december-2026), `py/endhalt.py check` there). So no invariant
of the right end alone, for every content of the bulk, can prove that the machine never halts. The question from blank
tape stays open. The complete run was followed to about 3·10^21 steps (17,179,869,384 round trips, `c/longend.cpp` there) without a halt,
and near misses are as frequent as with random bits. If that goes on the machine halts in the end, but after more than about
10^35 steps (a heuristic estimate, see the link).

## The D1 pair halts together (`lean/D1Tie.lean`)

This table and the table of [1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE](../1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/README.md) differ only in D1 (`1LD` here, `0LB` there). D1 is read
often in both runs (215,000 times in the first 10⁷ steps here), so the two are not step-for-step twins. But from
`0 D>1` (D on a 1 with a 0 on its left) the twin's three steps `D1 0LB`, `B0 0RC`, `C0 1LD` end exactly where this
machine's one step `D1 1LD` does: `D>0 1`. So as long as `1 D>1` never occurs, this run is the twin's run with two
steps cut out at every D1. `lean/D1Tie.lean` (hand-written, kernel only, axioms `propext` and `Quot.sound`) proves:

- `noBad_iff`: this run avoids `1 D>1` if and only if the twin's run does;
- `halts_iff`: if either run avoids `1 D>1`, the two machines halt from blank tape together;
- `never_halts_of_twin`: a proof that the twin never halts and never meets `1 D>1` proves that this machine never halts.

Neither run meets `1 D>1` in its first 2·10⁹ steps: every D1 read has a 0 on its left, in the bulk always as
`x 0 D>1 1 0 1 1 1` (`c/d1check.c`). The twin's halting route already contains `1 1 D>1`, so an invariant that
decides the twin very likely excludes `1 D>1` as well, and then decides this machine too. With the end layers
already the same Lean model (`lean/EndMirror.lean`), the pair needs one proof, not two.

```sh
gcc -O2 -o /tmp/d1check holdouts/1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/c/d1check.c && /tmp/d1check 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE 2000000000
```

## Whole round trips in Lean, through the mirror (27 December 2026, `lean/P54866/EndReduce.lean`, `lean/P54866/EndRun.lean`, `lean/BoundRun.lean`)

**No halt in the first 4.9·10^12 steps (Lean with `native_decide`, 10^6 round trips).** By `is_mirror` (`lean/XorMirror.lean`)
this machine's run from blank tape is, read in a mirror, the run of the table of 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- (copied in `lean/P54866/`)
started in state F instead of A. That run reaches the checkpoint `K [s, s] u0` of the end reduction after 331 steps here, with
its own right end `u0`, so `lean/P54866/EndReduce.lean` is the end reduction of
[1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md#halting-reduced-to-the-right-end-leanendreducelean-14-december-2026) for that table and start
(`initF`, kernel only), and `lean/P54866/EndRun.lean` the checked simulator of whole round trips on it (`go_sound`), both written by
`py/endreduce.py write` and `py/endrun.py write` in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---. `lean/BoundRun.lean` runs 10^6 round trips with
compiled code (`lean/check_big.sh`, about 11 minutes; the step sum, a lower bound of about half the true count, is 4,916,235,846,676),
and `run_long` carries the result back through the mirror (`mirror_steps`). The right end that is run cell by cell never
has more than 71 cells.
## 10^18 steps (27 December 2026, `lean/ParityRun.lean`, `lean/ParityFar.lean`)

Lean proves that the first 10^18 steps have no halt: `blank_runs_1e18` in `lean/ParityFar.lean` (`lean/check_far.sh`, compiled code,
about 5 minutes), and `blank_runs_1e13` in `lean/ParityRun.lean`, which `lean/check.sh` checks. From step 16,839 on, `2^k` round trips are made at once:
the letters, as a number, are divided by `1 + z^(2^k)` over GF(2), and the bits that the zone at the left end gets in that time come from a recursion over halves
(`tools/lean/TM/ParitySweep.lean`, explained in the README of [`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md)). It is a bound, not a step towards an answer.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](../1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md): rename A→F, B→D, C→E, D→A, E→B, F→C and exchange left and right; it is this table started in state D, in a mirror
- [`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`](../1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md): rename A→F, B→B, C→C, D→D, E→E, F→A and exchange left and right; it is this table started in state F, in a mirror

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE`](../1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/README.md): 9,588,057 configurations, the last at step 9,588,056 here and step 10,000,000 there

<!-- end of related machines -->

## Exact long run (stack family "halving", December 2026)

`c/chunkrun.c` runs the machine exactly with 16-cell chunks whose transitions (state, entry side, content) are
computed once by single steps and memoised: about 1.5·10^9 steps a second, ten times `tools/c/tmrun.c`. It agrees
with its own single-step mode (`PLAIN=1`, same tape hash after 1,234,567,891 steps) on this machine and the seven
other sweeping machines of the family. **No halt in the first 190,000,000,033 steps** (trusted; 219,790 ones,
tape hash 747671500bda6673). The run is registered as the longrun job `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE-chunkrun-1e13` (to 10^13 steps, checkpointed;
`python3 /mnt/project-files/tools/longrun/longrun.py run 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE-chunkrun-1e13 --who ...`).

```sh
gcc -O2 -o chunkrun holdouts/1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/c/chunkrun.c && ./chunkrun 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE 190000000033 1e10
```
