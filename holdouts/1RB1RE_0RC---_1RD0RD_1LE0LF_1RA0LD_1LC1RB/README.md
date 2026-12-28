# 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB

bbchallenge id 8002. One mechanism, a drain, run at every scale: a block of 1s is drained two cells per sweep into pairs `01`; next to a block `0 (10)^c 1` the same sweep becomes the round of a ternary counter; a drain that ends with the wrong parity wipes its own block of 1s into a gap of 0s, and the run starts again from scratch inside the gap. It halts only if a drain ends exactly three cells short of the block to its right.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 0RC | --- |
| C | 1RD | 0RD |
| D | 1LE | 0LF |
| E | 1RA | 0LD |
| F | 1LC | 1RB |

## What it does

Everything the machine does is one move, the **drain sweep**, applied to a few macro configurations. The left end of
the tape is blank; reading from the left:

| name | tape | |
|---|---|---|
| D(A,B) | `1^A (01)^B 0 C> 0 Z` | the drain, head at its right end in C |
| P(A,B) | `1^A (01)^B 1 1 1 0 C> 0 Z` | the parity tail |
| T(n) | `E> (01)^n Z` | the head at the left end in E |

Z, the **environment**, is everything to the right: a row of blocks `0^g (10)^c 1`, then blank tape. Two steps from
blank tape the run is at S = D(1,0) = `1 0 C> 0` with an empty environment.

The rules (all in `lean/Macro.lean` and `lean/Halt.lean`, proved for every count and every tape around them):

- **Sweep** (`m_sweep`, iterated in `drain`): D(A+2,B) → D(A,B+2) for A ≥ 1, if the head has a 0 to its right. Each
  round trip bites two 1s off the block and turns them into a pair; the tape grows by two cells. This is the
  square-root growth of the right side.
- **Odd sweep** (`m_odd`, iterated in `odd_drain`): next to a block `0 (10)^c 1` (one 0 between), D(A+2,B) → D(A,B+3)
  and the block loses two pairs. This is the round of the **ternary step** proved earlier (`ternary`): T(n) next to
  `(10)^y 1` becomes D(2n−1,0) next to `0 (10)^(y−1) 1` (`m_tseg`), n−1 odd sweeps make D(1,3n−3), and D(1,B) → T(B+3)
  (`m_end1`) closes the round at T(3n). From blank tape: n = 3, 9, 27, 81, 243, … while the block lasts.
- **Ends of a drain**: D(1,B) → T(B+3) (`m_end1`); D(2,B) → S with a new block `0 (10)^(B+1) 1` in front of the
  environment (`m_end2`); T(n) next to at least five 0s → D(2n+2,0) (`m_tblank`).
- **Ends of a block**: a drain at a block two 0s away merges it (`m_absorb`); an odd sweep that uses up its block
  ends in D (`m_odd_end1`, last pair) or in the parity tail P (`m_odd_end0`, no pair left).
- **Parity tail**: P(A,2k) → D(A−1,2k+4) (`m_peven`). P(A,2k+1) → S followed by a **gap** `0^(A+1)` and the block
  `(10)^(2k+3) 1` (`m_podd`): the block of 1s is wiped out and a fresh run starts inside the gap.

A fresh run inside a gap does exactly what the run from blank tape does, until its right end reaches the block
after the gap; then the block is absorbed (or eaten by odd sweeps) and the larger drain goes on. So the whole run is
self-similar: the run from blank tape, with copies of its own beginning nested in the gaps it makes. In the first
10<sup>12</sup> steps the top level makes gaps of 392, 320, 124, 348 (all by step 2.1·10<sup>8</sup>), 22,456
(step 4.2·10<sup>9</sup>), 36,678 (5.5·10<sup>9</sup>) and 60,524 (10<sup>12</sup>) zeros; inside each of the
three large gaps the copy makes its own gaps of 392, 320, 124, 348, as the run from blank tape did. The macro
simulator runs the first 1.0008·10<sup>12</sup> steps without a halt (in minutes; it then reaches a small case
it hands to the slow plain run).

`py/drain.py` is a macro simulator built on these rules (with the exact step count, and a plain run for the few small
cases no rule covers); `py/drain.py check 5e6` compares it with a plain run cell for cell at all 310 macro
configurations up to step 5,265,516.

## The run as one map (Lean)

`lean/Chain.lean` chains the rules into one map. A node is `d A B e`, `p A B e` or `t n e` (D(A,B), P(A,B), T(n)),
with the environment e a list of blocks `(g, c)` = `0^g (10)^c 1`. `F : Node → Res` makes one macro move and
returns the next node, `halt`, or `stuck` (a case no rule covers). Its cases are the rules above one sweep at a
time, the two halting cases (`tail_halts` as `r_tail_halt`, `halt_001` as `r_thalt`), and four new rules for a block
that follows another with no gap, the small cases `py/drain.py` ran cell by cell (`lean/Fallback.lean`, written
by `py/chain_rules.py`):

- `f_oe1z`: an odd sweep that uses up its last pair `0 (10) 1` with a block `(10)^c 1` right after it:
  D(A+3,B) → D(A+1,B+c+4);
- `f_ab_z`: a drain at `0 0 (10)^c 1` followed directly by `(10)^(d+2) 1`: D(A+3,B) → D(A+1,B+c+4) next to
  `0 (10)^d 1`;
- `f_oe0z_odd`, `f_oe0z_even`: an odd sweep at `0 1` followed directly by `(10)^(c+1) 1`. With B = 2k+1 the block of
  1s is wiped: S next to `0^(A−1) (10)^(2k+3) 1 (10)^c 1`; with B = 2k, D(A+2,0) next to `0 0 (10)^(2k+1) 1 (10)^c 1`.

Outputs are normalized (a block after a single 0 is merged into the block before it, `canon`; T absorbs a first
block with a single 0, `mkT`). Proved (kernel, standard axioms):

- `F_sem`: a move to a node is a run of at least one step; a move to `halt` is a halting configuration;
- `halts_of_orbit`, `not_halts_of_orbit`, and the main theorem `halts_iff_of_no_stuck`: **if the orbit of the start
  `d 1 0 []` never gets stuck, the machine halts from blank tape iff the orbit reaches `halt`**;
- `orbit_kernel` (20,000 nodes, kernel) and `orbit_native` (1.2·10<sup>8</sup> nodes, compiled, since 14 December;
  3·10<sup>7</sup> before): no halt and no stuck node. Node 3·10<sup>7</sup> is D(7,667,001, 2,848,404) next to
  `0 (10)^7,629,577 1`; node 1.2·10<sup>8</sup> is D(2,619,809, 853,254) next to `0 (10)^1,738,643 1 (10)^31,954,565 1`. Adding up the step counts
  of the rules along the orbit (a Python copy of `F`, which agrees with Lean's evaluation) gives at least
  5.2·10<sup>14</sup> steps for these nodes, far past the 10<sup>12</sup> of `py/drain.py`.

`lean/Hybrid.lean` (12 November) removes the hypothesis from the statement: the hybrid map `hstep` is `F` where `F`
is defined and a single machine step (on the configuration written out as two lists) where it is `stuck`.
**`halts_iff_hybrid`: the machine halts from blank tape iff the hybrid orbit of `d 1 0 []` reaches `halt`, with no
hypothesis**; `hrun_of_orbit`: while the orbit of `F` is not stuck the hybrid orbit is the orbit of `F` (so for the
first 1.2·10<sup>8</sup> nodes, by `orbit_native`). The fallback explains nothing about the uncovered nodes.

**Re-entry (10 December).** The fallback of `lean/Hybrid.lean` now reads the configuration back as a node after
every machine step (`decode`, checked against the written-out configuration by `tools/lean/TM/Hybrid.lean`), so after
an uncovered node the hybrid run is back on `F` at the next drain, parity tail or left end. Excluding the uncovered
nodes is not possible with a simple invariant: fresh runs inside gaps of 1 to 3,000 zeros (with a few blocks after
the gap) get stuck 1,035 times in 45,000 starts and halt 179 times, at sizes as irregular as the halting ones. Those
stuck nodes fall into 17 kinds by the case of `F` that misses (a left end next to `0^g 1` with g = 0, 3, 4, odd
sweeps at `0 1` followed by gaps 0, 2, 4, parity tails at gaps 0 to 4, drains at two blocks with no gap), and every
one went back to a node within 10^6 steps (`py/drain.py`'s `nxt`). `reenter_examples` (kernel) follows eleven of
them, one per kind of first gap, back to a node where `F` is defined (58 to 2,125 steps).

**The orbit did get stuck, once, and that case is now a rule (14 December).** With the rules of 13 December, after
98,042,679 moves (5,225,974,828,081,948 machine steps) the orbit of `F` is at D(147935, 309537) next to
`0 (10) 1 (10)^4011337 1 (10)^31460450 1`, an odd sweep about to use up its last pair with two blocks right after
it and no gap between them, and `F` was stuck there. See "The hybrid run, far" below for how often the run meets it
(20,944 times in 4.45·10<sup>36</sup> steps, the only uncovered kind it meets). The machine there moves as if the
first two blocks were c + 2 more pairs, and five new cases of `F` say so: `r_g2`, `r_g1`, `r_g1'`, `r_g0`, `r_g0'`
in `lean/Chain.lean`, from the kernel-checked rules `f_r1_d2`, `f_r1_1`, `f_r1_0` (`lean/Fallback.lean`, written by
`py/chain_rules.py`). `lean/Stuck.lean` now evaluates the old stuck node to its successor
D(147933, 4320879) next to `0 (10)^31460448 1` (`F_stuckNode`), and `orbit_native` passes it (1.2·10<sup>8</sup> nodes).

`py/orbitF.py` is an exact Python copy of the new `F` that makes repeated sweeps k at a time (the node count stays
exact; it agrees with Lean's evaluation of `orbit` at nodes 3·10<sup>7</sup>, 98,042,680 and 1.2·10<sup>8</sup>).
It follows the orbit to **2.7·10<sup>20</sup> nodes with no stuck node and no halt**; in the first 10<sup>20</sup>
nodes the new case `r_g2` is used 46,452 times and `r_g1`, `r_g0` never. Of the 17 kinds of uncovered node that fresh
runs in random gaps meet, this is the only one the real orbit has reached. So the hypothesis of
`halts_iff_of_no_stuck` holds as far as the orbit has been followed, but nothing rules out another uncovered node
later: whether the run makes such an environment depends on the same gap sizes as the halting question.

Before that: on 3,000 random small nodes the machine agrees with `F` wherever `F` has
a rule (2,124 nodes), and from the 876 nodes without a rule it always reaches another node of the three shapes (or
halts, 5 times): the map could be completed by more rules, but the uncovered nodes fall into several hundred classes. The stuck cases are small environments (a block right after a block
in a few configurations, a T next to three or four 0s, and so on) that the orbit has not met so far.

## How it could halt

The machine halts only when B reads a 1 (`step_none_iff`). B is entered from A0 or from F1, and F1 leaves B on
the 0 that D has just written, so the last three steps before a halt are always E, A, B reading 0, 0, 1 (by
inspection of the table): E running right over pairs `01` into `0 0 1`, which does halt (`halt_001`). In the drain picture there are two ways to get there, both proved for all
parameters:

- `drain_halts`: an odd drain D(2k+1,B) whose next 1 is exactly 2k+3 zeros past the head cell. After k sweeps it is
  D(1,B+2k), T(B+2k+3) starts, and E meets `0 0 1`.
- `tail_halts`: an odd sweep that uses up a block `0 (10)^(2k) 1` followed by exactly three 0s: the parity tail has
  no room.

Neither can happen at the top level, where the environment is blank. It can happen inside a gap. Started in a gap of
G zeros (S followed by `0^G (10)^c 1`), the fresh run halts before it reaches the block exactly for

    G = 3, 29, 75, 115, 289, 623, 716, 773, 1045, 1210, 3392     (all G ≤ 5000; c = 0…9 and 143 give the same set)

(`c/gapscan.c`, a plain run for each G; `py/drain.py gaps` gives the same list and says which of the two ways each
one takes). G = 3 is `start_halts_gap3` in Lean. Each G in the list is a moment where the run from blank tape has a
drain ending, or an odd sweep running out, at distance G from its start: the run halts if and only if one of the gaps
it makes has a sensitive size of a run started from scratch. The gaps made so far (392, 320, 124, 348, 22,456, 36,678, 60,524) miss the
list (the large ones are beyond the scan, but the run went past the first two without halting). The sensitive sizes thin out (eleven below 5000) while the gaps grow roughly geometrically, so a hit
looks unlikely but nothing rules it out: deciding it means knowing two sequences produced by the same counter, which
is a Collatz-like question.

## The hybrid run, far (14 December 2026)

Brainstorm-50-dec14 item 31: push `halts_iff_hybrid`'s run far and count how often `F` is stuck.

- `c/hybrid_far.cpp` runs the hybrid map: `F` (a transcription of `lean/Chain.lean`, repeated sweeps applied in bulk,
  node and step counts as for single moves), and where `F` is stuck, machine steps on the written-out tape, read back
  as a node the way `lean/Hybrid.lean`'s `decode` does. Three extra moves finish a sweep that the read-back caught in
  the middle (a drain next to a block at gap 0: `walk`, `walk_end`, `walk_odd`, 4, 4 and 12 steps); they are not rules
  of `F`, and in Lean these nodes are covered by the machine-step fallback.
- Checks: `py/fref.py` is a second transcription of `F` (with the machine and `decode`); `py/fit_steps.py` measures
  the step count of each of the 29 cases of `F` on the machine (linear in the node's numbers, exact on 40 runs each);
  `py/trace_check.py` runs `hybrid_far --trace` from 1,900 random small nodes (40 moves each, stuck nodes, the extra
  moves and the fallback included) and finds every node it prints on the machine at the step count it prints.
  Both transcriptions give node 3·10<sup>7</sup> = D(7,667,001, 2,848,404) next to `0 (10)^7,629,577 1`, as Lean does.
- **The first stuck node** is the one of `lean/Stuck.lean` (move 98,042,680, step 5,225,974,828,081,948). The
  machine leaves it in 4,491,350 steps: the drain eats both blocks as one (an odd sweep at a block with no gap), and
  the run is back on `F` in the middle of the next sweep.
- **It comes back in every copy.** A gap the run makes restarts the run from scratch inside it, and the copy meets
  the same node with the same numbers when the gap is large enough (the node spans about 7·10<sup>7</sup> cells).
  Longrun job `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB-hybrid-far`, about an hour of one core: **no halt in the first
  4.45·10<sup>36</sup> steps of the hybrid run; `F` was stuck 20,944 times, every time at this node** (no other kind of
  stuck node), and each time the machine was back on `F` after 4,491,350 steps. By then the run had made 2,984,535
  gaps, the largest of 8.3·10<sup>17</sup> cells. (The run stopped there by choice; 64-bit counts would overflow near
  10<sup>38</sup> steps. The block rules of the mirror machine already reach 10<sup>4213</sup> steps, see below.)
- Excluding stuck nodes for good therefore needs more rules (for this node: an odd sweep whose last pair is followed
  by blocks with no gaps), not an invariant: the orbit really meets them. That rule was added the same day (`r_g2`
  and four companions, see "The orbit did get stuck" above); `c/hybrid_far.cpp` and `py/fref.py` transcribe `F` as it
  was before it, so in their counts this node is still a fallback.

## Status

Open (Collatz-like). Proved in Lean (kernel): the halting configurations, no halt in 10^4 steps (10^7 native), all
the rules above for every size and every tape around them (`lean/Macro.lean`, generated by `py/macro_rules.py`), the
ternary step (`lean/Ternary.lean`), the iterated sweeps and both ways of halting (`lean/Halt.lean`). The rules
chained into one map, `F` (`lean/Chain.lean`, with seven more rules in `lean/Fallback.lean`): if its orbit never
reaches a case no rule covers, the machine halts iff the orbit reaches `halt`; its first 1.2·10<sup>8</sup> nodes are
evaluated (2·10<sup>4</sup> by the kernel) with no halt and no such case, at least 5.2·10<sup>14</sup> steps (that
sum by a script). The one uncovered node the orbit met (move 98,042,680, `lean/Stuck.lean`) is covered since
14 December, and a Python copy of `F` follows the orbit to 2.7·10<sup>20</sup> nodes with no other; beyond what has
been followed, the hypothesis is open and only the hybrid reduction `halts_iff_hybrid` holds unconditionally. Not in Lean: the list of halting gap sizes, and the claim that the gaps made
by the run avoid it. CTL with windows of 2-5 cells and NGramCPS (widths 2-8,
history and LRU variants) fail, as they must: a halting configuration of the shape above has only short-range
patterns that occur in the run.

**The block rules of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD** (`lean/Mirror.lean`, kernel; written by `py/port_siblings.py` of that folder, its Lean
files copied into `lean/P10442/`). This table is that machine's table in a mirror, so this run is its run started in
state C (`halts_iff`). That run reaches the round start `$ 1 (01)^7 1 B> 1 01` at step 126, and from there every
round is one of its block rules (README of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD). `not_halts_of_blocks`: if the block rules can be applied forever
from there, this machine never halts; `halts_of_blocks`: if they reach a fatal word `W 0 0 | (q, 0)` (W ending in 1),
it halts; `halts_iff_blocks`: it halts if and only if they reach a word that no rule covers and the table halts from
that word. Its `py/handsim.py` with START = C follows them (no uncovered word in its first cycles).

* 7 December 2026: every block of zeros of this run lives the beginning of one fixed run T, and halts exactly when its size is c+2 for a restart or spawn point c of T (see [1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD](../1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/README.md), section "One trajectory behind every near miss"). With that exact jump the shared block rules run from this machine's start through 3,661 cycles, to about 10^4213 steps, with no block of a halting size (`py/farrun.py C` there, `runs/tgram-far-C.json`).

## Whole blocks of zeros in Lean: 10^20000 steps for three machines (27 December 2026)

**Lean, with compiled code: this machine does not halt in its first 10^20000 steps from blank tape** (`long_run_mirrorC` in `lean/LongBound.lean` of [1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD](../1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/README.md)). Before this, Lean had 10^7 steps. The proof runs the
shared table from state C, with two jumps that are theorems for every size: over a whole block of zeros, and over all restarts on a block of 01. `mirror_run` carries the run over to this machine's own table.
It stays open, and the odds do not change. Details are in the section with the same title there.

## Few sizes of a block of zeros halt (27 December 2026)

This run is the run of `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` from state C, in a mirror, so its blocks of zeros halt at the same sizes. Lean now proves which: of the sizes up to 10^10000, 161,118 halt, and all but at most
1,288,944 are safe, which means that the machine uses up all but one or two of the zeros without a halt. See
[the README there](../1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/README.md). This counts sizes and does not decide the machine.

## For later

1. `halts_iff_hybrid` has no hypothesis, but only through a fallback to machine steps. A real completion: add rules
   for the stuck cases (hundreds of small classes; generate them), or show the orbit never meets one (an invariant
   on the environments it builds; T next to a gap of 3 or 4 is as delicate as the halting case, a gap of 2). A weighted version of
   `F_sem` would also put the step count in Lean.
2. Compute the sensitive gap sizes further with the macro simulator (`py/drain.py gaps`), describe them as a
   function of the counter, and compare with the gaps the run makes.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/lean/check.sh
python3 holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/py/macro_rules.py           # rewrites lean/Macro.lean
python3 holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/py/chain_rules.py           # rewrites lean/Fallback.lean
python3 holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/py/drain.py check 5e6
python3 holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/py/drain.py run 1e12         # the gaps the run makes (minutes)
gcc -O2 -o gapscan holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/c/gapscan.c && ./gapscan 0 2500 3 2000000000 | grep HALT
./tmrun 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB 3000000000 at E L 10000000 | python3 holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/py/check_ternary.py
```

## Pages

- [`pages/holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/explainer.html`](../../pages/holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/explainer.html)
- [`pages/holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/proof-status.html`](../../pages/holdouts/1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD`](../1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`](../1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C

<!-- end of related machines -->
