# 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE

bbchallenge id 21494.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0RC | 0RF |
| C | 0RD | 0RA |
| D | 1RE | 0LB |
| E | 1LF | 0LE |
| F | 1RC | 0LE |

## Status

**Open.** A bouncer whose first block grows by one cell per sweep; behind it a region of defects in the 1010... background, moved one cell at a time by a zig-zagging head, grows about logarithmically and looks irregular.

## What it does

Read the tape as the gaps between consecutive 1s. The background is gap 1 (`1010...`), and the defects are gaps
of 2 (`00`, now and then 3). Each time the head, in state F, is at the left end of the tape with the background
there, the tape is

    1^n0  2  1^n1  2  1^n2  2 ...  2  1^nk          (gap list; 1^n = n gaps of 1, 2 = a defect)

and from one such moment to the next (a *round*, about 3,500 steps at n0 = 800) the first block grows by one
(`n0`: 801, 802, 803, ...). In a round the head runs across the first block, then zig-zags slowly (a few cells
forward, a few back) through the defect region, moving one or two defects by a cell, and returns. The first
blocks behind it barely move (7, 12, 24 then 6, 13, 25 and so on, a ±1 wobble), the later ones change at random
looking. The number of defects grows very slowly, about logarithmically: 16 at 10^5 steps, 21 at 10^6, 26 at
10^8, 28 at 10^9; the right end of the tape grows with it (a few hundred records in 10^8 steps, against 13,000 at
the left).

So the machine is a sweeping bouncer whose far end is a slowly growing, irregular region of defects. What the
defect region does over long times, and whether a defect pattern that halts (A reading 1) can form there, is not
understood.

## Results

- `py/view.py` (with `c/blocks.c`, `c/gaps.c`) prints the views of the run quoted above; `python3 py/view.py 1e9 3000` is the gap view at the left end.
- Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.
- Halts if and only if 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE does (Lean, no conditions; section below).
- No macro rule is proved yet. Next step: find the rule by which a sweep moves the defects (the zig-zag), then the induced map on the gap list.

## One halting question with 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE (9 December 2026)

**Proved in Lean (kernel, no conditions): this machine halts from blank tape if and only if
1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE does** (`halts_iff_partner`, `lean/Shield.lean`). The partner is this table started in state E,
in a mirror (`halts_partner`). The proof does not need to know what the defect region does.

The idea. Run the table from E and from A. The defects of the background stay at fixed cells; the tape grows to
the left, where each round lengthens a long block `(10)^m`. Cut the tape at cell 13 of the run from E (cell 20 of the
run from A). Left of the cut each tape is `(10)^m t`: the long block, then a short tail `t` holding the first defect,
the short block of background behind it (`(01)^3` in the run from E, `(01)^7` in the run from A: this is where the
extra word `01010101` sits) and four cells at the cut. The head crosses the cut leftwards only in B, E or F. For each of
26 pairs of tails (`pairs`), and each of the three states, both runs come back across the cut in the same state and
leave a pair of tails from the list again, whatever the tape right of the cut holds. A trip into the long block is one
proved move (`gadget`: E sweeps to the left end, adds a pair, and returns in A or F after 4m+3 steps). So the part
left of the cut is a *shield*: the two runs differ only there, and the rest of the tape, where the irregular region
lives, sees exactly the same visits from both (`tools/lean/TM/Shield.lean`, `halts_iff_of_shield`). After 73 steps
from E and 152 from A the two configurations are related this way (`at_E`, `at_A`, `P_start`).

This replaces the condition `GoodPair` of `lean/Insert_1RB0RA1LC0RA0.lean`: the two machines are now one halting
question. `py/shield.py` finds the 26 pairs from the two runs, closes the set and checks that every crossing of the
real runs to 2·10^7 steps lands in it.

**Coq version (9 December 2026).** The same theorem is proved for busycoq in `coq/Eqv_F11Shield.v`
(`F11Shield.eqv : halts tm c0 <-> halts tm' c0`; closed under the global context, about 3 s with Coq 8.20.1,
coqchk OK). It is on the fork branch `claude/project-thread-o3atyc` of fractal-geometry-explorer/busycoq
(fork PR 7); submitted upstream as ccz181078/busycoq#142 (9 Dec 2026). The maintainer merged a shorter version the same day:
[`verify/Eqv_F11ShieldShort.v`](https://github.com/ccz181078/busycoq/blob/BB6/verify/Eqv_F11ShieldShort.v) (commit [20f5933](https://github.com/ccz181078/busycoq/commit/20f59334d93f682ee02771ae2605949a3a9b5372)), which checks each shield
visit with busycoq's symbolic return checker (`vsideRL_es`) instead of a custom simulator. Check: `sh coq/build.sh /path/to/busycoq` in the
first machine's folder.

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.528; right: fixed,
exponent 0.045). After 1,000,000,000 steps: 44,247 cells visited (31,864 left of the
start, 426 right), 22,110 ones.

- left, step 970,092,477: `E>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 985,770,725: `E>0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `

## The growing side only sends a fixed signal, and periods double with depth (26 December 2026)

**Proved** (`lean/Signal.lean`, kernel, written by `tools/signal/gen_signal.py`): list the head's crossings of the gap between the cells -1 and 0,
each with its direction and state. After at most one crossing the list repeats the same 4 crossings for as long as the head keeps coming back.
The left side is a repeated word `0101` with fixed ends, and it gains one copy in each period. So the whole question lies in the right side,
which gets a known input. This does not decide halting.

**Computed.** `tools/signal/half.cpp` therefore simulates one side alone. The long run was made for the partner (10^11 steps on the irregular side, 72,214,711
crossings, no halt; about 3·10^15 steps of the full run, estimated). The two machines halt together, so it covers this one too. For this machine
itself it ran 10^10 such steps, 8,117,118 crossings, without a halt.

**Measured** (`tools/signal/depth.cpp`, 2·10^8 steps on the irregular side). The crossings of every deeper gap become periodic too, at every depth
down to about 310 cells, and the period doubles again and again. For `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`, depth in cells from the start gap:

| depth | 8 | 41 | 92 | 118 | 137 | 160 | 171 | 245 | 268 | 309 |
|---|---|---|---|---|---|---|---|---|---|---|
| period | 16 | 32 | 64 | 256 | 512 | 1,024 | 2,048 | 8,192 | 16,384 | 131,072 |

This is the binary counter of the sweeps seen from a fixed place. Once a gap is periodic, the cells next to it repeat their behaviour, so a
halt can only come from the part that has not settled yet, at the far end. The depths at which the period doubles follow no pattern found so far.

**Not enough for a proof.** Closed sets of crossing histories (all cells treated alike) reach a halt for histories of 8 to 48 crossings and run
out of room at 64. What is missing is a rule for one level: how a part with period p answers so that the next part gets period 2p, whatever
the block lengths, and what happens at the far end when a new level starts. `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`
has the same picture.

## Many sweeps at once: no halt in 10^151 steps (28 December 2026)

**Proved** (`lean/FarRun.lean`, `native_decide`, about 3 minutes and 7 GB): no halt in the first 10^151 steps. Before, the longest run in
Lean had 10^13 steps.

**How.** The growing side sends the head back in F and A by turns (`sends` in `lean/Far.lean`, with its number of steps), so the irregular side gets a
word of states that is known in advance. That side is cut into stretches of 12 to 36 cells.

- For each stretch a table says in which state the part behind it returns the head. With the table, the stretch alone turns the word it gets
  into a word for the part behind. That word goes to the next stretch, which also checks the table.
- A word is a tree whose equal parts are shared, and what a stretch does with a part is remembered. The words repeat themselves so much that
  2^250 rounds need only a few million nodes and about 6,000 cells of tape.
- Where a table fails, the word is halved down to one entry. The single entry is followed step by step, and the table is changed. A stretch whose table
  changes too often is joined to the next one. For 2^100 rounds this happens at some 330 entries.

The general part is `tools/lean/TM/Cascade.lean`, for any machine: `Resp` (a half line answers a word), `exec` (a whole word, with its proof) and
`rounds` (both sides together, in steps of the machine). `tools/signal/cascade.cpp` is the test program: its tape after 2^6, 2^10, 2^14 and 2^17
rounds is the one of a plain simulation, and it goes to 2^241 rounds in 66 seconds without a halt.

**What it does not give.** This is a longer run and not a proof that the machine never halts. New stretches at the far end keep changing the
tables, about three times for each doubling of the number of rounds.

Tests with changed tapes, which speak against a late halt, are in the README of `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`.

A search for a closed set of tapes for the driven side alone found none; see the README of `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`.

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 20, history 2 up to width 20, history 3 up to width 20, LRU history up to width 10 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 0 under the head, 1 right, 1 two right; F with 0 under the head, 1 right, 1 two right.

## Pages

- [`pages/holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/explainer.html`](../../pages/holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/explainer.html)
- [`pages/holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/proof-status.html`](../../pages/holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/check.sh
python3 holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/py/shield.py
```

## A defect gas on `10` (14 December 2026)

The G10 defect-gas toolkit (`tools/defectgas/`) runs on this machine unchanged. Its 10^9-step collision census and
the walls that can halt are in `../F11_SEAS.md`, group A.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other's, even up to a shift of the tape. But it is proved that the two halt together or not at all: the part of the tape left of a fixed cell (the long growing block and the short block that holds the one extra word) answers every visit of the head in the same way in both runs, whatever the rest of the tape does (Lean: `halts_iff_partner`, `holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/Shield.lean`). So these two are one halting question.

- [`1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`](../1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/README.md): rename A→D, B→E, C→C, D→F, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
