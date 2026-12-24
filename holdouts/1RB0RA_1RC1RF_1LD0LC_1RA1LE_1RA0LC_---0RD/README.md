# 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD

bbchallenge id 125786. A bouncer whose right part is the word 1101 repeated, one more copy every sweep; it turns around at the left end on a short control word of blocks 110 and 100110 that keeps changing irregularly and grows very slowly; a block of 150 copies of 1101 stays frozen in between.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1RC | 1RF |
| C | 1LD | 0LC |
| D | 1RA | 1LE |
| E | 1RA | 0LC |
| F | --- | 0RD |

## What it does

Three parts (D at the right end):

    95,631,033    [70-cell control word] (1101)^150 (1011)^5 (0111)^1640 0 D>0
    153,514,749   [84-cell control word] (1101)^150 00 (1110)^3 (1101)^2541 11 0 D>0

- Right part: the word `1101` (in its rotations), one more copy per sweep (+300 copies between samples 300 sweeps
  apart). A, F and B cross it whole (`lean/Rules.lean`, kernel): `A> (0111)^n -> (1110)^n A>`,
  `F> (1101)^n -> (1011)^n F>`, `B> (1110)^n -> (1101)^n B>`.
- A frozen block of 150 copies of `1101`, laid down early.
- A control word at the left end, built of `110`, `100110`, `1 00`, `101`. It is rewritten at every turn, wanders
  between 47 and 115 cells in the first 5.5e8 steps, and grows very slowly.

Over the first 2e9 steps the control word takes 19,905 distinct values in 19,908 sweeps, none longer than 111
cells (trusted count).

## The control word is a counter, not a cycle (24 December 2026)

Item 16 of the 24 December brainstorm asked whether the control word repeats (a translated cycle that the late-cycler
sweep missed). It does not. It is a binary counter, and the rest of the tape is built from two more counting devices.
Everything in this section is measured on runs, not proved; scripts in `py/counter/`.

**The usual form of the tape**, each time the head (state D) reaches a new cell on the right:

    [10110]? d_1 ... d_k  1110 1110 1110  f  (1101)^150 [1]?  0 or 00  (1110)^j  (1101)^n 110  D> 0

- `d_i` is `100110` (digit 0) or `110110` (digit 1), a binary number written most significant digit first; `f` is
  `100` (0) or `110` (1); the frozen block is followed by `1 0` (bit 1) or by `00` (bit 0). The count is
  **Q = 4·(d_1...d_k) + 2·f + (that last bit)**. The optional leading `10110` marks the second half of a width.
- `(1110)^j` is a ternary counter with j digits. Inside a sweep the head bounces between it and the binary counter
  across the frozen block: 3^j bounces, each adding 1 to Q, and then the head gets through to the right part and adds
  one copy of `1101`. So **one sweep is Q → Q + 3^j, n → n + 1**. j was 4 (81 bounces) until sweep 2,571 and has
  been 3 (27 bounces) since.
- Q runs up to 4·2^k − 1 twice for each width k: once without and once with the leading `10110`. Width k lasts about
  2^(k+3)/3^j sweeps, so the control word grows like a logarithm of the step count. That is why 19,905 of the first
  19,908 control words were different.

**The two overflows.**

- With the leading `10110`: Q wraps to a small value, the width becomes k + 1, the marker goes. It costs no more
  than an ordinary sweep.
- Without it: the counter restarts at 0 with the marker added, and the head starts turning copies of `1101` at the
  left of the frozen block into a second ternary counter that gains a digit each time it overflows (27, then 81, then
  243 bounces, ...), while the binary counter counts those bounces. When the binary counter has counted about
  2^k/9 of them the ternary digits are unwound again, the frozen block is whole and Q is a small number. This
  excursion costs about 78·2^k steps and reaches a depth of about 0.63·k + 1 blocks into the frozen block
  (width 13: 9 blocks, width 18: 11, width 24: 16).
- For some widths (5, 14 and 22 among 3 to 29) the unwinding fails and a marker `000` runs to the right through
  the whole frozen block, one block for each bounce. Width 5 is how the frozen block was made: at step 96,697 the right
  part had 148 copies and the marker turned all of them into the block. At widths 14 and 22 the marker crossed the
  block and was taken up by the ternary counter on its right. What that does depends on where that counter stands:
  out of the 162 starting positions tried for width 14 with j = 4, 153 leave the form unchanged, 6 turn j = 4 into
  j = 3 (the real run did this, at sweep 2,571) and 3 leave a different stable form in which one ternary digit is damaged.

**Checked.** `hybrid.py` skips the ordinary sweeps by the rule above and replays only the overflow sweeps cell by
cell. It gives the same sweep number, width and Q as the direct run at every overflow of the first 10^11 steps
(156,070 sweeps, widths 8 to 19, no halt), and continues through width 29 (4.8·10^8 sweeps, about 9·10^17 steps of the
machine): no halt, frozen block 150, j = 3, one more runaway marker at width 22 that left the form unchanged after
five sweeps. Table: `py/counter/overflows.txt`.

**Why this does not decide the machine.**

1. The excursion needs about 0.63·k blocks of the frozen block and the block has 150. Near width 235, about 10^140
   steps in, the excursion will reach the end of the block. With made-up short blocks this is easy to reach, and
   then the tape leaves the usual form: with a block of 8 and width 16 the marker ran through the ternary counter and the
   whole right part, as it did at step 96,697 (`probe.py 16 8 4 1`).
2. Which widths give a runaway marker looks like a question about the ternary digits of a number near 2^k/9 (the
   state of the growing ternary counter when the binary counter fills up). No rule for it is known yet.
3. No halt was seen in any replay, but a halt needs only `0 1 0` in front of A (`lean/Route.lean`), and the collisions
   after a runaway marker have not been classified.

So the machine is a binary counter driving a growing ternary counter, with rare events that rebuild the tape. The
next step is an exact rule for the excursion (the binary count against the growing ternary count, and the unwinding),
so that the overflow can be computed without replaying 78·2^k steps; with it one could say which widths run away and
follow the machine past width 235.

Reproduce:

```sh
cd holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/py/counter
gcc -O3 -o sweeplog sweeplog.c && gcc -O3 -o gsim gsim.c
./sweeplog 2000000000 > sweeps.txt                 # one line per sweep
python3 hybrid.py "$(awk '$1==1080653{print $2}' sweeps.txt)0" 22   # jump-ahead run to width 22, about 1 minute
python3 probe.py 14        # one overflow with a runaway marker (depth 149)
python3 probe.py 16 8 4 1  # a frozen block that is too short
```

## Status

Open. Kernel: halting configurations, no halt in 10^4 steps (10^7 native), the three crossing rules. Halting needs F
to read a 0 (F is entered from B1, at the control word). CTL (K = 2..5) and NGramCPS (widths 2-8, -H, -U) fail.

## For later

The control word is the whole question. Next: record its sequence at each turn (it is short, so a dictionary of the
words seen, and their successors, is cheap), look for a counter structure (blocks 110 vs 100110 look like digits),
and try a CTL restricted to the left part with the right part abstracted as `(1101)^*`. Possibly tractable.

## Reproduce

```sh
./tmrun 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD 600000000 at D R 100000000 | awk 'NR%300==0'
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/lean/check.sh
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 15, history 2 up to width 13, history 3 up to width 13, LRU history up to width 15 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/explainer.html`](../../pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/explainer.html)
- [`pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/proof-status.html`](../../pages/holdouts/1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`](../1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E
- [`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`](../1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B

<!-- end of related machines -->
