# 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB

bbchallenge id 164326. A marker 0 drifts left through a long alternating sea while a counter at the left end, written in pieces <code>1110</code>, counts the sweeps; when the marker reaches the far end the sea is reset, a little longer.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 0LC | 0RA |
| C | 1LE | 1LD |
| D | 0LE | --- |
| E | 1LF | 0LC |
| F | 1RA | 1LB |

## What it does

Stop the run when the head reaches a new cell (`a = 10`):

    94,109,254  B>0 1^2 a 1^2 a 1^2 a 1^2 a^2 1^2 a^24 1^2 a^643 0 a^362
    94,966,670  B>0 1^2 a 1^2 a 1^2 a 1^2 a 1 a^1034
    94,968,812  a 0 a^2 0^2 a 0^2 a 0^2 a 0^2 a 0^2 a^1033 1 B>0        (right end)
    95,857,069  B>0 1^2 a^2 1^2 a 1^2 a 1^2 a 1^2 a 1^2 a^791 0 a^243
    97,110,957  B>0 1^2 a 1^2 a^2 1^2 a 1^2 a 1^2 a 1^2 a 1^2 a^62 0 a^972

A marker 0 in an alternating sea `a^x 0 a^y` moves left; a counter of pieces `1^2 a^k` at the left end grows only
when it gains a piece, and between left growths x fell by 243 (79 times), 81 (70), 27 (34), 9 (8), 729 (6) in the first
10^8 steps, with 143 resets. The sweep counter of `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`, mirrored.

## Halting

D1 halts; D is entered only from C1 (`1LD`), so a halt needs `1 C>1`. In the first 10^8 steps D was entered
74,578 times, always on a 0 (`c/sstat.c`). Open.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. C: no halt in 10^9 steps (`tools/c/triage.c`) and in 10^15 steps (`c/mrun.c`, exact macro simulation). The structure described here is observed, not proved.

## First look

Growth class **power/power** (left: power, exponent 0.345; right: power,
exponent 0.298). After 1,000,000,000 steps: 4,657 cells visited (3,548 left of the
start, 252 right), 2,326 ones.

- left, step 967,979,530: `B>0 1^2 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- left, step 985,355,520: `B>0 1^3 0 1^3 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 977,920,311: `1 0^2 1 0 1 0^3 1 0^3 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `
- right, step 999,091,125: `1 0^2 1^2 0^3 1 0^2 1 0^3 1 0^3 1 0 1 0^6 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `




## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 2.89x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 4 checkpoints, the last at 1.00x10^9 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB 400
```

## Pages

- [`pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/explainer.html`](../../pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/explainer.html)
- [`pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/proof-status.html`](../../pages/holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/proof-status.html)




## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/lean/check.sh
gcc -O2 -o mrun holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/c/mrun.c && ./mrun 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB 2 1000000000000000
gcc -O2 -I tools/c -o sstat holdouts/1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/c/sstat.c && ./sstat 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB 100000000
```

## Sweeps, digits and a FAR attempt (14 December 2026)

Observed, not proved (C simulation from blank tape; `a` = `10`, `aK` = `(10)^K`). Snapshots 97 steps apart near step 4·10^6:

    B:  a1 0 a2 00 a2 00 a1 1 a1 0 a2 00 a21 0 a1 0 a53 1 [B]  a236 0 a44
    E:  a1 0 a2 00 a2 00 a1 1 a1 0 a2 00 a21 0 a1 0 a283  [E] 1 a5 0 a45
    B:  a1 0 a2 00 a2 00 a1 1 a1 0 a1 1 a1 0 a22 00 a7 1 [B]  a281 0 a45

- **Sweeps.** The tape is a counter, a sea `a^x`, a marker `0` and a sea `a^y`. The head runs A/B to the right across the
  whole sea to the marker and C/E back to the counter; each such sweep moves the marker one pair left (x - 1, y + 1) and
  adds one to the counter.
- **Digits.** Read at the moments B bounces at the marker, the counter is `100` followed by digits
  `a^k 1000`, `a^k 1100`, `a^k 0100` (values 0, 1, 2) with a width k >= 0 of their own; the low digit cycles 0, 1, 2 and
  carries left, and an all-2 counter rolls over to all 0 with one more digit, as BEC's `find3ary.py` found. 92% of the
  687,597 marker events of a run from blank tape (15 minutes of C simulation) parse this way; the rest are mid-carry or mid-reset.
- **Rounds.** When x reaches 0 the marker runs into the counter; the counter is rewritten into all-0 digits of new
  widths (`100 a2 00 a13 00 a37 1[B]` at step 10,189), and the next round starts with x about the old y.
- **Right of the head** the tape is always `H (A S)* A` then blanks, with `A = (10)^k`, k >= 1, `S` in {`0`, `1`,
  `11`} and `H` one of 11 short words (`''`, `0`, `00`, `000`, `001`, `0011`, `01`, `011`, `1`, `11`, `111`): every
  configuration of the first 10^8 steps (`c/rwords.c`), and every one of 100 runs restarted from real configurations
  with the sea lengths changed by up to 3 on both sides (`far/perturb.cpp`). None of 300 such perturbed runs halted
  within 2·10^7 steps.

**FAR does not close with this grammar** (busycoq's FAR: the left of the head exact, the right abstracted by a DFA;
`far/mkdfa5.py`, `far/chk.cpp`). Every variant tried fails within a few thousand events: the grammar as is; with sea
lengths counted exactly up to 32; with the number of separators counted up to 16; with the right word exact up to 16
cells; and the mirrored version on the left words (`H (A S)* A T`, 10 separators). The reason is visible without FAR:
FAR may replace the right part by any word of the same DFA class whenever the head moves right, and
`far/reswap.cpp` shows that doing this at random times (every ~50 steps) makes the machine leave the grammar in 153 of 200
runs with the 13-state DFA and halt in 18 of 1,000 runs with a 210-state refinement. So a FAR certificate needs a DFA that ties the marker
and the counter together, which is the arithmetic of the rounds, not a token grammar.

**Not the T45 clock.** Brainstorm item 24 asked whether the clock lemma of `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`
(three transitions away: A1, B1, F1) ports. It does not: that lemma is about B-calls that return in E and letters
`1 x 1^(2j-1) 0` of a doubling gear, and here B1 = `0RA` and F1 = `1LB` give a sweep counter with no such calls.

## Later

- Decode the left counter exactly and compare with `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`.
- Accelerate the sweeps of a round to run far beyond 10^15.
- BECv1 and IndBEC (5 December 2026): BECv1 fails at its binary carry rules (`HL2`, `HL4`, `HE0`) for this table, and no
  binary counter of that shape exists here. The time limit was its start goal simulating forever. The counter is ternary
  and matches the four digit rules of IndBEC's `side_3ary_Pos_inc_rule`, but it wraps from `T d2^k` to `T d0^(k+1)`, so the
  rule's top-end clauses fail. See [`tools/busycoq_templates/bec/`](../../tools/busycoq_templates/bec/README.md).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`](../1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md): rename A→D, B→E, C→A, D→F, E→B, F→C and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](../1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
