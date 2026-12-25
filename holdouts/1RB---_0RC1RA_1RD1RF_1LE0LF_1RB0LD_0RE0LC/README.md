# 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC

bbchallenge id 87823.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0RC | 1RA |
| C | 1RD | 1RF |
| D | 1LE | 0LF |
| E | 1RB | 0LD |
| F | 0RE | 0LC |

## Status

**Open.** The counter passes are described and checked against the simulator over 10^8 steps (`py/passes.py`); the
rare rebuilds of the left part are overflows of the counter (8 December 2026, below). No decision. No halt in
2·10^10 steps.

**The group pass (8 December 2026).** This table is the table of
[`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](../1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/README.md) with its state B
renamed D, and the group pass written out and proved there (`pass_sound`, kernel) covers this machine's passes: 18,306
of the 18,312 passes up to 2·10^9 steps follow it (`group_pass.py 2e9 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC D` in
that folder, trusted); the 6 others are the start and the overflows at steps 194, 527, 2,150, 6,217 and 37,772,736.
At an overflow the carry runs off the top digit, the whole tape is converted into another period, and the counter
runs again over the converted tape (a counter of counters); the visits to the left end in between are ordinary
turns at the blank. The overflow pass and the moves after it are proved too (25 December 2026, below).
The excursions are studied on the other machine's page: there the tape right of the groups is a stack of layers
(front word, converted counter, frozen front words) with few words and never `11` or `0000` in a screen
(`py/old_tape_screen.py` there, trusted); a closed set for nested excursions is not found yet.

## What it does

Look at the tape every time the head, in state D, stands on the blank cell just right of it, and read it in two-cell
symbols P = `01`, Q = `11`, aligned to the right end. Group the symbols as P^p Q^q, written `p.q`. The right part of
the tape is then

`... digit W^n digit W^n ... digit W^n end`

with the background word W = `2.2` (`01011111`), the four digit values a = `2.5`, b = `2.1`, c = `3.4`, d = `4.3`,
and end = `1.0` or `3.0` (alternating). One pass (the head runs left in a zigzag, turns, and runs back to the right
end) does this:

- the lowest digit steps a → b → c → d → a;
- a digit steps exactly when the digit to its right made the step d → a or a → b (a carry); the pass ends at the
  first digit whose step is b → c or c → d;
- the W runs change length by at most one per pass; over a full digit cycle a run grows by one, and the runs roughly
  double from one digit to the next (3, 8, 16, 33, 67, 133, 266, 535 at step 2.9·10^7).

So each digit moves half as often as its right neighbour: a binary counter written with four-valued digits.

A carry that leaves the top digit enters an irregular left part with other groups (`2.3`, `2.6`, `3.5`, `6.8`, ...).
Ten times so far (steps 38, 107, 251, 394, 726, 1,603, 1,979, 5,272, 39,576 and 29,787,121) the head went all the way
to the left end of the tape in state C, and the whole tape was rebuilt. After the tenth rebuild the tape is a row of
two-digit counters separated by `2.3` groups (`... 2.3 W^68 b W^67 b W^405 ...`), and new `2.3` groups are born at the
right end and travel left; the passes there follow further rules that were not derived. No eleventh visit to the left
end happens before step 2·10^10.

The machine halts only if state B reads `1 1` (possibly after some `1 0` pairs), which would have to happen in one
of the irregular parts; in the counter passes it does not.

## The counter rules of a relative hold here (25 December 2026)

This machine follows the seven-state table of [`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](../1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/README.md) (`lean/Union.lean` there), started in state E, step for step until that table stops. So the counter rules proved there (one pass, every move of an overflow excursion, no stop between overflows) hold for this machine too. Lean (`lean/Link.lean` and `lean/Start.lean` there, kernel) proves:

- where the table stops, exactly one of this machine and `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` halts, and the other goes on;
- neither of the two halts exactly when the table never stops (`neither_halts_E`);
- from blank tape the table reaches a counter frame after 507 steps, and if the counter pass can be repeated for ever from there, neither of the two halts (`never_halt_E`).

Whether the pass can be repeated for ever is open. A compiled copy of it ran 600,000,000 passes, about 2.2·10^18 steps, and met no move outside the proved list. The table there gives the names of the states and the four machines.

## Results

- `py/passes.py [STEPS]`: checks the digit rule at every pass against `tools/c/tmrun` (10^8 steps: 4,133 passes, 2,480
  of them in the regular form, all following the rule; the others have no digit right of the last other group) and
  lists the visits to the left end (trusted).
- `./tmrun M 20000000000 at C L 100`: the ten visits to the left end, none between 29,787,121 and 2·10^10 (trusted).
- Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.

## For later

The whole pass is a finite-state rewriting of the P/Q word (once right to left, once left to right). Deriving that
transducer exactly (including the groups `2.3`, `3.5`, `2.6`, `6.8` and the ends `4.0`) is the next step; a nonhalting
proof then needs a description of all tapes that the rebuilds can produce.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.029; right: sqrt,
exponent 0.522). After 1,000,000,000 steps: 52,296 cells visited (37 left of the
start, 38,610 right), 37,690 ones.

- right, step 970,815,087: `1^7 0 1 0 1 0 1 0 1 0 1^5 0 1 0 1^3 0 1 0 1 0 1^5 0 1 0 1^3 0 1 0 1 0 1^5 0 1 0 1 0 1^13 0 1 0 1 0 1 0 1^7 0 1 0 1^3 0 1 0 1^3 0 1 0 1^7 0 1 0 1^7 0 1 0 1 0 1^9 0 1 0 1^7 0 1 0 1^3 0 1 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1 0 1^3 0 1 0 1^5 0 1 0 1^5 0 1 0 1^3 0 1 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1 0 1^7 0 1 0 1^5`
- right, step 986,487,677: `1^7 0 1 0 1 0 1 0 1 0 1^5 0 1 0 1^3 0 1 0 1 0 1^5 0 1 0 1^3 0 1 0 1 0 1^5 0 1 0 1 0 1^13 0 1 0 1 0 1 0 1^7 0 1 0 1^3 0 1 0 1^3 0 1 0 1^7 0 1 0 1^7 0 1 0 1 0 1^9 0 1 0 1^7 0 1 0 1^3 0 1 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1 0 1^3 0 1 0 1^5 0 1 0 1^5 0 1 0 1^3 0 1 0 1^5 0 1 0 1^5 0 1 0 1^5 0 1 0 1^7 0 1 0 1^5`

## The twin tie is the same question (9 December 2026)

The step-for-step tie between 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC and 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA--- (`Twin.lean`) holds under the condition NoBreak. `lean/Detector.lean` pins the
condition down (Lean kernel):

- `noBreak_iff_not_halts_both`: NoBreak holds **exactly when neither machine halts**. Both breaks of the pair are
  halting reads: 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC halts when B reads `1 1`; 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA--- halts when its F reads 1 right after C read 1, i.e. at `C> 1 1`
  in the shared run, where 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC goes on. So NoBreak is not a weaker condition than the problem: it is both machines'
  halting questions at once, and a halt of one does not carry over to the other.
- `noBreak_iff_det`: NoBreak holds exactly when the 7-state machine `1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE---` never halts (state F split: G is F entered
  from C reading 1). It halts at the first break.

Accelerated run of that detector: no halt in 10^54 steps (`python3 tools/py/bbtools/regaccel.py 1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE--- 8 1500 mirror`,
trusted), so the two machines run step for step, and neither halts, at least that long.

Tried and not found: a local refutation of either break (backward reasoning from `C> 1 1` and from `B> 1 1` in either
table does not close within depth 40), and a local link after a break (from 3,000 random finite tapes, the machine that
survives a break runs on for 10^6 steps in about 30% of cases, so the halt of one is not followed by the other's in
general).

## Pages

- [`pages/holdouts/1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/explainer.html`](../../pages/holdouts/1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/explainer.html)
- [`pages/holdouts/1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/proof-status.html`](../../pages/holdouts/1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same run as [`1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`](../1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---/README.md) (observed, not proved).** At every one of the first 10^7 steps from blank tape the two machines have the same tape and the head on the same cell. Their tables differ, and no renaming of the states turns one into the other. While they run, the states pair up as A–A, B–B, C–C, D–D, E–A, F–E, F–F (this machine first), which is not one to one. Transitions not used in these steps: this machine never uses A1 and the other never uses F1. Lean proves (`lean/Twin.lean` here, `lock_or_break`, `not_halts_of_noBreak`) that the two runs have the same tape, the same head position and paired states up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](../1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/README.md): rename A→E, B→D, C→A, D→B, E→C, F→F; it is this table started in state C

<!-- end of related machines -->
