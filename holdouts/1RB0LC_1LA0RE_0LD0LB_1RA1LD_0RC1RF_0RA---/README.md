# 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---

bbchallenge id 67956.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LA | 0RE |
| C | 0LD | 0LB |
| D | 1RA | 1LD |
| E | 0RC | 1RF |
| F | 0RA | --- |

## Status

**27 December 2026.** No halt in the first 10^5000 steps (Lean, `native_decide`). This machine is the table of `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` started in B. That folder has the
proved rules of the table and a proved program for whole groups of equal blocks, which runs all three machines of the
table (`B_200` and `B_5000`; see "A program for whole groups of runs" in
[its README](../1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/README.md)). The known way to a halt gets ever less likely there. The machine is still open.

**7 December 2026.** This table is the mirror image of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---, started in that machine's state B. Its run follows the same level map (described there), and the mirrored load step is a kernel-checked rule (`lean/Rules.lean`). The machine is still open.

**Open.** The macro structure below is read off long runs (heuristic: not yet stated as rules or proved); no
decision. Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.

## What it does

The tape is a sequence of units. At level 1 the unit is `U = (010)^17 (100)^16 1` (100 cells); at level 2
`V = (010)^55 (100)^54 1` (328 cells); a level-3 block `(010)^1016 (100)^1015 1` also appears. In one phase the head
consumes a reservoir `(010)^n` at the right end, about 6.5 copies per left-end visit, and emits one U at the left every
few visits (`U^2 ... (010)^113`, `U^6 ... (100)^78`, `U^11 ... (100)^11`); when the reservoir is gone the next level is
rearranged (`V^12` blocks, a new reservoir) and the emission starts over. Unit sizes grow by about ×3 per level
(17 → 55), so this is a hierarchy of counters. The halt is F1.

## For later

Prove the one-level rule (a reservoir of n gives about n/6.5 units U), then the level-to-level step; whether the
hierarchy is regular decides it.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.438; right: sqrt,
exponent 0.603). After 1,000,000,000 steps: 84,949 cells visited (2,283 left of the
start, 62,592 right), 45,874 ones.

- right, step 969,924,486: `0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 `
- right, step 985,637,609: `0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1^2 0 1^2 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 6.88x10^16 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.22x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 1,528 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA--- 400
```

## Map (7 December 2026)

Renaming A→B, B→A, C→E, D→C, E→D, F→F and exchanging left and right turns 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- into this table, so this run is that table started in state B (seen from the other side). The level map described in [its README](../1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md) applies: `PREFIX=001010110110 python3 holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/py/levels.py --start B` shows resets with blocks 13, 51, 241, 1191 and 5941.

The mirrored load step is proved: `load` in `lean/Rules.lean`, `L 011011010 (101)^y+1 (110)^x+1 E> 0 0^inf` → `L 011011010 (101)^y (110)^x+4 E> 0 0^inf` in 16x+52 steps. The rest of the map is observed. No decision.

## Visit rules (24 December 2026)

This run is the mirror image of the transition table of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- started in its state B. Read from this machine's right end, the run follows the same ten local rewrite rules as that machine (one word of a block eaten per two visits, 5 new words for it, blocks of 13 appended at the far end); the table and what it means for a decision are in the section "Visit rules" of [its README](../1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md). Checked against direct simulation: `python3 holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/py/visit_rules.py 3e9 --start B` finds that 38,734 of 38,739 visits follow the table and no rule predicts a wrong tape (trusted computation, nothing proved). No decision.

## Pages

- [`pages/holdouts/1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/explainer.html`](../../pages/holdouts/1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/explainer.html)
- [`pages/holdouts/1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/proof-status.html`](../../pages/holdouts/1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/lean/check.sh
```

The rules in `lean/Rules.lean` are written by `python3 holdouts/1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/py/rules.py`.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`](../1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md): rename A→B, B→A, C→D, D→E, E→C, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`](../1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F; it is this table started in state D

<!-- end of related machines -->
