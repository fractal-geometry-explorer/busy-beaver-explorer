# 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---

bbchallenge id 126204.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LA | 0RD |
| C | 0LD | 1LF |
| D | 0RE | 0RA |
| E | 1LB | 1RE |
| F | 0LB | --- |

## Status

**24 December 2026.** The run is now an exact table of ten local rewrite rules at the visits to the left end (section "Visit rules"), checked against simulation and shared with the two other holdouts of this transition table. The machine is still open.

**7 December 2026.** The layers are now a level map (`py/levels.py`, below), and its load step is a kernel-checked rule (`lean/Rules.lean`). The machine is still open.

**Open.** The macro structure below is read off long runs (heuristic: not yet stated as rules or proved); no
decision. Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.

## What it does

Near the left end the tape is a stack of segments `(011)^k`, separated by the marker `(01)^3 10110` (with variants
`(101)^j 010110110`). Watching the left-end visits: in one phase the head converts the first segment into `(110)`
words, three for each `(011)` it removes (`(110)^1050 (011)^842` → `(110)^1459 1^3 (011)^705` → `(110)^1869
(011)^569`: +409, −136.5 per visit); in the other phase the first segment counts down by 4 per visit while the next
one counts up. Each layer is built from the one before it by a factor of about 3 (segments of 13, then 44 and 51,
later 646 and 1115), which is a ternary counter-like hierarchy. The halt is F1.

## For later

State the two phases as rules with the segment lengths as parameters, and the layer-to-layer map; if it is a
clean ×3 recursion, nonhalting may follow by induction on the layer.

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.451; right: fixed,
exponent 1.091). After 1,000,000,000 steps: 62,238 cells visited (44,792 left of the
start, 5,553 right), 34,910 ones.

- left, step 970,392,602: `C>0 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 `
- left, step 986,140,655: `C>0 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 6.32x10^13 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.09x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 925 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- 400
```

## Map (7 December 2026)

At each reset (the head back at the left end) the tape is a list of blocks; `py/levels.py` prints them and runs the model below.

- **Load:** each `101` unit is turned into three `011` units, x = 3·n1 + 7. Proved: `load` in `lean/Rules.lean`, `0^inf C> 0 (011)^x+1 (101)^y+1 010110110 R` → `0^inf C> 0 (011)^x+4 (101)^y 010110110 R` in 16x+52 steps.
- **Convert:** a block y becomes 5y − 14 at a cost of 2y − 7. The ladder 13 → 51 → 241 → 1191 → 5941 → 29691 is exact (and 44 → 206).
- **Append:** the rest of the budget adds blocks 11 and 21, then one 13 per 6.
- **Split:** a block the budget runs out in (`m T r`) merges with the next block n at the following pass, as m + r + n − 64 (646 T108 241 became 4642).

On 3·10^9 steps the model agrees on the first blocks at 4 of 9 resets, and the large late resets match; the run to 1.1·10^10 steps reaches 29691. Observed, not proved. No decision.

The same table, mirrored and started in state B, is 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---; `py/levels.py --start B` shows its resets climbing the same ladder.

## Visit rules (24 December 2026)

The level map above is the average effect of a much smaller exact table. Write x = `011`, y = `101`, M = `01010110110`. A *visit* is a moment when the head, in state C, stands on a new blank cell at the left end. At a visit the tape is `0 x^a ...`; the *first front* is the first place after a prefix `(x* M)* x^c` that is neither an x nor an M. Every visit removes one x at the far left and makes one local rewrite at the first front:

| rule | at the front | becomes |
|---|---|---|
| B | `x^c 1…` (the front reads `101`, `1101`, `10011` or a last `1`) | `x^(c+2) 0…` |
| A | `x^c 001` | `x^(c+3)` |
| G | `x^c 0 101101` | `x^(c+4) 0` |
| K | `x^c 0001` | `x^(c+2) 0101` |
| F1 | `x^c 010 011` | `x^(c+1) 010 101101` |
| F2 | `x^c 010 101101 x^7` | `x^c M 1 y^8` |
| R1 | `x^c` at the right end | `x^(c+2) 01` |
| R2 | `x^c 01` at the right end | `x^(c+1) 010 101101` |
| R3 | `x^c 010 101101` at the right end | `x^c M 1 y^4` |

When no x is left at the far left (the tape starts `0 M x^n M`), M becomes `x^2 0` and two front steps are made beyond the block `x^n` (rule S).

What the table says:

- **One mechanism, two speeds.** Unconverted material is a run of y words. B flips the first bit of the next word and A deletes it: one word per two visits, 5 new x. When the front is inside the first block, the two visits take 2 of those 5 away, which is the "load" (3 for 1, proved in `lean/Rules.lean`); at an inner front it is the "convert" of the level map. The words `x^b M` and `y^b 010110110` of the older description are the same bits read in two phases.
- **The ladder.** A block `x^n M` costs F1, F2, B, four G, then n − 8 pairs A B, then A and G: 2n − 7 visits, and leaves 5n − 14.
- **The right end.** R1, R2, R3 and three more steps (B, G, G) append a block of 13 every 6 visits.
- **Where the odd sizes come from.** The rules are local, so they also apply when a block is not closed by an M: when the budget runs out inside a block, or when the front catches the block being built at the right end. That gives the blocks 20, 44, 86, 3340 and so on; no separate "split" or "merge" rule is needed.

Checked against direct simulation by `python3 holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/py/visit_rules.py 3e9` (trusted computation, nothing proved): 42,996 of 43,001 visits follow the table and no rule ever predicts a wrong tape. The same table fits the two other runs of this transition table (`--start B`: 38,734 of 38,739 visits, the mirror image of the run of 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---; `--start E`: 45,855 of 45,856, the mirror image of the run of 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---). So the three holdouts are one rewriting system started from three different tapes.

The visits without a rule are the first few of each run and rare events where a block shorter than 8 meets a front (for start A at steps 22,279, 1,567,767,498 and 1,568,782,259). They are not tabulated yet, and they keep turning up, so the table is not closed.

**What this means for a decision.**

- A census of the tape at every visit of 2·10^10 steps, with run lengths cut off at 3 and equal neighbouring blocks merged, has 502 shapes in 124,703 visits and none new after step 4.2·10^9.
- 16,240 random lists of whole blocks (sizes 1 to 60, 1 to 6 blocks, the right ends of the real run) never halt: 16,000 of them run for 3·10^6 steps and 240 for 5·10^8.
- But one tape made by changing the run lengths of a real snapshot does halt (among the changed lengths, a block split twice reads `x^18 0 x^21 y^8 010110110` where the run has `x^18 0 x^188 y^8 010110110`; it halts after 731,382 steps). So the shape of the tape alone does not exclude a halt: a proof has to carry some arithmetic of the split blocks.
- A closed-set search over single steps with nested repeats (a word repeated at least T times, words may contain repeats) halts in the abstraction for T = 2, 3, 4, 5 and 8, and did not close for T = 10 and T = 14 within 1.4·10^8 configurations (scripts in the project notes, folder `bare-bouncers`).

**Later the same day: what a closed set would have to look like.** Observed, nothing proved; scripts and logs are in the project notes, folder `bare-bouncers`.

- *A pass is a one-way transducer.* Between two resets (the budget is empty, the tape starts `0 M`) the front only moves right: it reads the tape to its right through a bounded window and leaves x and M behind. A reset cuts the pass where the budget ends, and the next pass starts over from the left. Resets are rare: 13 in 4·10^10 steps (10 and 11 for the two other start states).
- *The list at a reset is a stack of generations*, for example at step 10,945,017,302: `29691 | 14891 y^2064 T 1191 | 1191 ×3 | 736 | 241 ×52 | 116 y^24 T 51 | 51 ×319 | 11 | 21 | 13 ×430 | 1 y^4` (numbers are x blocks, T = `010110110`). Between two generations sits one block that the cut left half converted.
- *Cuts look harmless.* Half-converted blocks of every small size, re-entered by the next pass, never halt (11,056 synthetic tapes of five shapes, 2·10^6 to 3·10^6 steps each). Runs from clean lists in which the budget is cut down to 1 to 3 words at random visits never halt either (1,617 runs, 2,425,500 visits, 13,593 cuts).
- *The altered tape that halts is not reachable by cuts.* Its block `x^18 0 x^21 y^8 T` would need an x run of 29 before the pass entered it; by the rule table a cut leaves 21 + 5j words there. The halt comes several passes later. So the lengths of the written runs modulo 5 matter, and a regular invariant has to count modulo 5.
- *No closed set yet.* Four heuristic searches at visit level (whole tapes with run lengths cut off; the front block exact and the rest a set of piece types; the same with pieces cut at every run; the same with "which piece may follow which") find no halt once runs of 12 or more are kept modulo 10, and the set of piece types stops growing at about 106 to 150, but the number of states keeps growing in each of them (more than 200,000). With runs cut off at 3 the searches do halt, through blocks shorter than any real one.

Next: write the front as an explicit finite transducer on the windows that occur (short blocks included), prove it for every context (shift rules over x and M plus a bounded turn), and run a regular-set search (abstract regular model checking, lengths modulo 5) on "transduce and cut anywhere". No decision.

## Pages

- [`pages/holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/explainer.html`](../../pages/holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/explainer.html)
- [`pages/holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/proof-status.html`](../../pages/holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/lean/check.sh
```

The rules in `lean/Rules.lean` are written by `python3 holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/py/rules.py`.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`](../1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/README.md): rename A→B, B→A, C→E, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`](../1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/README.md): rename A→C, B→B, C→E, D→D, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
