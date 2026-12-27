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

**27 December 2026.** No halt in the first 10^5000 steps (Lean, `native_decide`). This machine is the table of `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` started in C, seen in a mirror. That folder has the
proved rules of the table and a proved program for whole groups of equal blocks, which runs all three machines of the
table (`C_200` and `C_5000`; see "A program for whole groups of runs" in
[its README](../1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/README.md)). The known way to a halt gets ever less likely there. The machine is still open.

**25 December 2026.** The table is 18 turn rules with one halting pattern (section "Turn rules"), and closed sets defined by short neighbouring pieces of tape are excluded for the settings tested there. The machine is still open.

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
- 16,240 random lists of whole blocks (sizes 1 to 60, 1 to 6 blocks, the right ends of the real run) did not halt: 16,000 of them ran for 3·10^6 steps and 240 for 5·10^8. An aimed search does find lists that halt, see "Lists of whole blocks that halt".
- But one tape made by changing the run lengths of a real snapshot does halt (among the changed lengths, a block split twice reads `x^18 0 x^21 y^8 010110110` where the run has `x^18 0 x^188 y^8 010110110`; it halts after 731,382 steps). So the shape of the tape alone does not exclude a halt: a proof has to carry some arithmetic of the split blocks.
- A closed-set search over single steps with nested repeats (a word repeated at least T times, words may contain repeats) halts in the abstraction for T = 2, 3, 4, 5 and 8, and did not close for T = 10 and T = 14 within 1.4·10^8 configurations (scripts in the project notes, folder `bare-bouncers`).

**Later the same day: what a closed set would have to look like.** Observed, nothing proved; scripts and logs are in the project notes, folder `bare-bouncers`.

- *A pass is a one-way transducer.* Between two resets (the budget is empty, the tape starts `0 M`) the front only moves right: it reads the tape to its right through a bounded window and leaves x and M behind. A reset cuts the pass where the budget ends, and the next pass starts over from the left. Resets are rare: 13 in 4·10^10 steps (10 and 11 for the two other start states).
- *The list at a reset is a stack of generations*, for example at step 10,945,017,302: `29691 | 14891 y^2064 T 1191 | 1191 ×3 | 736 | 241 ×52 | 116 y^24 T 51 | 51 ×319 | 11 | 21 | 13 ×430 | 1 y^4` (numbers are x blocks, T = `010110110`). Between two generations sits one block that the cut left half converted.
- *Cuts look harmless.* Half-converted blocks of every small size, re-entered by the next pass, never halt (11,056 synthetic tapes of five shapes, 2·10^6 to 3·10^6 steps each). Runs from clean lists in which the budget is cut down to 1 to 3 words at random visits never halt either (1,617 runs, 2,425,500 visits, 13,593 cuts).
- *The altered tape that halts is not reachable by cuts.* Its block `x^18 0 x^21 y^8 T` would need an x run of 29 before the pass entered it; by the rule table a cut leaves 21 + 5j words there. The halt comes several passes later. So the lengths of the written runs modulo 5 matter, and a regular invariant has to count modulo 5.
- *No closed set yet.* Four heuristic searches at visit level (whole tapes with run lengths cut off; the front block exact and the rest a set of piece types; the same with pieces cut at every run; the same with "which piece may follow which") find no halt once runs of 12 or more are kept modulo 10, and the set of piece types stops growing at about 106 to 150, but the number of states keeps growing in each of them (more than 200,000). With runs cut off at 3 the searches do halt, through blocks shorter than any real one.

Next: see "Turn rules" below.

## Lists of whole blocks that halt (25 December 2026)

Write `[n1 n2 .. nk]` for the visit tape `0 x^n1 M x^n2 M .. x^nk M` followed by a right end of the real run. A search
that keeps every list whose run shows a new neighbourhood of the head (state and 15 cells), and changes those lists
further, finds halts in about a minute:

| list | right end | halts after |
|---|---|---|
| `[13 3 11 4]` | `010101101` | 72,321 steps |
| `[18 9 21 9]` | `010101101` | 269,385 steps |
| `[28 9 21 9]` | `M 1 y^4` | 285,059 steps |

So a list being made of whole blocks does not exclude a halt, also when no block is short. The sizes matter:

- *Of the 28,561 lists of four blocks of sizes 9 to 21 with the right end `010101101`, exactly 13 halt within 300,000 steps: `[n 9 21 9]` for every n
  from 9 to 21* (`c/block_lists.c`, exhaustive).
- With all sizes at least 10, no halt in 69,700 lists of the search (up to 14 blocks, 5·10^5 to 1.5·10^6 steps each).
- With only sizes 11, 13, 20, 21, 44, 51, 86, 116, 206 and 241, no halt in 3,186 lists of 4·10^6 steps.
- The real run makes no short blocks: in the first 1.3·10^9 steps the whole blocks below 400 that stand on the tape at a
  visit have the sizes 13, 20, 44, 51, 86, 206, 241 (11, 13, 21, 31, 51, 53, 91, 116, 141, 241, 251 for start B; 13, 31,
  44, 51, 138, 141, 241 for start E).

So the claim that fits all data is now: a list of whole blocks of size at least 10 never halts. A size of 9 or less has to be excluded by
the invariant, for example through the ways a block can be made. All of this is computation, nothing is proved.

    gcc -O3 -o block_lists c/block_lists.c
    ./block_lists 1000000 one 2 18 9 21 9
    ./block_lists 300000 all 2 4 9 21 0 1      # the 28,561 lists, a few minutes

## Turn rules (25 December 2026)

Inside one visit the head may turn around several times, so the table above is itself made of smaller steps. Write `C<` for the head moving left in state C (the cell it reads is the last cell of the word on its left) and `A>`, `B>`, `E>` for the head moving right. Then the whole transition table is 18 rewrite rules, found by trying every word (`py/bounce_rules.py`):

| moving left | moving right |
|---|---|
| `100 C<` → `C< 011` | `A> 0` → `1 B>` |
| `1001 C<` → `C< 0101` | `A> 1` → `C< 0` |
| `10 C<` → `01 B>` | `B> 10` → `00 E>`, `B> 11` → `00 A>` |
| `000 C<` → `100 A>` | `1 B> 0` → `C< 01` |
| `101 C<` → `001 E>` | `0 B> 00` → `100 E>`, `0 B> 01` → `100 A>` |
| `0001 C<` → `1001 E>` | `E> 1` → `1 E>`, `1 E> 0` → `00 A>` |
| `11 C<` → **halt** | `00 E> 0` → `100 A>`, `10 E> 0` → `C< 011` |

- **Crossing a block.** `A> 011` → `100 A>` and `100 C<` → `C< 011`: going right the head turns every x into `100`, coming back it restores it. Everything else is a turn.
- **The only way to halt** is `11 C<`: the left-moving head meets two ones.
- **How close the real runs come.** In 5·10^9 steps from each of the three start states, `E>` after a 0 reads at most two ones before the next 0, and after a 1 it reads none (observed, not proved).
- **Inner bounces.** Behind a short block (`x^c 010101101 x^j` with j < 7) the head turns several times at a barrier inside the tape before the visit ends (seen in three examples). So a visit is not a step with a bounded window. The front `x^c 010101101 x^j 0 y^k` (j = 0 to 6, k = 0 to 16, three continuations) never halts and settles into a regular pattern in k.

Checked: 20,527 rule applications on random tapes agree with direct simulation in head, tape and step count, and all 18 rules occur (trusted computation, not proved in Lean).

**A closed-set search at the visit level did not close.** It saturates one automaton under the visit rules and splits only the states that lead to a failure. After 26 to 43 rounds in four settings (up to 857 splits and 23,000 states) new failures still appeared at a steady rate. Most were visits with long inner bounces, which that search cannot represent; the halting ones could all be blamed on merged states, so none is known to be real.

**The same search with the turn rules as steps** keeps the tape on both sides of the head, starts coarse, and replays every false halt against the real run to find what to split. It refines without getting stuck, but with twelve settings for the block lengths (exact below K = 2 to 12, then modulo m = 1, 3, 5 or 10) none closed.

**Why: short pieces of tape do not carry enough.** Take any closed set of tapes that contains the run and is defined by which pieces of d consecutive symbols may occur at a visit (symbols 0, 1 and x^k, with k exact below K and then modulo m). `py/local_closure.cpp` builds tapes that must lie in every such set, and some of them halt:

| start | K, m | d | tapes | halt | pieces found |
|---|---|---|---|---|---|
| A | 4, 3 | 8 | 2,000 | 14 | 42,460 |
| B | 4, 3 | 8 | 2,000 | 10 | 45,498 |
| E | 4, 3 | 8 | 2,000 | 48 | 39,543 |
| A | 4, 3 | 15 | 5,000 | 9 | 259,302 |
| A | 4, 5 | 15 | 42,747 | 118 | 1,922,233 |
| A | 4, 15 | 15 | 45,991 | 19 | 3,369,118 |
| A | 14, 10 | 15 | 39,363 | 46 | 4,202,143 |
| A | 8, 15 | 25 | 44,968 | 0 | 4,206,317 (still growing) |

So for those settings no closed set of this kind exists with pieces of up to d symbols; one halting tape is enough to show it, and those of the first four rows were re-run with a separate simulator (trusted computation, not proved in Lean). This also covers the twelve searches: the row 14, 10 is finer than all their settings with m = 1, 5 or 10, the row 4, 3 finer than those with m = 3, and all but one of them (K = 2, m = 1) had split no deeper than 11 symbols. The last row shows no halt, but its set of pieces was still growing, so it is no evidence that one closes. The first four rows are repeated by `./local_closure K m d start tapes 1`; the others come from an earlier version with a time limit.

What stays open is a set that remembers something about the whole list of blocks rather than about neighbours, for example the budget at the left end against the block that the front is converting. No decision.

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
