# 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---

bbchallenge id 162730, a BB(6) holdout (group G06). **Family: nested multi-level counter on a `110` background (decoded,
not reduced; see "Level rules").**

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LA |
| B | 1RC | 0LD |
| C | 1LB | 0RE |
| D | 0LA | 0LC |
| E | 0RD | 1RF |
| F | 0RB | --- |

## What it does

With t = `110` and the defect D = `0 t^2 1 0 1 0`, the tape is a list of units `t^s D` followed by a reservoir
`t^R 1 1` at the right end.

* **Level 1:** every four sweeps one unit `t^13 D` is added at the left of the active region and the reservoir loses
  six t (1, 1, 3, 1).
  Exactly (`py/level1.py`, direct simulation for n <= 8, r <= 12): with U = `t^13 0 t^2 1 0 1 0` and the left end
  P = `1 0 t 1 0 1 0`, the tape `P U^n t^(r+6) E>` becomes `P U^(n+1) t^r E>` in 972n + 48r + 1014 steps (14 new
  cells on the left, 18 on the right); first at step 6,335 with n = 2, r = 5. Not proved: symtm does not find the
  rule, since a sweep does not cross a unit as a single shift.
* **Higher levels:** when the reservoir is empty, the head eats into the unit to its right and the process restarts
  with longer units: sizes 13, 51, 241, 1191 so far. By step 10⁹ a second background u = `100` appears right of the
  head, in blocks `u^1194 1 0` turned one by one into units `t^1191 D`; the left levels stand still.

| step | tape |
|---|---|
| 12,100 | `0 t^10 D [t^13 D]x3 1^2 >1` |
| 5,089,773 | `1 0 t 1 0 1 0 [t^13 D]x10 t^31 D [t^51 D]x2 t^676 D t^350 1^2 >1` |
| 87,391,760 | `... [t^13 D]x80 t^44 D [t^51 D]x68 t^141 D t^241 D t^241 0 t^2 1 0 1 >1` |
| 10⁹ | `... [t^51 D]x43 ... [t^241 D]x15 t^48 1 t^941 D [t^1191 D]x3 1 >t 0 u^1192 1 0 u^1194 1 0 u^1194 1 0 u^1194 1 0 u^6784 1` |
| 2·10⁹ | `... [t^241 D]x2 t^119 0 t^588 D [t^1191 D]x20 t^391 >0^2 u^357 1` |

## Status

Open. Decoded on 8 December 2026 ("Level rules" below); not reduced. No halt in the first 10^5000 steps (Lean, `native_decide`, 27 December). No halt to 2·10¹⁰ steps (`c/reservoir.c`, width 333,559); Lean (`lean/Blank.lean`): no halt in
10⁷ steps.

## For later

See "Next" at the end of "Level rules".

## Level rules (8 December 2026)

Decoded: the counter is a system of particles in a sea of t = `110`, with fifteen round rules proved in Lean for
every value of their parameters (`lean/Rules.lean`, kernel-checked). Whether it halts is still open: what is missing is the full list of what a marker does when it runs into a frozen wall (the first merge rules are below). The rules also hold with any number of active defects ("Any number of defects" below, `lean/Many.lean`, `lean/ManyRules.lean`).

**Snapshots and rounds.** A snapshot is the tape at a moment when the head, in E, stands on the blank cell right of
it (`E> 0^inf`). The head sweeps left and back once between two snapshots: that is a round. Written with t = `110`
and the defect D = `0 t^2 1 0 1 0`, a snapshot is made of four kinds of objects:

* **defects** D, separating runs of t;
* a **marker**, one cell between two runs, `t^a 1 t^b` or `t^a 0 t^b`;
* the **generator** at the left end, in one of six forms (`1 0 t 1 0 1 0`, `1 0 t^6 1 0 1 0`, `1 0 t^3 1 0 t^2 D`,
  `1 0 t 1 0 t^6 D`, `t^10 D`, `1 0 t^12 D`), one per round;
* the **right end**.

The sweeps turn at the **wall**, which is the rightmost marker, or the generator when there is no marker. Nothing left
of the wall is visited: it is frozen. Right of the wall, the defects are active, and the last run, between the last
active D and the end, is the **reservoir** c.

**Round rules** (`lean/Rules.lean`; each theorem is one statement about every value of the variables and every tape
L on the left):

| rule | from | to | rounds |
|---|---|---|---|
| `drift_one` | `L t^(a+1) 1 t^b D t^(c+2)` | `L t^(a+1) 0 t^(b+2) D t^(c+1)` | 1 |
| `drift_zero` | `L t^(a+1) 0 t^b D t^(c+2)` | `L t^a 1 t^(b+3) D t^(c+1)` | 1 |
| `drift_one_nod` | `L t^(a+1) 1 t^b` | `L t^(a+1) 0 t^(b+1)` | 1 |
| `drift_zero_nod` | `L t^(a+1) 0 t^b` | `L t^a 1 t^(b+2)` | 1 |
| `generator` | `1 0 t 1 0 1 0 t^(x+12) D t^(c+12)` | `1 0 t 1 0 1 0 t^13 D t^(x+12) D t^(c+6)` | 6 |
| `passage` | `L t^(y+8) D 0 t^(b+10) D t^(c+18)` | `L t^y 0 t^18 D t^(b+18) D t^(c+9)` | 9 |
| `passage_nod` | `L t^(y+8) D 0 t^(b+10)` | `L t^y 0 t^18 D t^(b+9)` | 9 |
| `birth_zero` | `L t^(a+1) 0 t^b D t^(z+4) D` | `L t^a 0 t^(b+5) D t^(z+4) 0 t^2` | 1 |
| `birth_one` | `L t^(a+1) 1 t^b D t^(z+4) D` | `L t^a 1 t^(b+5) D t^(z+4) 0 t^2` | 1 |
| `merge_one_one` | `L t^(a+1) 1 1 t^b D t^(c+2)` | `L t^(a+1) 1 0 t^(b+2) D t^(c+1)` | 1 |
| `merge_zero_one` | `L t^(a+1) 0 1 t^b D t^(c+2)` | `L t^(a+1) 0 0 t^(b+2) D t^(c+1)` | 1 |
| `merge_zero_zero` | `L t^(a+1) 0 0 t^b D t^(c+2)` | `L t^(a+1) 1 0 t^(b+2) D t^(c+1)` | 1 |
| `fast` | `L t^(a+2) 1 0 t^b D t^(c+2)` | `L t^a 1 0 t^(b+4) D t^(c+1)` | 1 |
| `fast_end_odd` | `L t^y D t 1 0 t^b D t^(c+4)` | `L t^y 0 t^(b+9) D t^(c+2)` | 2 |
| `fast_end_even` | `L t^y D 1 0 t^(b+8) D t^(c+8)` | `L t^y 0 0 t^8 D t^(b+8) D t^(c+4)` | 4 |

Read as motion, in cells per round: every active D moves right by 6 (2 t), the end by 3, so the reservoir shrinks by
one t per round; the marker moves left by 1.5, eating the frozen run on its left one t every two rounds.

* **Passage.** When the marker reaches a frozen D, it takes 9 rounds to cross it. The D comes out on the right as an
  active D, 18 t from the marker, and the marker goes on 8 t inside the next frozen run.
* **Birth.** When the reservoir is empty, the last active D turns into a new marker `0 t^2` at the end. The head now
  turns there, so the old wall (after two more steps in that round) and everything left of it freeze. The new marker
  starts eating back to the left.
* **Merge.** A marker that reaches a frozen marker (in either phase) becomes the **fast marker** `1 0`, which eats
  2 t per round (`merge_*`, `fast`). When the fast marker reaches the frozen D at the end of its run, the parity of
  the run decides: with one t left the D is destroyed and a slow marker goes on (`fast_end_odd`); with none left the
  D comes out on the right, active, and the wall is again a merge `0 0` (`fast_end_even`). Not yet written as rules:
  a marker reaching the generator (it restarts in the form `1 0 t^x D` with a long first unit, x = 137, 30, ...) or a
  frozen passage. The runs show 48 distinct wall shapes in the first 2·10^13 steps.

**What the counter computes** (from the rules; the step counts are exact in `py/levels/levelsim.py`):

* A frozen run y that the marker crosses completely comes out as an active run of **5y − 14**, after 2y − 7 rounds
  (18 + 5(y − 8) from `passage` and the drift, plus 8 at the next passage).
* The generator makes units of 13, so the unit sizes of the levels are 13, 51, 241, 1191, 5941, 29691, ...,
  s_k = (19·5^k + 7)/2. A run left partly eaten by a frozen marker starts a side family: 44 → 206.
* **Budget.** A marker born next to a run z empties it in 2z rounds, then crosses the D on its left: from there the
  reservoir is 3z + 1 (all 6 births up to 2·10^8 steps). Every round costs one t of reservoir: 2y − 7 per run crossed,
  6 per unit the generator makes. When it reaches 0 a new marker is born; when the marker reaches the wall it merges.

So each level is a countdown whose budget is three times a run of the level above it, and whose output is runs five
times longer: a stack of nested countdowns. At step 1.4·10^10 the tape reads

`1 0 t 1 0 t^6 D [t^13 D]x80 t^44 D [t^51 D]x43 t^43 1 0 t 1 0 t^14 D t^218 1 t^91 D [t^1191 D]x13 t^487 1 t^3496 D
[t^5941 D]x3 t^8362 D t^7 1 t^48721`

with four frozen walls (a generator, a passage, two markers), the active wall `t^7 1` and a reservoir of 48,721.

**The shape of a halt.** F is entered only from E reading 1, E only from C reading 1, and C moving right only from B
reading 0. So the machine halts exactly when B reads a 0 followed by `1 1 1` (`halt_shape`). In a snapshot `1 1 1`
occurs only at a marker cell 1 (`t^a 1 t^b`, rarely `t^a 1 1 t^b`; every snapshot up to 2·10^10 steps). In the first 3·10^9 steps E reads a 1 278,895 times (each a step from a halt);
every time the cell after it is 0, in 14 different neighbourhoods.

**Perturbations.** Halts are not easy to provoke. From every distinct local shape of the real run (239 shapes, up
to 10^9 steps), setting the reservoir to each value 0 to 30 and running 80 rounds gives no halt (7,161 runs). Setting
each of the last eight numbers of a snapshot (runs of t, the `t^2` inside a D included) in turn to 0 to 15 and
running 60 rounds gives no halt either (216 shapes up to 2·10^8 steps, 26,352 runs). (24 December: where a
countdown ends does matter, when it ends in a merge round; see "How a halt happens".)

**Exact accelerated run.** `py/levels/levelsim.py` runs the machine with the run-length simulator and jumps over
repeated rounds (drift, generator cycles, a marker crossing a group of equal runs). Its tape and step count are
identical to plain C simulation (`c/atround.c`) at 10 checkpoints up to round 150,000, step 4.7·10^10
(`validate.py`). In 10 minutes it runs 4,808,736 rounds, 9.7·10^13 steps, without a halt; the tape then holds
262,182 units of 13, 11,435 of 51, 80 of 241, 43 of 1191 and 14 of 29,691. A group of equal runs keeps its count
when the marker promotes it: the 80 units of 13 and the 43 of 51 at step 10^9 are the 80 of 241 and the 43 of 1191
here.

```sh
cd holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/py/levels
gcc -O2 -o atround ../../c/atround.c && python3 validate.py 1000 5000 10000 20000 40000 60000 80000 97000 120000 150000
python3 levelsim.py 1e300 600
python3 perturb.py res 1e9 30 80
python3 ../rules.py > ../../lean/Rules.lean     # regenerate the Lean rules (symtm)
python3 ../many.py > ../../lean/ManyRules.lean  # the same rules with any number of active defects
python3 classify.py 1e300 1500 ../../data/round_patterns.json  # round patterns of the run (25 min)
python3 ../roundlib.py ../../data/round_patterns.json > ../../lean/RoundLib.lean
```

**Any number of defects (9 December 2026).** The rules above are stated with one active D; the real tape has
thousands. `lean/Many.lean` proves that this makes no difference, for every list of active runs of length at least 2.
Going left, the head (in D, carrying a 1) crosses each run of t in 3 steps per t and each D in 23 steps, whatever
their neighbours (`left_mid`). Coming back (in D, carrying a 0), each t takes 5 steps and each D 45 steps, during
which it takes two t from the run on its right (`right_mid`): every active D moves two t to the right and the runs
between them keep their length. So a round is fixed by what the head does left of the first active D (the
*gadget*, a statement for every tape on the right), and `round_lift` turns any gadget into a round with any list of
active defects. `py/many.py` finds and proves the gadget of every round of every rule with symtm and writes
`lean/ManyRules.lean`: `drift_one_many`, `drift_zero_many`, `generator_many`, `passage_many`, `merge_one_one_many`,
`merge_zero_one_many`, `merge_zero_zero_many`, `fast_many`, `fast_end_odd_many`, `fast_end_even_many`,
`birth_zero_many` and `birth_one_many`, each for every value of its variables, every list `ws` and every tape on the
left, with the exact step count (`costL ws`, `costR ws` for the sweeps over the list). For example

`L t^(y+8) D 0 t^(b+10) D t^(w₁+2) D … t^(wₖ+2) D t^(c+18)` → `L t^y 0 t^18 D t^(b+18) D t^(w₁+2) D … t^(wₖ+2) D t^(c+9)`

in 9 rounds (`passage_many`). The births have a right end of their own (the reservoir is empty and the last D is at
the end; the round is two sweeps), done in pieces by `py/many_pieces.py`:
`L t^(a+1) 0 t^b D … t^(z+4) D` → `L t^a 0 t^(b+5) D … t^(z+4) 0 t^2`. All kernel-checked (axioms `propext`,
`Quot.sound`), about 10 s.

**Every round of the run (9 December 2026).** `py/levels/classify.py` runs the exact accelerated simulator
(`levelsim.py`) for 25 minutes (6,856,900 rounds, 1.22x10^14 steps; it stops at 6,459 snapshots) and sorts the round
starting at each of those snapshots into a symbolic pattern: the part of the wall the head reads, the active defects
as a list, and the right end, with every run of t replaced by a variable plus the smallest offset for which the round
still goes through. 41 patterns cover all of them (`data/round_patterns.json`): drifts, the generator, passages, the
merges that actually occur (a marker reaching the generator, a fast marker, a marker reaching a frozen passage), births
and the end of the reservoir. `py/roundlib.py` proves each one in Lean for every value of its variables, every list
of active defects and every tape further left (`round_0` … `round_40`, `lean/RoundLib.lean`, kernel-checked, about
13 s). That every snapshot of the run fits one of them is checked by the simulator only. What is still missing is the
other direction: a set of tape templates, closed under these rounds, that contains the start; a first attempt with
exact small runs and an abstract frozen part does not close, because it lets births happen too close together.

**Next.** (1) The merges as rules: list the frozen wall forms (every wall form, frozen at a birth) and prove what an
arriving marker does with each (a marker reaching the generator, a fast marker reaching the generator, a marker
reaching a frozen passage). (2) With the merges and the rules above (now for any number of defects), the reachable
wall forms are a finite set of templates, and if no template reaches `B> 0 1 1 1`, that is a non-halting proof. (24 December:
templates with free run lengths do reach it; see "How a halt happens".)

## Where fuel runs out (18 December 2026)

A **birth** freezes the wall wherever it stands when the reservoir runs out. `py/levels/births.py` lists all 118
births from blank tape to 7.1·10^73 steps (lifted simulator `lsim3.py`: exact to 4.2·10^16 steps, trusted jumps
beyond; output in `data/births_census.txt`). 82 stop a drifting marker part way through a run of Y cells. In the 72
runs with Y >= 1000 the uneaten part a/Y ranges from 0.02 to 0.97, and in 13-blocks it is 1 to 3 cells as late as
round 2.8·10^34. The other 36 stop the wall in a generator phase, in the middle of a passage, or next to another
frozen marker, at every scale. So busycoq PR 158's kind of invariant ("a call finishing inside a block leaves a large
remainder") is false here. A closed template set has to list these wall shapes. What an inequality can still give
is that births are spaced: each new marker starts with 3z + 1 fuel from a converted run z >= 51
(`holdouts/recent-proofs/pr158-inequality-transfer-dec18.md`).

## How a halt happens (24 December 2026)

Halts are rare but real, and all the ones looked at have one shape (`py/levels/halt_rule.py`, simulation;
the last stage is proved, see below). A marker, slow or fast, that
reaches a frozen marker shows the wall `1 1` for one round before it goes on as the fast marker. If a birth falls in exactly
that round, the `1 1` freezes. Later, a fast marker `1 0` in the same run eats two t per round towards it:

* `L 1 1 t^r 1 0 t^s D ... D t^e` halts, after (r-1)/2 full rounds, if r is odd, and passes if r is even (198 tapes:
  r = 1 to 20, 101, 102, three left parts, three right parts).
  The odd case is proved in Lean (`wall_halts`, `lean/HaltRule.lean`) for all lengths, every list of active defects and
  every tape further left, when the two cells left of the wall are `1 0`, as after any run of t, and the reservoir
  outlasts the approach. With one more 0 there (`t^m 0 1 1`) the last sweep runs on to the left, so what stands
  there matters; that case is only tested.
* The fast marker comes from a second marker frozen in that run: `1 1 t^r 0 t^q D ...` halts for even r >= 4 and
  `1 1 t^r 1 t^q D ...` for odd r >= 3 when the next marker arrives (r <= 12, one right part, 1,000 rounds).

**From block tapes.** `t^10 D t^6 D t^9 D t^3 D t^4 D t^4` halts after 610,324 steps, and so do three other small tapes
in the script. All four are pure lists of runs, the shape the real tape has at every generation start. So a tape
language that leaves the run lengths free contains halting tapes: **a non-halting proof has to use the numbers.**
(Random search, lengths 1 to 8, 10^6 steps each: about 1 tape in 3,000 halts.)

**How much reservoir is left** (`py/levels/merge_law.py`, simulation; the law for direct merges is proved in
Lean, see below). A birth leaves `1 1` standing exactly if the merge would have shown it at reservoir -2.

* **Direct merges.** A marker born next to a run z' crosses at least one run, meets no older wall and dies as
  `t^a 1 t^b`. If the next one, born next to z, meets that wall first, it shows `1 1` with exactly **5(z - 3z') - 41** t
  left. (Its predecessor's passages y -> 5y - 14 make every later crossing cost 5 times as much: 2(5y - 14) - 7 =
  5(2y - 7).) This number is 4 mod 5 and -2 is 3 mod 5, so **a direct merge never freezes**.
  Proved in Lean (`direct_merge`, `lean/MergeLaw.lean`): the run from the first birth through the second to the wall
  `1 1`, with exactly this reservoir, for every number of crossed runs, every tape further left and all lengths with
  z' >= 3, crossed runs of at least 8 t and enough reservoir to get there. That -2 is the only value that freezes is
  tested, not proved.
* **Other merges** (an older wall, or a predecessor that had merged itself) have no such residue. No bound can come
  from the shape alone: with an older wall behind it, `t^10 D t^13 D t^505 1 t^202 D t^Y D t^101 D t^101 D` freezes a
  `1 1` for Y = 1035 and not for Y = 1033 or 1037, and the same works with all lengths 10 times larger.

**The real run.** Up to 5·10^73 steps (`lsim3.py`: exact to 4.2·10^16, trusted jumps beyond) the wall `1 1` appears 49
times and never lasts a second round. 23 of these are direct merges with exactly the reservoir above, 2 happen before
the new marker has finished its first run (its whole budget is left), and 24 are others. Among those 24 the smallest
reservoir is 74,508, and the smallest share of the starting budget F = 3z + 1 is 1.8%. If each had stopped at a random
point of its budget, all 24 together would have frozen a `1 1` with probability about 2·10^-6, and later ones add
almost nothing, since F keeps growing. That is a rough guess, not a model, and other ways to halt are not ruled out.

## A program for whole groups of runs (27 December 2026)

A level of the counter is a row of thousands of equal runs, so the tape is kept as a list of cells, runs of t, and stretches
of defects whose runs are stored in groups (length, how often). `lean/GroupRun.lean` is a program on such lists:

* `round` runs the machine from one snapshot to the next. The head crosses a run or a whole stretch in one move and does
  the rest cell by cell, so births, merges and the generator need no rules of their own;
* `jump` does many rounds at once: a slow or fast marker eating a run, a marker crossing a group of equal runs y (each
  comes out as 5y − 14), and the generator making a group of runs of 13.

`next_sound` (`lean/GroupSound.lean`, kernel) says that the machine makes every move of the program, for all lists. A
marker with B words t on its left and nothing on its right keeps the machine busy for at least 24 B² steps (`nods`), so
`no_halt` turns such a meeting into a bound. It holds for blank tape and any start state, and the starts B and C give the two
partners of this table, `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` and
`1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` (the second in a mirror; `lean/GroupBounds.lean`). None of the three halts
in its first 10^200 steps (`check.sh`) or in its first 10^5000 steps (`GroupFarA.lean`, `GroupFarB.lean`,
`GroupFarC.lean`, `check_far.sh`, about 5 minutes on 3 cores). All three bounds use `native_decide`.

**How close the runs come to a halt.** `lean/WallCensus.lean` follows the program and counts (a measurement;
`data/wall_census.txt`). In 3.3 million moves, to a tape of about 2^1840 cells, each run has about 2,000 births and about
800 meetings of two markers (the wall `1 1`), and no birth ever froze that wall. In the last half of the moves the
reservoir left at a meeting was at least 2^1305, and the new markers always start beside runs of about the size of the
tape a while ago. A halt of the known kind needs one exact value there, so its chance is far below 10^-300. Other
ways to halt are not excluded.

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.25x10^14 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.41x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 546 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- 400
```

## Visit rules (24 December 2026)

This run is the mirror image of the transition table of 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- started in its state E. Read from this machine's right end, the run follows the same ten local rewrite rules as that machine (one word of a block eaten per two visits, 5 new words for it, blocks of 13 appended at the far end); the table and what it means for a decision are in the section "Visit rules" of [its README](../1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md). Checked against direct simulation: `python3 holdouts/1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/py/visit_rules.py 3e9 --start E` finds that 45,855 of 45,856 visits follow the table and no rule predicts a wrong tape (trusted computation, nothing proved). No decision.

## Pages

- [`pages/holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/explainer.html`](../../pages/holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/explainer.html)
- [`pages/holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/proof-status.html`](../../pages/holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/lean/check.sh
gcc -O2 -o reservoir holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/c/reservoir.c && ./reservoir 20000000000
python3 holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/py/level1.py
(cd holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/py/levels && gcc -O2 -o atround ../../c/atround.c && python3 validate.py 1000 20000 150000)
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`](../1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F; it is this table started in state B
- [`1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`](../1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md): rename A→E, B→B, C→A, D→D, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
