# 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---

bbchallenge id 54407, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The machine is a
particle system on a background of `10`s: the head bounces between the left end of the tape and a moving reflector
Q, pushing it one pair to the right every two bounces; stationary particles P pile up in lattices; a wall at the
right end grows in bursts. Lean (kernel) proves the motion of Q exactly, for every size, and that the run from blank
tape reaches this picture; the collisions are only observed.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RC |
| B | 1LC | 0LD |
| C | 1RA | 0LB |
| D | 1LE | 0RA |
| E | 1RD | 1LF |
| F | 0LC | --- |

Its sister [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`](../1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---/README.md)
differs only in E0 (1RA there, 1RD here); the background, the particles and the bounce rules are the same.

## What it does

**Background.** Almost all of the tape is `1 0 1 0 ...`. A sweep shifts it by one cell: `A>1 0` becomes `0 1 A>`
(A1 = 0RC, C0 = 1RA), and leftwards B and C do the same, so the head crosses any amount of background at a steady
pace.

**Particles** (places where the pattern breaks):

* **Q**, the reflector: an extra `0` (short form) or an extra `1 1 0` (long form). The head bounces off it.
* **P** = `0 1 1 0 0`, stationary: the head crosses it and leaves it in place (observed).
* the **wall** `(1 0 0 1 1 0 0)^m` at the right end, which grows three cells per bounce in bursts;
* the **left end** `1 1 0` (sometimes `(10)^3 1 1 0`), which grows two cells per bounce and now and then sends a
  new Q.

**One bounce** (exact). With the head in state A on the second cell,

    Q0 a c R = 1 A>1 0 (10)^a 0 (10)^c R          Q1 a c R = 1 A>1 0 (10)^a 1 1 0 (10)^c R

(blank on the left, anything on the right):

    Q0 a (c+2) R  ->  Q1 (a+2) c R        in 4a + 14 steps     (bounce0)
    Q1 a (c+1) R  ->  Q0 (a+2) (c+1) R    in 4a + 10 steps     (bounce1)
    Q0 a (c+1+2k) R  ->  Q0 (a+4k) (c+1) R   in 8ak + 16k^2 + 16k steps   (travel)

The head never reads `R`, and only states A to D occur. Crossing n pairs takes about 16n² steps, hence the square
root growth.

**The long run** (observed). A reflector leaves the left end and travels right. Meeting a P, it passes, leaves a
particle behind or is absorbed (then the left end sends a new one); reaching the wall, it makes the right end grow
three cells per bounce for a while (bursts at steps 1,366, 96,934, 473,188, 1,276,984 and 1.2·10⁹; the right end
at 14, 80, 262, 562, 922 between them). At step 10¹⁰ the tape is, with n for `(10)^n`,

    3 1^2 0 1513 P 40809 0 12470 P 733 1^2 0 4183 P 7557 P 430 P 1385 P 2985 P ... P 555 P 899 P ...
        ... P 185 P 297 P ... P 59 P 99 ... (1 0 0 1 1 0 0)^m

293 particles P, mostly in lattices of alternating gaps (from the right) (3, 11) ×52, (9, 41) ×18, (59, 99) ×37,
(185, 297) ×27, (555, 899) ×6, (1385, 2985) ×3, each built in one epoch and more widely spaced than the one before. `py/particles.png` shows the first 10⁹ steps (every 40th
left turn; black = broken pattern).

**Where it can halt.** Only F reading 1; F is entered only from E reading 1, which never happens while a reflector
travels. A halt needs a collision configuration that has not occurred in 10¹⁰ steps.

## Status and evidence

* **Lean, kernel only.** `lean/Rules.lean` (written by `py/gen_rules.py` with `bbtools.symtm.prove`):
  `bounce0_cells`, `bounce1_cells`. `lean/Macro.lean`: `Q0`, `Q1`, `bounce0`, `bounce1`, `bounce2`, `travel`,
  `tcost_eq`. `lean/Reach.lean`: `reach_Q0` (blank tape reaches `Q0 3 10 R0`, `R0 = 0 1 1 0 0 1 1`, after 397
  steps), `reach_travel` (`Q0 19 2 R0` at 813), `reach_P` (`Q1 21 0 R0` at 903, Q next to the first P).
  `lean/Blank.lean` (generated): no halt in 10⁷ steps.
* **Computed (trusted).** `py/snap.c`: no halt in 10¹⁰ steps (43 s); final tape spans −256,550 … 30,857; the
  particle form above (`py/tokens.py`).
* **Heuristic.** The collision rules and the epoch structure, from the simulation.

## Whole runs in one operation (25 December 2026)

**No halt in more than 10^2356 steps** (8,704 births of a cursor, 1,239 phases without one, more than 10^1178 rounds;
computed, not proved). This table is one of the cursor-core tables, up to renaming and mirroring. The law of a whole
crossing (a run n becomes 3n, 3n+4 or 3n+8, for n+1 to n+3 rounds) is proved in Lean for lists of any length in the
folder of [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md), on that machine's table; `py/births.py` there applies it to whole periodic stretches
of the list at once (300 seconds for this run; the step count is a lower bound). For this machine it gives the same
tape as the round-by-round simulator after each operation that ends within the first 6,000 rounds (`py/births.py check`). `1111` stood
at 29 round starts, and the only words directly before a separator were `"1"`, `"0"`, `"10"`, `"00"`, `"11"`; every known halt needs `"110"` or `"1110"`
there. The machine stays **open**.

    python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py run 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC--- 300

**Further in C++:** 28,256 births, more than 10^3851 rounds, no halt and never a `"110"` or `"1110"` before a separator
(`c/births.cpp` in the same folder, `run 1RD B 480`). Its random lists say why a halt is unlikely: the word appears
only when the numbers near the front are small (a heuristic, see there).

## Halting odds (26 December 2026)

**About 10^-8 or less** (heuristic). The known way to halt needs two exact stops of a cursor. The sizes are linked by tripling, so near
misses do happen between numbers of 25 digits, but they thin out like 1/log(round), and a halt needs two at once. The measurements, for all 12
machines on these tables together, are in the folder of
[`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md) (`c/births.cpp plant`, `hazard`).

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/lean/check.sh
python3 holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/py/gen_rules.py
gcc -O2 -o snap holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/py/snap.c
./snap 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC--- 10000000000 L 1 9998000000 | tail -1 | python3 holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/py/tokens.py
./snap 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC--- 1000000000 L 40 > img.txt && python3 holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/py/particles_img.py img.txt particles.png -61000 1000 640
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.98x10^12 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.02x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 493 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC--- 400
```

## The cursor core (9 December 2026)

**One rewriting system for five holdouts.** The tables `1RB0LC_1RC0RA_1LA0LD_1LE0RB_?1LF_0LA---` (E0 = 1RB, 1LC,
1RD) and their renamings `1RB0RC_1LC0LD_1RA0LB_1LE0RA_?1LF_0LC---` are one machine started in two states. This machine is that table with E0 = 1RD after renaming A->C, B->A, C->B, started in the core's state B. Below, states are in the core's letters (this machine's C is the core's A); `lean/Core.lean` states everything in this machine's own letters.
Seen only in the core's state A (the frame of [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md), which decoded the core), every one of
them is the ten-rule rewriting system of that README with one change: the rule for `001 A>1`, the only place where
state E reads 0. Here it is `L8`: `001 A>1 -> 10 A>1 1`: the head does not turn there but goes on left (L1 next). So the machine halts exactly when `1101 A>1` appears (`L4`, `bad_halts`).

**The same cursor picture.** At the moments the head is in state A at the left end the tape is a list of runs
`(01)^n` (written n), separators `00110` (written `|`) and cursors (other cells, in quotes), exactly as for 37843.
Walking, crossing a separator, collisions, the odd arrival and the halting collision `m+2 | a+2 "0" 1 "1110" |` are
the same rounds with the same step counts. The only round that differs is the **birth**, when the first run is used
up and the first separator becomes a new cursor:

    37843 (E0 = 1RB):   | a+2 ...  ->  4 "1" a ...
    this machine:       | a+1 ...  ->  3 "1" a ...

(the rest of the round as usual). The birth sets the budget of each new cursor, so the run from blank tape is a
different run of the same system. Proved in Lean for every length (`lean/Core.lean`, generated by
`py/core.py` in the 37843 folder, kernel): the nine common rules and this table's `L8`, the passes, the walking and
crossing rounds, the collisions (`merge_zero`, `zero_one`, `one_one`, `annihilate`), the odd arrival
(`odd_zero` .. `move_1110`), `birth_one` and `birth_zero`, and `collide_halts`. `lean/CoreSeps.lean`: the walking
rounds behind any number of separators (`round_one_sep`, `round_zero_sep`, by induction over the list). The case
split behind the rules: `python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/split.py 1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`.

**Exact block-list hunt (observed, not proved).** The token simulator of 37843 (`py/tok.py`, with the jumps of the
budget thread and a new jump over separator chains, every jump checked on explicit rounds and every 500th chain jump
on a full round) ran this machine 2.0·10^13 steps from blank tape (4,430,956 rounds): **no halt**. No round start held `1111`; the cell words seen directly before a separator are `"1"`, `"0"`, `"10"` and `"00"`. At step 3,515,472,776 the simulator's tape equals a plain C simulation cell for cell.
As for 37843 (`py/core.py halts E0` in the 37843 folder, `scan.py halts` on each table: 143,290 tapes, a word of up
to 10 cells between run and separator contexts), every round that halts starts from a tape holding `1111`. The run is the longrun job `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC----cursor-hunt`
(paused; `longrun.py retry` and `run` continue it from its checkpoint).

## A stalled 1110 can halt: no local "no stall" lemma (14 December 2026)

Leads item 20 of 14 December asked for a proof that the odd arrival can never meet a stalled `"1110"`, to close the
known route to a halt in all six cursor-core machines at once. **That statement is false as a local fact**: the
coincidence is a legal tape of the core, and it halts. Proved in Lean for all six machines (states as in the core; `lean/StallHalt.lean` uses this machine's own letters, the core's A is C):

    2 | a "0" 1 | 1 "110" (| 1)^(k+1)   halts, for every j, k     (stall_halts; a = 2j+1 for E0 = 1RB, 1LC; a = 2j for 1RD)

With a first run of exactly 2 pairs when the odd arrival starts, the birth of the next cursor falls in the round that
makes `| 1 "1110"`, so the 1110 stays (`stall_birth`: `4 "1" 2j+6 | 1 "1110" ...` for 1RB, `3 "1" 2j+6` for 1RD,
`6 "1" 2j+6` for 1LC). The new cursor walks the first run (`first_two`, `walk`), crosses the separator, meets the 1110
as `| 4 "0" 1 "1110" |` and the machine halts (`stall_end`). `python3 py/stallhalt.py scan` runs every first run
0..7 and gap 0..9 with three tails: the odd arrival halts exactly when the first run is 2, the gap has the right
parity and a separator follows the 110; at first run 3 or more the 1110 walks on (`move_1110`), at 0 or 1 the
arrival is cut short. The script is `py/stallhalt.py` in the [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md) folder.

So the item cannot close by a local argument: any proof must show, for the run from blank tape, that a `"110"`
never stands directly before a separator (never seen, to 10^13 steps and more, in all six hunts), or that no odd
arrival starts with a budget of exactly 2. Both are statements about the sizes of budgets and runs, which earlier
sections already showed no residue abstraction can capture. Status unchanged: **open**.

## The block-list hunt, 100 times further (14 December 2026)

**No halt to 4.07·10^15 steps** (round 46,993,510; observed, not proved), up from 2.0·10^13 in the 9 December hunt.
No round start held `1111`; the only cell words seen directly before a separator were `"0"`, `"00"`, `"1"` and `"10"`. So the run never had a `"110"` or
`"1110"` directly before a separator, which every known route to a halt needs (a stalled `| 1 "1110" |`). The run
was resumed from the 9 December checkpoint.

The hunter is `../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/hunt6.py` (simulator `../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/skip6.py`), the 9 December `hunt.py` with these changes, which keep
the same rounds: the leading chain `m | x1 | ... | xk` and its per-round step cost are cached instead of rescanned;
only the tape near the first cursor is kept in the working list; when the head runs to the end of the tape, a round
over K units `| 1` is run with 16, 17 and 18 units and extrapolated (the first such round of every chunk is also run
in full and compared); and a **block-crossing jump**: when the first cursor crosses a periodic stretch `C V V ... V`
and leaves a periodic stretch behind (for instance `"0" (3 | 11 |)^21785` leaving `(| 33 | 17)^n`), three periods
with the same local window, the same round count and the same loss d of the first run give the inserted block W, the
removed block V and the step costs; a fourth period is run explicitly and must match the prediction (tape, first
run, `| 1` count, steps); then n periods are applied at once, keeping at least two blocks V and a first run of at
least 64 + d. Only blocks W made of separators and runs of at least 2 are jumped. `../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/validate.py` compares the new
simulator with the 9 December one from a checkpoint (the same tape, `| 1` count and step count after 300 to 2,000
rounds, with and without a block jump; it agreed on all five checkpoints), and `../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/verify6.py` repeats that on
every restored checkpoint of the long runs (longrun jobs `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC----cursor-hunt-100x` in the project files).

## Pages

- [`pages/holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/explainer.html`](../../pages/holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/explainer.html)
- [`pages/holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/proof-status.html`](../../pages/holdouts/1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/proof-status.html)

## For later

The motion of Q is closed; the missing pieces are the collision rules. Next steps: prove with `symtm` the events
"Q meets P" (for all gap sizes), "Q meets the wall" and "the left end emits Q", define a macro machine on the list of
gaps between particles, prove it sound like `travel`, and run it far past 10¹⁰ steps; then look for an invariant of
the lattices that keeps the F1 configuration out of every collision.

## No halt in the first 10^1000 steps, in Lean (27 December 2026)

`far_9 : Runs t9 1000` in [`FarRun1.lean`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/FarRun1.lean): this machine makes 10^1000 steps from
blank tape without halting (`native_decide`, about 80 seconds). The program behind it moves whole crossings of a cursor at once and
follows the meetings of cursors cell by cell; it is proved correct for all twelve machines of the cursor core together. See the same
section in [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md). The machine stays open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C
- [`1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---`](../1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---`](../1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB`](../1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB/README.md): rename A→E, B→F, C→D, D→B, E→A, F→C; it is this table started in state E

<!-- end of related machines -->
