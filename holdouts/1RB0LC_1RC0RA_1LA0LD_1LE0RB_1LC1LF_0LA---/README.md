# 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---

bbchallenge id 44840. One of the six-state holdouts whose halting from blank tape is open. Group G01.
**Family:** Two-phase list sweeper: a countdown block feeding a tail of (10)^3 blocks, then a left-growing bounce that rebuilds the list.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 0RA |
| C | 1LA | 0LD |
| D | 1LE | 0RB |
| E | 1LC | 1LF |
| F | 0LA | --- |

## What it does

**The question is open.** The tape is a list of blocks `(10)^n` separated by single 1s. In the **right phase** each sweep (head at the right end in state B) takes one `10` off the first block and appends a block `(10)^3 1` at the right end; this rule is proved in Lean for every length. When the first block is used up, the **left phase** starts: the head bounces between the left end and a marker, the first block grows by 4 copies per two bounces while the block after the marker shrinks by 2, the marker moves through the list and rebuilds it (the left phase rules are also proved). Then a new right phase starts with a much longer first block (3,728 copies at 6.8·10^8 steps, used up at 1.234·10^9). No closed map yet.

![defect picture](../../pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/defects.png)

Defect picture of the first 3·10^7 steps (time runs down, rows at equal step spacing; dark where the periodic background breaks); made with `c/st.c` and `py/img.py` of the shared folder, see Reproduce.

### Equivalence

Same transition graph with other start states (other groups' folders): `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`
(G02), `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` (G10), `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` (G02).

### The two phases

Right phase, read at the visits of the head to the right end in state B (`./evw 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- 2e9 B R 10`):

| step | first block | rest of the list (blocks of (10)^n, separated by 1) |
|---|---|---|
| 8,470,124 | 626 | 485 24 83 264 [19,35]×15 19 37 [5,13]×13 5 10 3×427 2 |
| 679,059,433 | 3728 | 288 [541,917]×11 235 84 [323,163]×2 323 112 35 19 37 [5,13]×13 5 10 3×927 2 |
| 1,191,833,933 | 228 | the same, 3×4427 |

One sweep takes one `10` off the first block and appends a block of three (proved: `sweep_tail`, `sweep_mid`).

Left phase: when the first block is empty (1,233,737,369 steps) the head stops reaching the right end. It bounces
between the left end (state C) and a marker: `C>0 (01)^x 0 (01)^y 0011 0 ...` → three more copies in front and two
fewer behind the marker, then the marker `1` turns back into `0` with one more copy in front (proved: `left_a`,
`left_b`). When the block behind the marker is used up, the marker passes into the next block and the blocks around
it are rearranged (for instance `01^3070 0 01^91 00 11 0 01^99` → `01^3047 00 11 0 01^297 00 11 0 01^321 0 01^775`).
The first block thus collects a share of the whole list, and the next right phase starts with it.

Phase ends in the run: right phases end at 8.0·10^4, 1.96·10^7 and 1.234·10^9 steps; left phases end at 8.3·10^6
and 6.5·10^8 steps, and the third lasts past 3·10^9.

### Halting

The machine halts on reading 1 in state F, which is entered from E reading 1 (`1LF`); the halting condition at the
level of the list is not known.

## What is established

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 62,666 cells have been visited and 29,712 of them hold a 1. | `holdouts/triage.json` |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a *bouncer*-like shape) (fitted exponent 0.553). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a *counter* or of a Collatz-like map whose values are written on the tape (fitted exponent 0.04). | `tools/py/bbtools/triage.py` |
| kernel | **Right-phase sweep.** From the head at the right end in state B, one sweep turns `(10)^(a+2) 1 [(10)^(b+2) 1] ((10)^3 1)^(n+1)` into the same with one 10 less in the first block and one more block of three, in 4a+24n+53 steps (4a+4b+24n+73 with the middle block). | `sweep_tail`, `sweep_mid`, `lean/Rules.lean` |
| kernel | **Left-phase bounces.** From the head at the left end in state C: `(01)^(x+2) 0 (01)^(y+3) 00110` goes to the marker and back in 4x+22 steps, the first block three copies longer and the marker now a 1; the next bounce (4x+26 steps) adds one more copy and restores the marker 0. | `left_a`, `left_b`, `lean/Rules.lean` |
| trusted | **No halt in the first 10^11 steps.** A plain C simulator (`longrun.c`, on `tools/c/tm.h`) runs 10^11 steps from blank tape without a halt; at the end the head has visited cells -586,772 to 108,199 and 329,462 cells hold a 1. | `holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/longrun.c` |
| trusted | **The phases in the run.** In the direct run the right phases end (first block 0) at 8.0·10^4, 1.96·10^7 and 1.234·10^9 steps; the left phases between them last until 8.3·10^6 and 6.5·10^8 steps, and the third lasts past 3·10^9. From 1.234·10^9 to 2·10^9 steps the head reaches only the left end (47,163 times in state A, 23,587 in C), and the tail of 4655 blocks of three is left as it is. | README.md |
| heuristic | **Growing phases, no sign of a halt.** Each right phase is longer than the last (its first block is built from the whole list in the left phase), and the list behind it is periodic in large stretches (`[19,35]×15`, `[541,917]×11`, `[5,13]×13`), the signature of a deterministic hierarchical counter rather than a random walk. | README.md |
| open | **Does it halt from blank tape?** Not known. The two phases are understood one sweep at a time, but the rebuilding of the list in the left phase has not been reduced to a map. | README.md, Further work |

Levels: kernel = checked by Lean's kernel; native = Lean with `native_decide`; trusted = a computation in this repository (C or Python) that is not formally verified; heuristic = an argument or an observation, not a proof.

## Further work

Work out the marker passage of the left phase as a rule on the list (what a block of length y behind the marker becomes, and what is added to the first block), then the length of the next right phase as a function of the list. The periodic stretches of the list (`[19,35]`, `[541,917]`, `[5,13]`) suggest a hierarchical counter; a list-level simulator would then go far beyond direct simulation.

## No halt in 10<sup>12</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>12</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. It uses no rule of this folder. The bound in Lean was 10<sup>7</sup> before. The machine stays open.

```sh
holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/lean/check_big.sh      # 3 s
```

## Files

- `lean/Rules.lean`: the right-phase sweeps and left-phase bounces, generated by `py/gen_rules.py` (`bbtools.symtm.prove` through `holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/py/rulegen.py`).
- Shared tools of this worker's six G01 machines, in `holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/`: `py/rulegen.py` (symbolic runs and Lean rule files on top of `bbtools.symtm`), `c/evw.c` (the tape at every visit of the head to one end, as runs of given words; `TAPE=...` starts from a constructed tape), `c/longrun.c` (plain direct simulation), `c/st.c` + `py/img.py` (the defect picture).

## The cursor core (9 December 2026)

**One rewriting system for five holdouts.** The tables `1RB0LC_1RC0RA_1LA0LD_1LE0RB_?1LF_0LA---` (E0 = 1RB, 1LC,
1RD) and their renamings `1RB0RC_1LC0LD_1RA0LB_1LE0RA_?1LF_0LC---` are one machine started in two states. This machine is that table with E0 = 1LC (37843 has 1RB), started in A, so the core is written in its own letters.
Seen only in the core's state A (the frame of [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](../1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md), which decoded the core), every one of
them is the ten-rule rewriting system of that README with one change: the rule for `001 A>1`, the only place where
state E reads 0. Here it is a family: the head runs left over blocks `001` (`L8z`, `L8o`, `L8c`, `L8d`, `L8e`, `L8f`). So the machine halts exactly when `1101 (001)^j A>1` appears for some j >= 0 (`L4`, `L4j`, `bad_halts`, `bad_halts_succ`): with E0 = 1LC the head runs left over blocks `001` before it looks at `1101`.

**The same cursor picture.** At the moments the head is in state A at the left end the tape is a list of runs
`(01)^n` (written n), separators `00110` (written `|`) and cursors (other cells, in quotes), exactly as for 37843.
Walking, crossing a separator, collisions, the odd arrival and the halting collision `m+2 | a+2 "0" 1 "1110" |` are
the same rounds with the same step counts. The only round that differs is the **birth**, when the first run is used
up and the first separator becomes a new cursor:

    37843 (E0 = 1RB):   | a+2 ...  ->  4 "1" a ...
    this machine:       | a ...    ->  1 "110" a ...

(the rest of the round as usual). The birth sets the budget of each new cursor, so the run from blank tape is a
different run of the same system. Proved in Lean for every length (`lean/Core.lean`, generated by
`py/core.py` in the 37843 folder, kernel): the nine common rules and this table's `L8`, the passes, the walking and
crossing rounds, the collisions (`merge_zero`, `zero_one`, `one_one`, `annihilate`), the odd arrival
(`odd_zero` .. `move_1110`), `birth_one` and `birth_zero`, and `collide_halts`. `lean/CoreSeps.lean`: the walking
rounds behind any number of separators (`round_one_sep`, `round_zero_sep`, by induction over the list). The case
split behind the rules: `python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py/split.py 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`.

**Exact block-list hunt (observed, not proved).** The token simulator of 37843 (`py/tok.py`, with the jumps of the
budget thread and a new jump over separator chains, every jump checked on explicit rounds and every 500th chain jump
on a full round) ran this machine 2.6·10^13 steps from blank tape (4,199,380 rounds): **no halt**. The tape held `1111` at two round starts only, rounds 76 and 807 (`| 1 "1110" 3` and `| 1 "1110" 9`, a 1110 that walked on, not followed by a separator); the only cell words seen directly before a separator are `"1"` and `"0"`. At step 3,765,234,912 the simulator's tape equals a plain C simulation cell for cell.
As for 37843 (`py/core.py halts E0` in the 37843 folder, `scan.py halts` on each table: 143,290 tapes, a word of up
to 10 cells between run and separator contexts), every round that halts starts from a tape holding `1111`. The run is the longrun job `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA----cursor-hunt`
(paused; `longrun.py retry` and `run` continue it from its checkpoint).

## A stalled 1110 can halt: no local "no stall" lemma (14 December 2026)

Leads item 20 of 14 December asked for a proof that the odd arrival can never meet a stalled `"1110"`, to close the
known route to a halt in all six cursor-core machines at once. **That statement is false as a local fact**: the
coincidence is a legal tape of the core, and it halts. Proved in Lean for all six machines:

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

**No halt to 3.04·10^15 steps** (round 57,152,259; observed, not proved), up from 2.6·10^13 in the 9 December hunt.
`1111` stood at round starts 76 and 807 only (both a 1110 that walked on); the only cell words seen directly before a separator were `"0"` and `"1"`. So the run never had a `"110"` or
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
every restored checkpoint of the long runs (longrun jobs `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA----cursor-hunt-100x` in the project files).

## Whole runs in one operation (25 December 2026)

**No halt in more than 10^2091 steps** (19,710 births of a cursor, 2,852 phases without one, more than 10^1046 rounds;
computed, not proved). This table is one of the cursor-core tables, up to renaming and mirroring. The law of a whole
crossing (a run n becomes 3n, 3n+4 or 3n+8, for n+1 to n+3 rounds) is proved in Lean for lists of any length in the
folder of [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md), on that machine's table; `py/births.py` there applies it to whole periodic stretches
of the list at once (300 seconds for this run; the step count is a lower bound). For this machine it gives the same
tape as the round-by-round simulator after each operation that ends within the first 6,000 rounds (`py/births.py check`). `1111` stood
at 33 round starts, and the only words directly before a separator were `"1"`, `"0"`, `"10"`, `"00"`, `"11"`; every known halt needs `"110"` or `"1110"`
there. The machine stays **open**.

    python3 holdouts/1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/py/births.py run 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- 300

**Further in C++:** 52,397 births, more than 10^3745 rounds, no halt and never a `"110"` or `"1110"` before a separator
(`c/births.cpp` in the same folder, `run 1LC A 480`). Its random lists say why a halt is unlikely: the word appears
only when the numbers near the front are small (a heuristic, see there).

## Halting odds (26 December 2026)

**About 10^-8 or less** (heuristic). The known way to halt needs two exact stops of a cursor. The sizes are linked by tripling, so near
misses do happen between numbers of 25 digits, but they thin out like 1/log(round), and a halt needs two at once. The measurements, for all 12
machines on these tables together, are in the folder of
[`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md) (`c/births.cpp plant`, `hazard`).

## Pages

- [`pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/explainer.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/explainer.html)
- [`pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/proof-status.html`](../../pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/proof-status.html)

## Reproduce

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/lean/check.sh
gcc -O2 -o triage tools/c/triage.c && ./triage 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- 1000000000
python3 holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/py/gen_rules.py      # rewrites lean/Rules.lean
gcc -O2 -o evw holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/evw.c && ./evw 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- 1000000000 B R 10 | less -S   # the tape at each visit
gcc -O2 -o longrun holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/longrun.c && ./longrun 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- 100000000000   # 15-40 min
gcc -O2 -o st holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/c/st.c && ./st 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA--- 30000000 1500 st.pgm && python3 holdouts/1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/py/img.py st.pgm pages/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/defects.png 1400 1500 2
```

## No halt in the first 10^1000 steps, in Lean (27 December 2026)

`far_4 : Runs t4 1000` in [`FarRun4.lean`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/lean/FarRun4.lean): this machine makes 10^1000 steps from
blank tape without halting (`native_decide`, about 80 seconds). The program behind it moves whole crossings of a cursor at once and
follows the meetings of cursors cell by cell; it is proved correct for all twelve machines of the cursor core together. See the same
section in [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md). The machine stays open.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](../1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md): rename A→D, B→E, C→C, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`](../1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`](../1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
