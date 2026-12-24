# 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 12692. One of the six-state holdouts whose halting from blank tape is open. Its registers of 011101 units form a cascade whose rules have not been decoded.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 1RE |
| C | 1LA | 0RA |
| D | 1RC | 0LB |
| E | 0LA | 1RF |
| F | --- | 1RB |


## Decided upstream (10 December 2026): never halts

[busycoq pull request 150](https://github.com/ccz181078/busycoq/pull/150) (Alex Havrilla; upstream on 12 December 2026 as BB6 2c891f3 `verify/Sk1Class1_M5_Binary.v`, theorem `TM99.nonhalt`; not rebuilt here: native_check_eq) proves `nonhalt : ~ halts tm c0` (13,691 lines).
Compiled here on 10 December 2026 (Coq 8.20.1, BB6 e4a955c, 238 s, closed under the global context). It uses the engine of pull request 146 (tape as tokens with an odometer, the odometer cycle, a 6-cycle drain and a third-stage rule proved against the machine, block lengths tracked symbolically as base-3 power towers with residues modulo powers of 2, 3 and 5): a checked entry run of 523,399 accelerated steps reaches a five-counter configuration satisfying an invariant `InvM5`, and checked symbolic runs show that every such configuration makes progress to another one, so the machine never halts.

## What it does

Read left to right, the tape is a list of registers: runs of the word `011101` separated by short separators
(`11`, `01`, `1101`, ...). At the left end, at a few moments (r1, r2, ... the lengths of the runs, separators left
out):

```
step 12,547,595:   670   87  144   21
step 14,175,202:   136  652   75  140   21
step 53,840,380:    11 1019  509  430   19  127   17
step 99,822,398:  1370  680  425  409   12  124   15
```

Between the samples the first register grows while the second shrinks, about four units gained for each unit lost;
when the second runs low the list shifts (step 14,175,202: the old first register, 670 at the sample before, is now second at 652,
a new first register starts small, and the others shift along). The number of registers grows slowly, the first two registers
hold most of the tape, and the visited width grows like the square root of the step count (the left side; the right
side grows like a logarithm). The units are crossed by shift rules (for example A moving right turns `011101` into
`111110`, D moving left turns it into `111011`).

The machine halts only in F reading 0: E reads a 1, keeps it, and moves right onto a 0.

## Does it halt?

Unknown. The registers look like a cascade of counters, each feeding the one to its left, but the transfer rule
and what happens at a shift have not been extracted. Direct simulation: no halt in 10^11 steps. **Open.**

## For later

Stopped at: the shape (above) only. Next steps:

1. Write a tokenizer for the register list (runs of `011101` and its rotations, with the separators kept as
   symbols) and record it at every left-end turn; find the rule for one transfer (r1 grows, r2 shrinks) as a
   symbolic run with contexts, and the rule for the shift.
2. Turn those rules into a map on register lists, check it against direct simulation, and iterate it far.
3. Prove the rules with `bbtools.symtm` and chain them in Lean.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the
kernel, in 10,000,000 by `native_decide`. C (`tools/c/tmrun.c`): no halt in 10^11 steps.

## Deep exact run

No halt in the first 4.96x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 6 cells ran
from blank tape to step 49,671,575,971,845,881,180. It is exact, and at this block size it agrees with the
direct simulator after 2,000,037,093 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Countdown hunt: through two top-level resets to 4.06·10^9138 steps (21 November 2026)

**No halt in the first 4.05609256814·10^9138 steps** (trusted computation; the bound of 20 November was
3.86·10^5137). `py/ratrack.py run` runs the region-memo accelerator `tools/py/bbtools/regaccel.py` (blocks of 6,
exact, step counts included), checkpoints it, and logs the block list each time the head is at the right end
(runs of `111110` between separators of 7 ones, the end of 8 ones). `py/ratrack.py test` checks the decoded
snapshots against a direct run: 11 of 11 up to 2·10^9 steps agree. The list has the same shape as for
1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD: the last block is the far-end countdown, worn down by one per arrival.

| steps | event |
|---|---|
| ~10^500 | the last block (19,879 at 10^500) runs out; 129,755 becomes the last block; end `8 0`; no halt |
| 10^500 to 10^5138 | it loses about 15.7 per decade (761 at 10^5091) |
| 3.8589218·10^5137 | **the last block runs out, no halt**; the 10^9 block in front of it becomes the last block. At the same time middle blocks of the list run out and the front is rebuilt from small timers, so the step count stays at 3.8589218·10^5137 for about 20 minutes of the run (this is where the 20-minute run of 18 November stopped: the same step count, 3.85892·10^5137) |
| 10^5138 to 10^9138 | the front regrows past the old blocks and the run speeds up again |

At the checkpoint the end of the list is `... [8] 10^35, 1,900,754,236 (last block), end 8 0`; the logged run went on
to about 5·10^11138 steps before it was stopped (the bound is the checkpoint, which is exact and can be resumed).
**Next deciding event:** that last block, losing about 16 per decade, runs out near 10^(1.2·10^8) steps (a
forecast from the rate, not a run).

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/ratrack.py test 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 6 2e9
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/ratrack.py run 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 6 3600 ckpt=/tmp/m3.pkl every=100 hb=60
```

## Level tower: period skips with residues (4 December 2026, stack-family thread)

**No halt through 21 further timer run-outs, to more than 2^(6.2·10^1343) right-end visits** (so more than
10^(10^1343) steps) — a **heuristic** result: exact regaccel between jumps, but each jump extrapolates an observed
period law, and huge counts are carried only by residues and sizes. The run-out that the countdown hunt forecast
"near 10^(1.2·10^8) steps" (the last block 1,900,754,236) was passed at visit 950,537,0xx with no halt.

**The arrival map.** Sample the tape at every *arrival* (head at the right end facing blank tape, as in `ratrack.py`).
The tape is then `[front blocks] F T_n ... T_2 T_1`, blocks of the word `111110` (DeepMind's digit stacks, digit = run
length). Measured on the exact run (`py/pskip.py` logs, `arr.py`/`fmap2.py` in the work folder):
- the timer k places from the right end loses exactly 2·4^(k−1) words per arrival (2, 8, 32, 128, ... ), i.e.
  30·4^(k−1) per period — **the same timer law as the base-4 odometer twins** 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE /
  1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD (9, 24, 96, ... cells there);
- the front repeats a fixed cycle of 15 arrival shapes (blocks below 2^32 that count up and collapse); the big front
  block F is multiplied by 3 twice per period and loses 2·4^n words per arrival: F → 9F + c per period;
- when a timer runs out, the right end and the front reorganise for a few dozen arrivals (computed exactly by
  regaccel), and later F is pushed into the timer list and a new F starts. So every new timer is about 9^(lifetime of
  the timer that ran out before it): a level tower (H2), exactly the shape of the busycoq PR 66 / PR 75 proofs.

**Method** (`py/pskip.py`, `py/res.py`). The exact region-memo accelerator `tools/py/bbtools/regaccel.py` runs the
machine; at each arrival the run-length tape is recorded. When the shapes of the last 2P arrivals repeat with period
P and every big count follows one law c → a·c + b over the last two periods (a = 1: timers and translations;
a = 9: F), the run jumps K periods at once, K chosen so that the shortest-lived shrinking count keeps 4 periods of
margin (its run-out is then computed exactly by regaccel). Counts beyond 20,000 bits become `Res` values: integer
combinations of *atoms* known by residues modulo 2^3000·3^1500·5^400·7^200·11^50·13^50 (shrinking under division)
and by size; quotients split atoms so that x − bd·(x div bd) stays exact; every comparison whose answer is not
determined by sizes (8× apart) raises instead of guessing. When the binding timer is itself a `Res`, K is a `Res`
and 9^K is computed from K's residues (Carmichael exponents); this is the tower level.

**Checks.** `py/pval.py`: the skip-run (4 jumps, 6,540 extrapolated arrivals) and plain regaccel give the identical
tape at arrival 7,000. `py/pval2.py`: the `Res` run (cap 3,000 bits) and the exact skip-run agree at arrival 178,449
(11 jumps; 3 counts held as residues, residues and sizes match). `py/pval3.py`: the tower-level jump formula
(9^K F + b(9^K−1)/8 with K known only by residues) agrees with exact arithmetic on 30 random cases. regaccel itself
was checked against direct runs before (`ratrack.py test`, 11/11 to 2·10^9 steps). Not checked: that the period law
keeps holding inside a jump (the extrapolation), and the size estimates of `Res` values (only used with a margin of 3 bits).

**Run-out events passed (binding timer, its size, arrival count afterwards):**

| level | timers that ran out (size in words), in order | right-end visits reached |
|---|---|---|
| 1 (exact timers, F held by residues) | 1,863,041,528 (the forecast event, at visit 950,537,0xx); 2^54; 2^74; 2^119; 2^215; 2^394; 2^881; 2^1307; 2^2519; 2^4468; 2^8532 | ≈ 2^8531 |
| 2 (timers held by residues, jump length a residue value) | 2^6,280,0xx; 2^200,856,7xx; 2^(6.6·10^12); 2^(2.8·10^13); 2^(1.4·10^15); 2^(7.3·10^33); 2^(4.7·10^34); 2^(9.0·10^38); 2^(2.5·10^117); 2^(2.0·10^392); 2^(1.1·10^1033) | ≈ 2^(6.2·10^1343) |

(Between these, the inner counters of the front run out and are rebuilt many times; those are computed the same way.)

No step of the run halted, needed an undecidable comparison, or failed; the run stopped at its 23-minute limit.
Logs and checkpoints (pickles of the runner): `/mnt/project-files/stackfam/stride-base4/logs/` (res7.log level 1,
res10.log level 2, `1RB1LD_level2_binds.txt`), `/mnt/project-files/stackfam/stride-base4/ckpt/`.

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/pskip.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 6 1380 cap=20000 res log=30 maxK2=10000000 vj ckpt=/tmp/m.pkl
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/pval.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 6 7000
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/pval2.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 6 150000 3000 3000
```

**Next.** The run continues from the checkpoint; it slows at each run-out (the front rebuild is run arrival by
arrival with large `Res` expressions). For a proof, the period map (15 arrivals: F → 9F + c, timers −30·4^(k−1)) and
the run-out map have to be proved symbolically for all values (symtm/Lean), then an invariant on the timer list and its
residues has to rule out the halting doorway (DeepMind: BR on a right digit 1); the data so far say the doorway is
never met at run-outs.

## Where a halt can come from: a timer born with 4 words (4 December 2026, level-tower thread)

**A run-out of the last timer halts when the timer next to it is left with 4 words, and in no tested case where the
next timer is left with more than a few words** (trusted computation on perturbed tapes; tapes of other shapes were
not tested). DeepMind's reduction says the machine halts
only when B, moving right, enters a block of 1s whose length is 2 mod 3. In the timer picture of the section above
(T_1 the last timer, losing 2 words per arrival; T_2 next to it, losing 8), `py/haltscreen.py` takes a real arrival
tape of the exact run, overwrites timer counts, and runs on exactly with regaccel. About 1,300 such tapes:

- At arrival 44 (timers 9, 913, 36,139, ... words), T_1 := a and T_2 := b blocks for a = 1..16, b = 1..40 (640
  tapes, 25 arrivals each): the 9 tapes with b = 4a + 1 halt, 0 to 6 arrivals later, and no other. (A block count is
  the word count plus one here, so in words this is T_2 = 4·T_1 + 4; for a ≥ 10 that b lies outside the grid.)
- One level up, T_2 := a and T_3 := 4a + o for o = −3..5: only o = 1 halts, and only when T_2 has become the last
  timer (a = 47, 64, 81). When T_2 runs out while T_1 is still there (a = 30), no variant halts. Pairs higher in the
  list that run out together (positions 5 and 6, 6 and 7, at arrival 1,330; 45 tapes): no halt.
- T_1 alone, a = 2..73 (every parity and every phase of the 15-arrival front cycle): no halt. Random values 1..60
  for the lowest 7 timers, or 1..20 for the lowest 3 (300 tapes): one halt, at T_1, T_2, T_3 = 3, 4, 19 blocks, a
  tape on which all three run out within the first arrival. So when several timers run out at once the diagonal is
  not the only halting case; but every halting tape found has the timer that is next in line nearly used up (a few
  words) when T_1 runs out.
- The mirror sibling 1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC (same table): at its arrival 12, a = 1..6,
  b = 1..29, exactly the tapes with b = 4a + 1 halt.

T_2 − 4·T_1 does not change while both count down, so it is the number of words T_2 has left when T_1 runs out,
that is, the size of the next last timer at its birth. With two timers in play a halt needs it to be exactly 4; with
more, it needs at least a timer that is nearly used up at that moment.

**No remainder decides this.** The timer in second place is 0 mod 4 at many arrivals, and newborn last timers can
be 0 mod 4 and even 4 mod 64 (the one born at about 2^393 arrivals, of 881 bits). So the halt is an exact
equality, which is the case where the residue technique of busycoq PRs 64, 66 and 75 (`tools/py/bbtools/towerres.py`)
fails (see the H2 note, feature 3). What rules a halt out at a run-out is the size of the new timer.

**Every birth of a last timer along the deep run** (`py/births.py`, the period-skip run of the section above with
residues; heuristic in the same way): new last timers of 16, 59, 870, 32,481, 139,257 words, then 2^31, 2^119,
2^215, 2^394, 2^881, 2^1307, 2^4468, 2^8532 bits, then (held by residues) about 2^200,856,788,
2^6,640,363,924,521 and 2^(4.7·10^34), in 20 minutes. None is near 4, so none of these run-outs could halt. A new
last timer is what is left of an older, much larger timer, so a halt needs a coincidence between numbers that are
towers at the second level. A proof of non-halting would have to rule that coincidence out exactly, from the exact
level map. Residues alone cannot do it.

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/haltscreen.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB grid 44 25 1:17 1:41
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/haltscreen.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB pair 44 30 2 30,47,64,81 -3,-2,-1,0,1,2,3,4,5
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/py/births.py 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 1300 /tmp/births.txt
```

## Pages

- [`pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/explainer.html`](../../pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/explainer.html)
- [`pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/proof-status.html`](../../pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/lean/check.sh
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB 100000000000     # running 100000000000 501961
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`](../1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/README.md): rename A→B, B→C, C→A, D→E, E→D, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
