# 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF

bbchallenge id 99431. Both sides grow by sweeps; the tape is an irregular list with one long periodic block inside it (the word 1^7 00 1 00 repeated, 3,766 times at 8.8·10^8 steps) that grows steadily.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1LC | 0RD |
| C | 1LD | 1LB |
| D | 1LE | 0LF |
| E | 0RA | --- |
| F | 0LB | 1LF |

## What it does

Both sides grow (left like t^0.66, right like √t). At the left end the tape is a list of runs of 1s of length
3a + 1 separated by `00`, with one long **periodic block** in it:

    step 882,788,555:  E>0 1^17 0010 1^3 0 (01)^3 1^4 00 1^5 (001)^4 1^8 (001)^3 1^6 00 1^11 …
                       … (001111111001)^3766 00 (10011)^3 1^3 (001111100111)^5 00 …

(7,550 of the 7,582 runs of 1s have length 3a + 1; 7,574 of the 7,581 runs of 0s have length 2.) The block
`(001111111001)^3766` is the pair of runs 1^7, 1^1 repeated. At the right end (step 999,852,606) the same block is
written `(011011101011)^2687 … (01)^1608`. Outside the block the list is irregular.

In plain words: a sweeping machine that rewrites a list of numbers each time, in which one long regular stretch
keeps growing while the rest churns.

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift rules of the leftward sweep in B across `(01)^n` and `(011)^n` (`shift_l_B_01`, `shift_l_B_011`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.
- C (`tools/c/tmrun.c`, trusted): no halt in the first 1,000,000,500,000 steps (10<sup>12</sup>; 22 November 2026,
  about 70 minutes; 806,171 ones at the end).
- Lean, kernel only (`lean/EngineRules.lean`, written by `py/engine_rules.py`): 11 of the macro rules of DeepMind's
  busycoq PR 93 engine as they hold for this machine, for every count, including the 5 that differ from PR 93's table
  (see [PR 93's engine on this table](#pr-93s-engine-on-this-table-22-november-2026)), and the two moves by which
  the halving-chain engine crosses a digit to the right (`pr93_rightD0`, `pr93_rightD`).
- Lean, kernel only (`lean/LearnedRules.lean`, written by `py/prove_prules.py`): the 100 most used of the halving-chain
  engine's learned rules, for every count (see [A halving-chain engine](#a-halving-chain-engine-22-november-2026)).

- Lean, kernel only (`lean/ShortRules.lean`): eleven rules that cover every step of the run, and a halt exactly when
  `1000<B` is met (`next_form`, `halts_iff`, `blank_halts_iff`); see
  [Eleven rules](#eleven-rules-and-what-a-halt-seems-to-need-27-december-2026).

Everything else above is measured on runs (heuristic), not proved.

## Open

Whether it halts. The periodic block and the codes are measured; the irregular part is not understood.
Halting needs D reading 0 with a 1 to its left.

## For later

More than a day. Next: (0) the left-end counter of the halving-chain engine at 10^13 (see below) as a counter of its
own; (1) follow the periodic block over time (how many copies per left visit) and prove the
sweep across it with `symtm.prove`; (2) look at the irregular part as a list of numbers (runs 1^(3a+1)) and test
whether the sweep acts on it as a finite transducer.

## PR 93's engine on this table (22 November 2026)

**Result: the engine does not carry over.** The question stays open; no halt was found.

- **The table.** Exchange the names E and F, and replace the detour D0 `1LE`, E0 `0RA`, A1 `1RA` by the single step
  `1RA`. The detour ends in the same configuration unless the cell left of D is 1, where the machine halts. The table
  becomes G = `1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LE`. That is the table T3 of DeepMind's halting proof in
  [busycoq PR 93](https://github.com/ccz181078/busycoq/pull/93) (`1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---`) with
  one transition changed, E1. T3 erases the 1 and steps left twice (E1 `0LF`, F0 `0LB`). G keeps the 1 and walks left
  over 1s (E1 `1LE`). G has no halting transition. **This machine halts exactly when G's run from blank tape has D
  reading 0 with a 1 on its left.**
- **The rules.** PR 93's engine works with three configurations, `CfgR l r = l A> 0100 r`, `CfgL l r = l <B 1 r`
  and `CfgJ l r = l <C 100 r`, and the digit words `D n = 1 (11)^n 00`. Of its 18 basic rules, 14 hold here
  unchanged (direct simulation, counts up to 4, random tape around). The four that end in `CfgJ` (collision,
  collide, defect0, finishP) still end in `CfgJ`, but where T3 writes the digit `D (k+1)`, this machine writes
  `D k 10`. Lean proves 11 of the rules for every count, including all 5 changed forms (`lean/EngineRules.lean`). In
  none of the 18 rules does D read 0 next to a 1, so a halt can only come where an engine steps cell by cell.
- **Why PR 93's engine does not carry over.** For T4 (the table of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE) the
  same four rules only moved a carry from one digit to the next, so the engine's counting of calls (one call: from
  `CfgR l r` to `CfgL l s` without touching `l`) survived a patch. Here a call that collides leaves a `10 10`:
  PR 93's `call (D_j 10 D0 D0 r) (D_(j+1) D2 10 r)` becomes `D_(j+1) D1 10 10 r` (checked for j = 0 to 3). The next
  call that meets `10 10` does not return within the words it was given; it runs on into the tape beyond. In the run,
  repeated calls add `D1 D2` once per two calls. PR 93's batched calls (`doCallsD`) have no counterpart, and a new
  engine would need this machine's own call algebra.
- **What the tape looks like** (left-end visits, direct run to 3·10^10 steps). The tape is a list of digits `D n`
  with a few `10` defects. It holds halving chains, for example at step 12,537,719,512
  `D5773 D0 D0 D2884 10 D1440 10 D0 D0 D0 D720 D1 D359 D1 D179 D1 D89 …`, and growing periodic blocks:
  `(D2 D1)^15875`, `(D3 D0)^3841`, `(D0 D0 D3)^105`. The block `1^7 00 1 00` of the section above is `D3 D0 D0`.
- **Accelerated runs.** The accelerated simulator `rsim.py` (validated against direct simulation at 6 points up to
  10^10 steps) found no halt in 984,180,560,109,706,163 steps (9.8·10^17; 3 hours, 350 jumps). The recursive-rule simulator `tools/py/bbtools/rleaccel_rec.py` stalls
  near 10^8 steps (K = 2, 3, 6; 5 minutes each).
- **A faster port (22 November 2026).** `c/rsim_fast.cpp` is `rsim.py` in C++ with the same decisions, about 15 to 25
  times faster here (rules looked up by a running hash of the trailing cells, no string building in the rope
  tidying). It follows the same trajectory as `rsim.py`: with `rsim_screen.py`'s targets both pass 10^6, …, 10^13 at
  the same step counts with the same numbers of rules, learning calls, samples and jumps, and its tape matches direct
  simulation at 8 points up to 3·10^10 (`py/rsim_fast_validate.py`). It passes the Python run's 3-hour reach after
  212 seconds and found **no halt in 1,000,000,000,008,656,179 steps (10^18)** after 65 minutes; the decade after
  that had not finished 5 hours later (no jump: the sweeps are crossed one rule at a time, 7·10^9 rules by 10^18).
  The jumps are validated, not proved, so this bound rests on them. Progress comes in bursts and depends on where a
  run pauses between targets: with targets ×1.5 apart the same program stalled near 8.4·10^13 for an hour.

- **A chain-phase engine (26 November 2026).** `c/rsim_chain.cpp` is `rsim_fast.cpp` plus a macro step for the
  chain phases, where rsim's jumps never fire. At each increment visit the right tape is read as a chain of levels
  `1^(2a+1) 00` with short separators between them. One increment changes each separator and level by a rule that
  depends only on its neighbours (a radius-1 automaton, learned from exact increments). It also moves a few long
  blocks by fixed amounts and costs an affine number of steps in the counts. The cost is learned by perturbing each
  count and running the exact simulator. The engine takes a macro step only when every rule it needs is known, and
  only after the same pattern has been checked against an exact increment twice; any mismatch stops the run.
  Checks: in a run to 9.84·10^17 with every prediction re-simulated, there were no mismatches. All 2,796
  chain-phase exits (step count and a hash of the whole tape) are the same with and without macro steps, which
  stood in for 700,000 increments. It found **no halt in 3,588,977,699,892,617,375 steps (3.5·10^18)** in
  20 minutes. The macro steps rest on the learned automaton and cost model, which are checked, not proved, like
  rsim's jumps.
- **Cycles and checkpoints (28 November 2026).** Past 3.5·10^18 the chain stands still while a block near the right
  end alternates between two shapes, so the engine now takes one macro step per repeating cycle of up to 4
  increments (the learned rules are kept separately for each cycle length). Rechecked to 9.84·10^17 against the
  run without macro steps: all 528 shared exit points have the same step count and tape hash, and the final step
  count is the same. The engine also saves the tape to a checkpoint every 4 minutes and resumes from it (the
  project's `longrun` job `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF-chain-engine`). **No halt in
  80,750,788,992,831,569,943 steps (8.07·10^19).** There it slows again: a halving chain of `(01)^n` blocks has
  formed on the left side (`(01)^53511490`, `(01)^26755744`, `(01)^13377871`, `(01)^6688936`, …), which the
  engine, written for chains on the right side, does not read yet.
- **A general chain reader and counter skips (28 November 2026).** Seen at the turns, the tape past 8·10^19 is again
  a halving chain on the right, `1^107022950 (001)^3 00 1^53511489 (001)^3 00 1^26755742 10011100 …`, but the
  runs of 1s now have any parity, and each sweep turns them into `(01)` blocks and back. With `GEN=1` the engine reads a
  level as any run of at least 25 ones, with any separator between levels. It also takes a macro step over a cycle
  of up to 60 visits, trying every cycle length it has seen. The separators hold a binary counter (two
  separator words as digits, at positions 2 to 21), and each count costs two more visits per carried digit. With `COMP=1` the
  engine records composite steps: a run of macro steps that changes only separators 0..J+1 has a fixed effect on
  the low levels and blocks and an affine step count in the start state, and is replayed in one go whenever the
  same low pattern comes back (the counter skip). Check: from the 8.07·10^19 checkpoint, the run with composite
  steps visits 2,212 states inside the window that plain rsim (no macro steps) covered, and all 2,212 have the same
  step count and tape hash as plain rsim's. That is about 30 times faster here. **No halt in
  124,105,459,396,546,847,885 steps (1.2·10^20)** (the `longrun` job, running with `QMOD=0 COMP=1 GEN=1 PMAX=60`).
- **Checked separator costs (28 November 2026).** At 3.2519·10^20 the run stopped on its own check: a
  predicted cost was 20 steps off. The cost of the separators that a step leaves unchanged was taken from one
  linear system for all steps, and that is not exact. Now each new combination of a cost rule and separator
  changes is confirmed by an exact increment before it is used, a failed check drops the rule and the system
  instead of stopping, and a composite step is replayed only when all separators past it equal the ones it was
  recorded with. Old against new from the same checkpoint (3.246·10^20): all exits up to 3.2519·10^20 have the
  same step count and tape hash, after that the old counts are off by up to 1.3·10^7 steps (4·10^-14 of the
  total); both agree with the exact run (every increment simulated) on all 18 exits it reached. **No halt in
  329,016,578,448,307,158,206 steps (3.2·10^20).**
  The fixed engine continues the same job: **no halt in 1,039,059,597,867,949,002,442 steps (1.0·10^21)**
  (29 November 2026).
  Later the same day: **no halt in 22,987,450,974,844,679,376,125 steps (2.2·10^22)**.
- **Two speed-ups (29 November 2026).** (1) With `COMPG=1` a composite step may also be replayed when the
  separators past it differ from the recorded ones, once that combination has been confirmed: the next time the
  recorder rebuilds the same composite from single steps, its cost and effect must equal the stored one's (5
  mismatches in a 9-minute test, all caught; about 5 times faster). (2) At 2.67·10^22 the left side holds large
  blocks again, `(010110110111)^11703402998 … (01)^9750650092 … (01)^4875325039 …`, each changing by a fixed
  amount per visit, next to a block `(001001001111111)^57` that never changes. A macro step required every block
  to stay at 60 or more copies, so that one block stopped all of them. Now only a shrinking block needs the margin
  (about 300 times faster here). **No halt in 55,906,684,217,604,194,599,189 steps (5.5·10^22).**
- **Linear skips (29 November 2026).** Near 5.6·10^22 a macro step changes only the counts of large blocks
  (`(010110110111)^n` on the left shrinks by 8 per step), so the engine took about 10^10 identical steps one at a
  time. With `LIN=1`, when a step leaves levels and separators unchanged, it is repeated k times at once: block
  counts move by k times their change, and the cost, affine in the counts, sums to k·c + W·k(k−1)/2; k stops
  before any shrinking block falls under 60. Check, with k capped at 3,000 (`LINMAX=3000`): from the 5.6·10^22
  checkpoint, 1,362 visit states are shared with the run without linear skips, and all have the same step count.
  **No halt in 108,295,793,144,040,167,820,692 steps (1.0·10^23).**
  Past 1.08·10^23 a slower phase (one left block `(010110110111)^36306120927` and a new right chain) took
  about 4 hours; the same job then reached **no halt in 450,832,609,059,881,888,532,733 steps (4.5·10^23)**.
  A second phase of the same kind near 5.7·10^23 (left block `(010110110111)^83317262749`) took about 6 hours; on
  30 November: **no halt in 1,084,251,112,653,468,575,227,491 steps (1.08·10^24)**.
- **A bad tape, and guards (1 December 2026).** Between the checkpoints at 2.4346·10^24 and 2.4404·10^24 a macro
  step gave a run of 1s a negative length (`1^-2341784642` in a saved tape); after it the rule learner read past
  its scratch tape and the program crashed. The recorded bounds up to 1.08·10^24 come from before that, and the
  2.4346·10^24 checkpoint has no bad count. Now a single or composite macro step may not shrink a level below
  25 ones, a checkpoint with a zero or negative count is never written (`ck_save`) or accepted (`ckcheck`), and
  the learner stops at the end of its scratch tape. The run restarted from the clean checkpoint as the `longrun`
  job `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF-chain-engine2`. Check: from 2.43795·10^24, the run with linear
  skips capped at 3,000 and the run without them visit 22,788 common states up to 6.975·10^26, all with the same
  step count. **No halt in 697,545,681,914,174,875,899,603,449 steps (6.9·10^26).**
- **Further run (1 December 2026).** The same job went through a slow phase near 7·10^26 and another near
  3.35·10^27, each followed by a fast stretch; at 20:35 UTC: **no halt in 13,728,939,566,142,554,738,957,499,028
  steps (1.37·10^28)**.
- **A periodic slow phase, and the period skip (3 December 2026).** From about 20:35 UTC on 1 December the run
  crawled. The tape was an irregular part of about 300 cells on the left, then `(001001001111111)^M` and
  `(001110011111)^N` with N about 1.27·10^13. Each sweep eats one copy of the N block, and at 2·10^4 sweeps a second
  the block would have lasted about 10^5 hours. Hashing the tape at each left turn, with counts of 10^5 or more
  replaced by their word, shows that it repeats exactly every 5,386 left turns: per period N falls by 5,385,
  M grows by 5,028, everything else is unchanged, and the step cost of a period grows by exactly
  1,624,546,800 from one period to the next. The new mode `periodskip` in `c/rsim_chain.cpp` finds such a period,
  checks over three periods that every count and position changes by a constant and the cost by a constant second
  difference, predicts a further run of periods and compares the prediction with direct simulation (3, 20 and 200
  periods: exact matches of tape, state and step count), then skips as many periods as leave every shrinking block
  above 10^5 + 4 decrements. From the last checkpoint (1.3729·10^28) it skipped 2,361,548,376 periods to
  18,259,950,871,396,835,456,549,613,704 steps. A skip from a checkpoint 40 hours earlier reached the same tape at
  the same step count (both meet at the first left turn with N ≤ 10^5: 18,259,950,887,387,771,505,622,346,024).
  When the N block runs out, the accelerated simulator's jumps take the run to 1.17·10^31 within seconds, and the
  chain-phase macro steps take over again. Check: from the skip, the run with linear skips and composites and the run
  without them share 2,129,368 visit states up to 1.17·10^31, all with the same step count. **No halt in
  11,739,960,658,092,436,307,838,884,036,274 steps (1.17·10^31).** The `longrun` job
  `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF-chain-engine3` continues; `c/run_chain.sh` tries a period skip before
  each chunk.
- **Checked jumps to 1.05·10^33 (9 December 2026).** Past 2.4·10^32 the main job jumped, within one checkpoint
  window, to 2.0·10^36, and a rerun from 1.17·10^31 with the same settings slowed at 7.0·10^34; neither is
  recorded. A third rerun from 1.17·10^31 (`longrun` job `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF-split`) kept
  every checkpoint and stopped at 10^33. Replaying its fast stretches with every jump logged shows 12 jumps of
  10^9 repeats or more: ten between 2.9·10^31 and 5.7·10^31 (3 visits per repeat, as in the counter phases) and two
  from 5.7·10^31 to 1.05·10^33 (249 visits per repeat, a block that shrinks by 166 and later by 8 per repeat). Each
  jump, cut to 2,000 repeats, gives the same tape, state and step count as direct simulation of those repeats
  (`runto` or `landmark` mode), and the first of the last two also at 50,000. From a state on the last stretch
  (the main job's 2.4·10^32 checkpoint rebuilt from the jump), the period skip finds a period of 249 left turns,
  checks 50 periods by direct simulation and lands on the same tape as the jump (4·10^23 steps earlier, as it stops
  10^5 copies short). So all three runs were in the same phase at 2.4·10^32, and the later difference is speed, not
  disagreement: past 1.05·10^33 the tape holds counter phases (`(010110110111)^n` beside a chain of runs of 1s that
  double), which each run crossed at its own pace. **No halt in
  1,046,576,252,455,039,969,828,994,237,482,755 steps (1.05·10^33).**

The same table from other starts: 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF (start B),
1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF (start C) and 1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF (start D). The same
changed rules apply to all four.

## A halving-chain engine (22 November 2026)

**Result: no halt in 2·10^17 steps of an exact engine that never jumps, and the engine's rules are proved, not
measured.** The question stays open. The 10^18 bound still rests on the accelerated simulator above.

- **The engine.** `c/hce.cpp` runs the reduced table G. The tape is two stacks of tokens around the head: digits `D n`
  on the right, `S n = 1 (01)^(n+1)` on the left, raw bits, repeated words, and *segments* (long lists of digits, kept
  as runs of repeated patterns and crossed in one move using their sum). The head is in one of PR 93's three modes R, L,
  J or a plain state. Crossing a digit or a segment uses rules proved in Lean (`pr93_rightD0`, `pr93_rightD`,
  `pr93_left`, `pr93_leftJ`). Everything else simulates a small window of tokens cell by cell. When a count in the
  window is large, the engine applies a rule learned from five probe runs with counts `base + 6t`.
- **The learned rules are proved.** `py/prove_prules.py` states each learned rule for this machine, detours
  included, for every t and every tape around the window, and `bbtools.symtm` proves it. All 3,481 rules learned on
  the way to 10^13 steps are proved this way (1,614,984 uses). Lean's kernel checks the 100 most used
  (`lean/LearnedRules.lean`, 74% of the uses, in CI). Checking all of them takes hours: some proofs hit the kernel's
  time limit and would need a different proof shape.
- **The halt test.** A halt (D reading 0 with a 1 on its left) can only happen in a cell-by-cell window. A window
  whose leftmost cell is D reading 0 is made wider first, so the cell to its left is always known. In the run below
  this never happened.
- **Checked against direct simulation.** The tape equals a direct simulation of G at 10^5, 10^7, 10^8 and 3·10^8
  steps (`hce check`).
- **The run.** `NOBLK=1 NOCYC=1 hce export 2e17` (no jumps of any kind): 200,000,000,629,086,925 steps of G without a
  halt, in 27 minutes (10^17 after 21 minutes). The machine itself takes 2 more steps per detour, so this is also a
  bound for the machine. By then the engine has learned 3,843 rules; the 3,481 learned by 10^13 are the ones proved
  above. Event counts grow about ×3 per decade of steps: the engine is exact but does not batch whole far passes.
  Runs toward 10^18 ran out of memory (14 GB) somewhere between 2·10^17 and 5·10^17 steps, in a jump of several GB
  within a minute; the cause is not found yet. The segments' runs take 32 bytes each (16 million runs at 10^17).
- **What it shows.** Around 10^12 steps the left end of the tape is exactly periodic: every 83 far passes it eats 4
  copies of the block `D7 D0 D0 D2` and adds 166 `D0` digits further right. The engine can jump over such cycles
  (cycle detection on its event hashes; 2 jumps over 3,590 cycles near 10^12), but by 10^13 the left end has become an
  aperiodic, growing counter that eats `(D3 D0 D0)^58372` one copy per two far passes, and no further cycle repeats.
  The middle of the tape (mostly `D0`) is passed through unchanged. All activity is at the left end (runs `1^(3a+1)`
  used up 3 ones per far pass) and at the right end (two `D0` digits added per far pass, or a marker alternating `10`
  and `1010`).
- **Why it does not settle the question.** A proof needs the dynamics of the left-end counter, which is not
  understood. The engine is written for this table; `c/hce.cpp` holds G's table in three arrays at the top (TW, TM, TQ) and the halt test in `rawsim`,
  which is where a sibling table would change it.

## Eleven rules and what a halt seems to need (27 December 2026)

**Result: eleven short rules describe the whole run, and they are proved in Lean for every tape. A halt means exactly
that one local pattern is met. Measured: a simple condition on the tape holds at every stop of the real runs, and no
test tape that satisfied it halted. No proof that the machine never halts came out of this.**

`X>` and `<X` mean that the head is in state X on the first cell right (left) of the mark. The rules
(`lean/ShortRules.lean`):

| rule | | rule | |
|---|---|---|---|
| `A>1 → 1A>` | | `10<B → <B11` | |
| `A>00 → <B11` | | `100<B → <F011` | |
| `A>010 → 101A>` | | `0000<B → 0A>111` | |
| `A>011 → 01A>0` | | `1<F → <F1` | |
| `1<B0 → 01A>` | | `0<F → <B0` | |
| `1<B1 → <B00` | | **`1000<B` halts** | |

`next_form` says that one of the rules always applies, and
`halts_iff` that a configuration of this form halts exactly when it meets `1000<B` (`blank_halts_iff`: from blank tape).

**The tape as a list.** Look at the moments when the head stands in state A at the right end. Cut the tape between equal
neighbours into maximal alternating pieces and write down their lengths. A leftover `00` is the cut between two pieces
of even length. A piece of length 1 stands between two cuts.

**A learned automaton.** `data/rest_automaton.txt` is a finite automaton with 485 states that reads this list and says
whether the run from that tape halts. It was learned from runs of 8,000 steps. It is close but not exact: on 80,000 new
random lists (15,806 of which halt within 20,000 steps) it missed 763 halts and predicted 383 that did
not come.

**Seven states are enough for the real runs.** In 10<sup>10</sup> steps from blank tape (43,354 stops) the lists lead
through only 7 of the 485 states, and so do those of the runs started in states B, C and D (73,923 stops in
5·10<sup>9</sup> steps each; these are the three related holdouts below). A list stays in the seven states exactly
when none of these four things occurs in it (checked against the table on 400,000 random lists). Here d is the length of
the first even piece right of a leftover `00`:

1. a piece of length 1 mod 4 between the `00` and that even piece (only lengths 3 mod 4 may stand there);
2. d ≡ 2 mod 4 or d = 4, and the next piece has length 1;
3. d ≡ 0 mod 4, and after it any number of pieces of length 1 mod 4, then a piece of length 2 mod 4, or one of length
   3 mod 4 followed by one of length 1;
4. outside the stretches of items 1 and 3, a piece of length 1 straight after an odd piece of length 5 or more.

Of the 80,000 random lists, 35,529 stay in the seven states and **none of them halts**; of the other 44,471,
15,806 do.

**Why this is not a proof.** The seven states are not closed: from 60,000 random lists inside them, followed over
5.2 million stops, the list left them 26 times (it came back each time, and nothing halted). The set also says nothing
about the configurations between two stops. Using the learned automaton for the left part of the tape and the exact right
part, a search for a closed set reaches a halt for all four starts. Learning the left part anew from the mistakes of such
a search kept growing: 3,908 and 1,190 states after 34 rounds, for the starts A and B, without closing.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/lean/check.sh
python3 holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
python3 holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/py/engine_rules.py   # rewrites lean/EngineRules.lean
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF 10800
python3 holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/py/rsim_fast_validate.py 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF 1e6,1e8,1e10,3e10
g++ -O2 -std=c++17 -o rsim_fast holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/c/rsim_fast.cpp
DECADES=1 ./rsim_fast 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF run 3900 out.json   # passes 10^18
g++ -O2 -std=c++17 -o rsim_chain holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/c/rsim_chain.cpp
LOGEXITS=1 ./rsim_chain 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF chain 1e25 1200 2   # 3.5*10^18 in 20 min
CKPT=ck ./rsim_chain 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF chain 1e25 10800 2   # checkpoints in ck/, resumes from them; 7.6*10^19 in 80 min
LOGEXITS=1 ./rsim_chain 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF chain 1e17 3000 100000000   # no macro steps: same EXIT lines
g++ -O2 -std=c++17 -o hce holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/c/hce.cpp
NOBLK=1 ./hce check 1e5 1e7 1e8 3e8                    # tape equals direct simulation of G
NOBLK=1 NOCYC=1 ./hce export 1e13 rules13.txt          # 15 seconds; the learned rules
python3 holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/py/prove_prules.py rules13.txt LearnedRules.lean 100   # symtm proofs
NOBLK=1 NOCYC=1 ./hce export 2e17 rules.txt            # 27 minutes, no jumps
D=holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF
g++ -O2 -std=c++17 -o rest_automaton $D/c/rest_automaton.cpp
./rest_automaton $D/data/rest_automaton.txt test 77 40000 20000      # and seed 78: the automaton against direct runs
./rest_automaton $D/data/rest_automaton.txt run A 1e10               # 75 seconds; B, C and D with 5e9
./rest_automaton $D/data/rest_automaton.txt carry 9 60000 100000     # how often the seven states are left
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF 1000000500000   # about 70 minutes
```

## No halt in 10<sup>13</sup> steps, in Lean (27 December 2026)

`rsim_long` (`lean/RSimLong.lean`, `native_decide`): no halt in the first 10<sup>13</sup> steps from blank tape, by the
checked accelerated simulator `tools/lean/TM/RSim.lean`, in which every move and every jump over repeated stretches is
proved. The bound in Lean was 10<sup>7</sup> before. `rsim_1e8` (`lean/RSimBound.lean`) is a shorter run in `check.sh`. The runs of
the tools that are not proved go further.

```sh
holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/lean/check_big.sh      # about 6 minutes
```

## No halt in 9.8·10<sup>17</sup> steps, in Lean (27 December 2026)

`runs_far` (`lean/RSimFar.lean`, `native_decide`): no halt in the first 9.8·10<sup>17</sup> steps from blank tape
(984,085,572,384,414,455 counted). It is the checked simulator of the section above, run further and in parts:

- `lean/RSimCut.lean` proves that parts of its run may be joined. A part starts the simulator afresh at a given
  configuration, with nothing learned, and makes 10,000,000 moves; it counts only if it ends exactly in the configuration
  where the next part starts (`far_runs`).
- `lean/RSimCutGen.lean` (a program, not part of the proof) finds the 39 configurations; Lean then makes the 39 parts at the
  same time.

Most of the time goes into the stretch from 4·10<sup>13</sup> to 10<sup>14</sup> steps, where the jumps hardly ever fire. After it a few
jumps bring the run to about 10<sup>18</sup>, where the next slow stretch begins; `c/rsim_fast.cpp` slows down in the same places.

```sh
holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/lean/check_far.sh      # about 14 minutes on 4 cores
```

## Pages

- [`pages/holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/explainer.html`](../../pages/holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/explainer.html)
- [`pages/holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/proof-status.html`](../../pages/holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF`](../1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF`](../1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF`](../1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
