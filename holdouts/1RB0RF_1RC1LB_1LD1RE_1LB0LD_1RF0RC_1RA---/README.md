# 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---

bbchallenge id 95121, group G12. Whether it halts from blank tape is **open**. Family: two-level block counter (fast tail, walking block in a unary list).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1RC | 1LB |
| C | 1LD | 1RE |
| D | 1LB | 0LD |
| E | 1RF | 0RC |
| F | 1RA | --- |


## The whole run as a map on one number (26 December 2026)

This replaces the open points about rebuilds below: the transient has a rule, and the second kind of stretch is part of it. Proved in Lean
for all sizes (`lean/Rebuild.lean`, axioms propext, Classical.choice, Quot.sound).

Left of the head the tape spells a binary number of L bits, two cells per bit (`1 b`); right of the head a second one, five cells per bit
(`b 0 0 0 0`). Every round trip adds 1 to both (`inc`). When the left one is full it starts again from 0 and the right one, Z, is
one cell out of step (`over`). The machine then reads Z in base 4, lowest digit first, up to the first digit 2 or 3 (`eat_sound`), and the two
are in step again. With j digits before the stop

    L' = L + 3 + 5j,     Z' = 2^L' + floor(Z / 2^(2j+1)) - v,     v a small number (at most 5j + 3 bits) that depends only on the digits read

- `epoch`: the machine goes from the tape of (L, Z) to the tape of (L', Z') = `next (L, Z)`, for every L and every odd Z with 3 <= Z < 2^(L+1).
- `next_none_iff`: `next` has no value exactly when Z has only the digits 0 and 1 in base 4.
- `halts_needs_low`: **if the machine halts from blank tape, some number of the orbit of (6, 61) has only the digits 0 and 1 in base 4.**
- `far_kernel`, `far_native`: no halt in the first 2^8000 steps (kernel), 2^850000 steps (`native_decide`, 100,000 rebuilds, 20 seconds).
- `lean/Queue.lean`: the queue version below, proved. Z is kept as a small low part and the list of gaps between its 1s; `stepQ_ok`: one step of the queue is the map `next`;
  `far_queue`: n + 1 steps to a state with L bits give 2^(L - 1) steps of the machine without a halt. `lean/QueueRun.lean`, `far_queue_native` (`native_decide`, 300,000,000 rebuilds,
  L = 2,567,409,586; 3 minutes, 7 GB, with `lean/check_queue.sh`): **no halt in the first 2^2,567,000,000 steps**, more than 10^772,000,000.

L is half the single block of the table below: 14, 37, 40, 48, 76, 84, 87, 95.

**A billion rebuilds** (`c/rebuild_queue.cpp`; the map is proved, this program is not; `lean/Queue.lean` proves the same idea and runs 3·10^8 rebuilds). Z is a queue of bits: 2j + 1 bits leave at the low end and one new 1 enters at the
top, 7j + 4 places above the last one, so a rebuild costs a few operations however long Z is. After 10^9 rebuilds (45 seconds) L = 8,558,114,276: more than
10^2,570,000,000 steps, no halt. j is 1.11 on average, at most 1,845, and odd in 35.4% of the rebuilds. Same L as the map on whole numbers after each of the first 10,000 rebuilds.

**Such numbers can halt.** From the tape of L = 8, Z = 273 (10101 in base 4) the machine halts after 10,412,063,876 steps (`c/run_from.c`, cell by cell). Following the rules of
`OUTSIDE.md` on from every number with digits 0 and 1 and top bit 24: 330 of 2,048 halt, 1 loops, 1,717 go on. So the tracker's "halts if and only if" quoted there, if it means these numbers, is right only in one
direction: L = 4, Z = 17 (101 in base 4) loops.

**Odds** (rough, not a proof). A low number needs every gap between neighbouring 1s of the queue to be even, and a gap is 7j + 4. After 10^9 rebuilds the queue has 726,407,547 gaps, 257,224,372 of
them odd, the last one 97 bits below the top. Only the lowest bits change otherwise, so no low number can come before the low end has passed that gap, more than 2·10^9 rebuilds later (3.2 bits leave per rebuild).

The gaps are not independent, and a coin model (about 10^-(1.4·10^8)) is far too small. Stretches with even gaps only occur at all lengths, about 9 times fewer per doubling (last lines of `rebuild_queue`):

| rebuilds | bits in the queue | longest even stretch | 2^8 to 2^9 bits | 2^9 to 2^10 | 2^10 to 2^11 | 2^11 to 2^12 |
|---|---|---|---|---|---|---|
| 10^6 | 8.5·10^6 | 696 | 231 | 14 | 0 | 0 |
| 10^7 | 8.6·10^7 | 2,274 | 2,484 | 286 | 19 | 3 |
| 10^8 | 8.6·10^8 | 4,096 | 24,368 | 2,908 | 259 | 21 |

Carried on to a stretch as long as the queue at 10^9 rebuilds this gives about 10^-19, and less later. A long stretch has to grow out of shorter ones (below), which makes it rarer still, so this is meant as "at most about".

**Why such stretches occur.** Away from the top, a rebuild is one map on whole numbers, F(Z) = floor(Z / 2^(2j+1)) - v, which does not know L. A long gap in the queue is a finite number with only 0s above it, and one of two things
happens: the reading runs into the gap (then j is large, and a new gap of 3.5 times the length is made), or v is larger than what is left below the gap, the subtraction borrows, and the gap turns into 1s, a negative number for F.
Every odd negative number down to -20,001 ends in one of five cycles that contain odd j, with one exception: -13 is a fixed point of F with j = 0, and no other negative number leads to it. If a gap of s bits is filled so that exactly -13 is left, some s
rebuilds in a row have j = 0 and make an even stretch of about 4s bits. Per passage through the queue a stretch grows at most 4 times, the queue 3.5 to 4 times (`rebuild_map.py cycles 20001`).

What a proof would need: in every window of rebuilds as long as the queue, one odd j.

```sh
g++ -O3 -march=native -o rebuild_queue holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/c/rebuild_queue.cpp && ./rebuild_queue 1000000000    # 45 seconds, 3 GB
python3 holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/rebuild_map.py check 1500000        # the first numbers on the tape
python3 holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/rebuild_map.py low 24               # what low numbers do
gcc -O2 -o run_from holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/c/run_from.c && ./run_from 8 273 60000000000    # the halt, 40 seconds
```

## The picture

The same model as for [`1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`](../1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---), in another coding. At the moments the head is in C on a 0 just
right of a 1 the tape is

    1^b0 0 1^b1 0 ... 0 1^bk 0 1 0 1^l  C>  0^g1 1 0^g2 1 ... 0^gr 1

a list of blocks (the interior), a block of one 1, a last block l and a zone of single 1s. In a *regular* configuration
b0 is even, the other b_i are odd, l is a positive multiple of 5, g1 is a positive multiple of 5 and the other gaps are
4 mod 5. One *sub-round* (to the next such moment) does two independent things:

- **W** on the interior: `(..., x, 2a+1) -> (..., x+2, 1, ..., 1)` (a blocks of 1). In digits a_i = (b_i - 1)/2: drop the
  last digit a, add 1 to the one before, append a zeros.
- **the counter**: l and the zone are a binary counter; l + segments = 5(m + 1) during the 2^m sub-rounds of round m
  (`enc`/`dec` in `py/model.py`).

A list with digits a_1..a_k is a single block after exactly T = sum_i 2^(a_i + ... + a_k + k - i) steps of W. With a
single block left the sub-rounds are irregular for a while (the *transient* of a rebuild), then regular again with a
longer list. No rule is known for the transient. All of this is observed and checked against the machine, not proved.

| rebuild | single block | sub-rounds so far | list afterwards |
|---|---|---|---|
| 1 | 28 | more than 2^12 | `2 1^8 15 1^10 9 1^5` |
| 2 | 74 | more than 2^35 | `2 1^36 5` |
| 3 | 80 | more than 2^39 | `2 1^37 9 1^5` |
| 4 | 96 | more than 2^47 | `2 1^44 3 5 11 1^17 5` |
| 5 | 152 | more than 2^75 | `2 1^73 9 1^5` |
| 6 | 168 | more than 2^83 | `2 1^83 5` |
| 7 | 174 | more than 2^86 | `2 1^85 7 1^2 5` |
| 8 | 190 | more than 2^94 | `2 1^93 7 1^2 5` |

`py/model.py run` takes regular sub-rounds by arithmetic and everything else by direct simulation (`c/trans.c`): 3,792
rebuilds, more than 2^31,736 sub-rounds, no halt. Some transients contain a second kind of regular stretch
(the block before l is 2l/5 + 1, the list counts the sub-rounds upwards in binary, a zone gap of 5q + 4 cells is used up
in about 2^(q+1) sub-rounds); the run simulates these cell by cell (q = 24 in transient 1,504) and stops after rebuild
3,792 at one that is too long.

## What is established

**Proved in Lean, kernel only** — The halting configurations: The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. (`step_none_iff`, `lean/Blank.lean`)

**Proved in Lean, kernel only** — No halt in the first 10,000 steps: The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. (`blank_runs_kernel`, `lean/Blank.lean`)

**Proved in Lean with `native_decide`** — No halt in the first 107 steps: The same run, evaluated by compiled code. (`blank_runs_native`, `lean/Blank.lean`)

**Computed (trusted C/Python)** — No halt in the first 109 steps: The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 203 cells have been visited and 70 of them hold a 1. (`holdouts/triage.json`)

**Proved in Lean, kernel only** — Three rounds of the run, for any tape further left: Three consecutive rounds of the run from blank tape (between moments the head is in C on the first 0 right of everything written), each proved for every tape left of the cells it visits, with its exact step count. (`lean/Rounds.lean` (generated by `py/gen_rounds.py`))

**Computed (trusted C/Python)** — Doubling rounds: No halt in 10^9 steps. Between consecutive moments the head is in C at the right end on a pure block tape the last block grows by 5; from step 3·10^5 on each round takes twice the time of the one before plus a small constant c (c = 5 or 9 during a walk, between −55 and 33 when the list is rebuilt). (`tools/c/tmrun.c` (`at C R`))

**Computed (trusted C/Python)** — Between rebuilds: a binary counter that applies one list operation per tick: The same model as for the sibling `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`, in another coding. At the moments the head is in C on a 0 just right of a 1, the tape is a list of blocks of 1s separated by single 0s (the interior), then a block of one 1, a last block l, and to the right of the head a zone of single 1s. Call it regular if the first block is even, the other interior blocks are odd, l is a positive multiple of 5, and the gaps of the zone are 0 mod 5 (the first, counted from the head) and 4 mod 5 (the others). From one such moment to the next (a sub-round) the interior takes one step W: (..., x, 2a + 1) becomes (..., x + 2, 1, ..., 1) with a blocks of 1. The last block and the zone are a binary counter: with segments s_1 = g_1, s_i = g_i + 1, a last block l > 5 becomes a new first segment l − 5 and l = 5; with l = 5 the n leading segments equal to 5 are removed, the next segment loses 5 cells (blank tape supplies them if there is none) and l = 5n + 10. So l plus the segments is 5(m + 1) for 2^m sub-rounds (one round), then m grows by 1. Checked against the machine one sub-round at a time: of the 400,000 sub-rounds after step 1,399 (16 million steps) the 399,965 regular ones all follow this; the other 35 are the transient of the first rebuild. Observed and checked, not proved. (`holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/model.py` (`check 400000`))

**Computed (trusted C/Python)** — The list is the binary expansion of the time it has left: With digits a_i = (b_i − 1)/2, W removes the last digit a, adds 1 to the digit before it and appends a zeros. A tail (..., q, a) becomes (..., q + a + 1) after exactly 2^a steps, so an interior with digits a_1, ..., a_k is a single block after exactly T = Σ_i 2^(ai + ... + ak + k − i) steps of W. (This is arithmetic on the rule W, not on the machine.) Checked on the machine: the model predicts the single block at sub-round 7,964 of that run and it is there; and after the first rebuild the lists at six ends of rounds, up to step 1.07·10^10, are those of a direct run of the machine (`2 1^7 3 1^3 7 1^10 7 3 1^4 | 1 | 120` at step 335,864,993, ..., `2 1^6 3 15 1^10 7 3 1^4 | 1 | 145` at step 10,737,738,872). (`holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/model.py` (`check 400000`, `rounds`))

**Heuristic / observed** — 3,792 rebuilds without a halt: A run that takes the regular sub-rounds by arithmetic (any number at once, with the two rules above) and gives everything else to the machine itself, cell by cell: the transient after each single block. It passes 3,792 rebuilds; by then the counter has made more than 2^31,736 sub-rounds, so the machine more than 10^9,553 steps. A halt could only be found by the direct part and none was. The arithmetic part rests on the two rules above for all sizes, which are checked, not proved. The run stops there for a practical reason. Some transients contain a second kind of regular stretch (observed, not modelled): the block before the last one is 2l/5 + 1 instead of 1, the list counts the sub-rounds upwards in binary instead of downwards, and a gap of the zone of 5q + 4 cells is used up in about 2^(q+1) sub-rounds. The 1,504th transient has one with q = 24, which the run simulates cell by cell (about 10^9 steps); after rebuild 3,792 comes one that is too long for that. (`holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/model.py` (`run 3792`), `c/trans.c`)

**Open** — Does it halt from blank tape?: Not known. It halts only if some number of the map above has nothing but the digits 0 and 1 in base 4 (proved). The sibling `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`, which follows the same model, has tapes of its own shape that halt, so the shape alone is unlikely to decide this machine either.

## For later

1. Show that every window of rebuilds as long as the queue has a rebuild with j odd; with `halts_needs_low` that would prove that the machine never halts.
2. Do the same for the relatives with a counter of this kind; the queue makes their runs as cheap.

## Reproduce

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/lean/check.sh
gcc -O2 -o triage tools/c/triage.c && ./triage 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA--- 1000000000
python3 holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/model.py check 400000     # machine against model, sub-round by sub-round
python3 holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/model.py rounds           # round ends after the first rebuild against a direct run
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA--- 20000000000 at C R 2000     # that direct run (1 minute)
python3 holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/py/model.py run 3792         # the hybrid run (2 minutes)
```

Pages: [`explainer.html`](../../pages/holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/proof-status.html).

## chain2x run (10 December 2026)

The split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on its mirror image (`--mirror`) from blank tape, reaches 3.31·10^165 steps without a halt (110-minute run; the longest earlier run reached 1.07·10^10 steps (list rebuilds checked against a direct run)). Its event tapes equal plain C simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.
