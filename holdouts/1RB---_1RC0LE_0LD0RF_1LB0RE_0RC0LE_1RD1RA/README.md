# 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA

bbchallenge id 139516. One of the six-state holdouts whose halting from blank tape is open (group G11, family **two-ended counter, (10)^n left / 110 digits right**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1RC | 0LE |
| C | 0LD | 0RF |
| D | 1LB | 0RE |
| E | 0RC | 0LE |
| F | 1RD | 1RA |

## Status

Open. Lean (kernel): the halting configurations and bounded runs (`lean/Blank.lean`), the halt from `C> 1 1 1` (`halt_ctx`; that every halt passes through it is from the table)
and shift rules (`lean/Rules.lean`), 183 event rules for all sizes (`lean/Events.lean`). C: no halt in 10^11 steps.

## What it does

An **event** is the head in state D on cell 75 (cells from the start cell; 47,619,048 visits in steps 10^9-2·10^9).
From step 6.2·10^8 on the tape at an event is

    ... [left] D> c1 c2 0 [R] ...

- `left`: binary, 4-cell digits `0001` = 0, `0101` = 1, lowest digit next to the head;
- `c1 c2`: a phase, `00`, `10`, `01`, `11` = 0, 1, 2, 3;
- `R`: base 3, 3-cell digits `010` = 0, `110` = 1, `100` = 2, lowest digit first.

Each event moves the phase on by one. 0->1 and 2->3 add 1 to `left` (12n+8 steps, n carried ones); 1->2 adds 1 to
`left` and 1 to `R` (12k+12n+32 steps, k carried 2s); 3->0 changes nothing else (4 steps). So every 4 events add 3 to
`left` and 1 to `R`: after n phase cycles the left side holds 3n (+ a constant) in binary and the right side n in base
3. Example, events 20,505,785-20,505,795 (steps 1,000,000,037-1,000,000,285): the lowest three left digits go 000,
001, 010, 011, 011, 100, 101, 110, 110, 111, 000; R's lowest digit 2, 2, 0 (carry), 0, 0, 0, 1, 1, 1, 1, 2.

R gets a new digit at events 2·3^k+1 (55, 163, 487, ..., 86,093,443). The left counter's overflows send the head to
the left end (events 1,972, 71,015, 2,556,528 = steps 35,863,455, 153,303,963, 623,065,849; 2 new cells each time;
ratio about 36, so the next is near event 9.2·10^7, step ~3·10^9) and change the layout: from 1.5·10^8 to 6.2·10^8 the
junk word `0110 1101` sits between the head and `left`.

**Proved** (`lean/Events.lean`, kernel): the seven counter rules for every size (`t_ph01`, `t_ph23`, `t_ph30`,
`t_ph12_r0`, `t_ph12_r1`, `t_ph12_c_r0`, `t_ph12_c_r1`) and 176 rarer events mined from the run (`py/mined.txt`).

**Coverage** (3·10^9 steps, `evcov` with `c/rules.txt`): 92,035,010 events; the seven rules match 90,117,609
(97.9%), all 183 rules all but 158,814 (99.83%; the rest: events of the 1.5-6.2·10^8 layout and reorganizations).

**Where it can halt.** From `C> 1 1 1` it halts (Lean `halt_ctx`); every halt passes through it (from the table). In 3·10^9 steps C has `1 1` ahead 9 times: 7 before the first event
(steps 37 to 590,829) and 2 in uncovered events (step 2,425,727 at cell 45; step 153,303,845 at cell 63, the sweep of
the left-end visit at event 71,014). Never inside a proved rule. It follows (not as a theorem) that halting is a question about the sweeps of the
left-end visits.

## One round is one map on a word (25 December 2026)

`lean/Push.lean` proves a short form of the whole run (an instance of `tools/lean/TM/Push.lean`, which covers the 13 open
machines with the same six table entries up to names and mirror; kernel only). Between rounds the tape is a word y on
the right of the head, then the cells 0, 0, 1 going away from y with the head on the second in state D, and blank beyond. One round is

    y  ->  V(10 y)

where y is read away from the head and V is one visit: the head starts in state F on the 0 next to the word and comes
back out over that 0 in state E. The run gets there at step 27 with y = `1101`. **The machine never halts if every
round's visit ends (`not_halts_of_rounds`), and halts if one of them halts (`halts_of_round`).** This replaces no open
question: whether the visits always end depends on what comes up from deep in the word.

`tools/py/bbtools/push.py` follows the rounds with many visits at once: 8,000 rounds, more than 10^4758 steps, no halt
(trusted; `python3 -m bbtools.push check` compares it with the plain machine).

## A halt needs a word that is not whole digits and separators (25 December 2026)

Call the word y of a round *clean* if it is made of the digits `010`, `110`, `100` (0, 1, 2) and the separator `1010`,
with blank tape behind. `lean/Front.lean` proves (kernel only; written by `tools/py/bbtools/front.py`, general part in
`tools/lean/TM/Front.lean`):

- **A round that starts from a clean word always ends** (`round_ends`).
- **If every round leaves a clean word, the machine never halts** (`not_halts_of_clean_rounds`).

A visit adds 1 to a digit, passes one visit on when 2 becomes 0, and two through a separator. The new `10` in front moves
through 0s and separators unchanged and is used up at the first other digit; that can leave a single cell out of step, and a
few more visits put it right again. So a halt needs two rare things: a round that ends before that is put right, and a later
front that runs into the place.

In 8,000 rounds from the start every word was clean (trusted, `bbtools.push run`). From round 7 on, up to round
1,500, more than nine visits still reach the place where the front stops (in round 1,500 more than 2^750), and cells stay out
of step only when few are left. What is open is
whether that holds for ever. It can fail only if the visits run out on the way in, so it depends on long runs of equal digits,
as in the change-of-era rules of this family; no proof of that is known.

### The rounds as arithmetic

`tools/lean/TM/FrontRun.lean` says what a round leaves, as a program on lists of digits and separators. It carries one
number, the visits still to be made to the rest of the word: a separator doubles it, a digit divides it by 3. The program
can stop only where the visits have run out: with none left, the front meets a digit 1, or an extra cell `0` a digit 0 or 1,
or an extra cell `1` a digit 1. In `lean/Front.lean`, kernel only:

- **If the program never stops, the machine never halts** (`not_halts_of_program`).
- **The machine is still running after 10^111 steps** (`runs_long`): the kernel runs the first 200 rounds of the program, and
  every visit takes at least one step.
- **The machine is still running after 10^4700 steps** (`runs_far`, `lean/Far.lean`, `native_decide`): 8,000 rounds of the same program in
  compiled code, which `tools/lean/TM/FrontFar.lean` proves equal to the one the kernel runs. `lean/check_big.sh`, about two minutes.

`python3 -m bbtools.tokens check` compares the program with the machine's visits on random words, stops included (trusted).
In rounds 101 to 600 at least 10^29 visits were left where the word was back in step (trusted, `bbtools.tokens run`; this is
the smallest value over the eleven tables). That is evidence, not a proof: nobody knows a bound for all rounds.

### Where the program can stop (26 December 2026)

`tools/lean/TM/FrontStop.lean` proves what a stop needs; `lean/Front.lean` has it for this table (kernel only):

- **If this machine halts, some round of the program stops** (`stop_of_halts`).
- **Only a short list of digit strings can stop it** (`stop_shape`). Take a block of digits, lowest first, with no separator behind
  it. The program stops in it only after some 0s, a middle piece, and then only 2s, at the next digit 0 or 1. The middle piece is
  nothing, or the digits 1 2. Every other digit puts the word back in step.
- **It also needs few visits** (`stop_few`): a block of d digits whose last digit is 2 stops the program only if fewer than
  3^(d - 2) visits arrive.

In the run the word always ends in 2, and more visits than that arrive. Checked for rounds 51 to 600 (trusted,
`python3 -m bbtools.tokens tail 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA 600`): the front reached the last block in 372 rounds, each time with at least
1.458 times the visits a stop needs, and passed at most 10 of its digits (the block has 725 digits in round 600).

This is because a round almost repeats the count of the round before: the visits that a round adds to the last block are about
the visits that arrive there in the next round. A stop needs that count to fall by about a third from one round to the next. The
count changes only by rounding, by less than one visit at each digit in front of the block, so that needs several places where very
few visits were left. Such a place arises only when the front gets through almost a whole last block at once.

**What is open:** that at least 3^(d - 2) visits arrive at the last block in every round, and that none runs out before it. If that
holds, this machine never halts.

### Hostile digits in the last block do not stop it (27 December 2026)

All of this is trusted computation (`tools/py/bbtools/token_weights.py`), not a proof.

- **Weights.** Give the front of the word weight 1, multiply by 3 behind every digit and halve behind every separator. In rounds 100
  to 600 the weight of the word's end is never above 6.171: the last block stays short compared with the visits that arrive.
- **The last block's digits do not seem to matter.** Starting from words of the run, most rounds were preceded by overwriting the last
  block, all but its last 1 to 5 digits, with random strings of the kind that a stop needs. In 198,420 rounds nothing stopped.
- **The earlier blocks may matter.** With every block overwritten in the same way there was 4 stops in 64,069 rounds. The
  run never makes such words freely: its earlier blocks were left by the counts of the rounds before.

So the likely route to a proof compares each round with the round before it, place by place, and needs no statement about how the
digits of the last block are spread. A first attempt on `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` (all pairs and triples of small counts
that consecutive rounds could bring to one place) did not work: the set reaches stops, by combinations not seen in
real runs. A proof has to remember more of the earlier rounds.

Reproduce: `cd tools/py && python3 -m bbtools.token_weights hostile 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA 25` (also `inside`, `weights`).

<!-- sweeper end -->

### A halt needs a front that almost reaches the end of the word (27 December 2026)

**Proved in Lean (kernel only, `lean/End.lean`, from `tools/lean/TM/FrontEnd.lean`).** Call a round's *front* the part of it that
is out of step with the digits. `halt_near_end`: if this machine halts, then in some round `r` from 200 on the front comes to a
place with `g` tokens left, where 3^g < 250 (r + 1)^2. So it must get through the whole last block of digits but about
2 log_3 r + 5 of them.

This removes the first half of the open point above: visits cannot run low at the last block by a slow loss.

- Two estimates of the count of visits at each place, one from below and one from above, depend only on where the separators are.
  When a round is back in step, both have been multiplied by 36 on the rest of the word. So the errors of rounding do not add up.
- If the last block has been visited `A` times and `l` visits arrive there, a round turns `A / l` into about 1 + (A / l) / 36. It
  settles near 36/35. A block of `d` digits ending in 2 has `3^d` below about `6 A`, so `3^d / l` stays near 6 · 36/35 = 6.171 or
  below. A stop needs 9. Measured in rounds 81 to 800: at most 6.1714.
- Only the digits that the front takes from the last block add an error, and it is small while many visits are left there.

**What is open now:** that the front never gets that far. Computed, not proved: in rounds 200 to 1,500 the closest was round 200, with
236 of the 239 digits of the last block left, and a halt needs 14 or fewer. After 1,500 rounds the block has 1,829 digits. The front needs
the right digit at almost every place, so for random digits the chance is far below 10^-300 from there on. The digits come from
adding up the visits of all earlier rounds, and no proof is known that they never line up.

Reproduce: `cd tools/py && python3 -m bbtools.front_end near 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA 1500` (seconds; also `weight`, `write`).

<!-- end sweeper end -->

### The low ends of the word (27 December 2026)

**Computed, not proved** (`tools/tail-check/`, with the method and all 11 machines). A front that gets all the way to the end of the word is not enough for a halt. An exhaustive check of the low ends of the word, with the digits
farther up left free, closes with 32,625 pieces and no stop, as long as the number of visits at every place of weight 39 or more is within
6% + 1 of its weight. In rounds 41 to 300 it was within 0.0001% + 1. So a halt needs rounding errors that add up far beyond that. That they never
do is open: it could happen if many fronts in a row got down to the same low level.

## Files

- `py/events.py` writes `lean/Events.lean` and `c/rules.txt` (`python3 py/events.py lean|cov`); `py/mined.txt`.
- The batch tools in `../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/`: `c/evcov.c` (coverage, `./evcov M 3000000000
  75 D c/rules.txt 0 0 C:11`), `py/miner.py`, `py/autoev.py`, `c/ev.c`, `c/busy.c`, `c/ctxcount.c`, `c/forbid.c`.
- `lean/rules.py` writes `lean/Rules.lean`.

## Next steps

Decode the left-end visit (what the sweep writes, the ratio of ~36 between visits) and prove it as a rule; then the
run is two counters plus one reorganization rule, and halting asks whether a sweep can give C three 1s.

## Pages

- [`pages/holdouts/1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/explainer.html`](../../pages/holdouts/1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/explainer.html)
- [`pages/holdouts/1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/proof-status.html`](../../pages/holdouts/1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA 100000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA 1e10 C 3
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](../1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B

<!-- end of related machines -->
