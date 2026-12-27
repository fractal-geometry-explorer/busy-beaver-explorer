# 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 19219. One of the six-state holdouts whose halting from blank tape is open. It writes the same tape as
[`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md), step for step, until that twin halts, and it cannot halt before it does (proved in Lean,
`lean/TwinTape.lean` in the twin's folder; see [the twins share a tape](../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md#the-twins-share-a-tape-proved-5-december-2026)).
So this machine can halt only after 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC has halted at the right edge of the tape and the runs have split.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 1RE |
| C | 1LA | 0RA |
| D | 1RC | 0LB |
| E | 0LA | 1RF |
| F | --- | 1RD |


## Decided upstream (9 December 2026): never halts

[busycoq pull request 146](https://github.com/ccz181078/busycoq/pull/146) (Alex Havrilla; upstream on 12 December 2026 as BB6 2c891f3 `verify/Sk1Class1_M5_Binary.v`, theorem `TM97.nonhalt`; not rebuilt here: native_check_eq) proves `nonhalt : ~ halts tm c0` (11,900 lines).
Compiled here on 9 December 2026 (Coq 8.20.1, BB6 e4a955c, 138 s, closed under the global context; coqchk OK, 1096 s). The proof writes the tape as a list of tokens with an odometer (the base-4 countdown), proves the odometer cycle, a 6-cycle drain and a third-stage rule against the machine, and tracks the block lengths symbolically as base-3 power towers with their residues modulo powers of 2, 3 and 5. A checked entry run of 207,463 accelerated steps reaches a configuration with five counters that satisfies an invariant `InvM5`; fifteen checked symbolic runs (one for each value 3 to 17 of a small parameter) show that every such configuration makes progress to another one, so the machine never halts.

**The same proof decides three relatives** (DeepMind's busycoq pull requests 147 to 149; re-run independently here in Coq, 10 December 2026): the twin
`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` (this proof with the twin's table and step lemmas), and both tables
started in state B, `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` and `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`.
See [`../recent-proofs/upstream-prs-143-146-dec10.md`](../recent-proofs/upstream-prs-143-146-dec10.md).

## What it does

**A base-4 countdown on a list of blocks, and an exact map for the whole run.** At the start of every tick, the
head turns in state A just past the near end of the tape, and the tape reads

    0^inf 1110 (111110)^n 1 A> [word] 0^inf        (n even)

Every cell pair right of the head starts with a 1. So the right side is a bit string, the **word**: the pair `1b`
is the bit b. A block of v = `101110` is the bits `010`. The separators r = `10`, q = `1110`, p = `101011` and
s = `11` are the bits `0`, `10`, `001` and `1`. The block of w = `111110` on the left grows by two copies per tick.
The first block of the word is the *timer*.

A tick is a borrow into the separator after the timer. At a separator with block a before it and block b after it:

| separator | becomes | blocks | Lean |
|---|---|---|---|
| r `0` | q `10` | b - 1 | `tick_r` |
| q `10` | p `001` | a - 1 | `tick_q`, `tick_q2` |
| p `001` (any bits starting `00`) | s `1` (drop the `00`) | none | `tick_p`, `tick_p1` |
| s `1` | r `0` | a - 1, b + 1, the borrow goes on to the next separator | `tick_s` |

Each separator is a base-4 digit, so block i loses about 2·4^-(i+1) per tick. A tick takes 72n + 6j + 182 + 4m + 10
steps, without the 10 unless it ends with q -> p. Here j is the bit position of the last separator the borrow
reaches and m is the number of s -> r. Then n grows by 2.

The rules are stated on bits, so they also cover the separators that appear when a block in the middle runs out,
such as `10001` (a q and a p with nothing between). Two more local moves complete the tick rule:

- **The other phase.** A word `01 W` whose own tick does not apply is the same tick half a step later. It moves as W
  does with n - 1, and takes 90 more steps.
- **The wall.** The word `0101 v^x` (a timer of one, then s) goes to `<2>10<x-2>` in 72n + 228 steps (`tick_w`).
  Two ordinary ticks bring it back to `0101 v^(x-2)`. So the block behind the s runs down by 2 every 3 ticks, and no
  borrow passes it. The long run below makes 185,236,728 wall moves.

Everything else is an **event**: a borrow reaches the far end, or the timer runs out. Two events have exact
formulas, which hold at every overflow the run reaches:

- **F1, overflow.** If every separator is s and the far end reads `11`, the list (n; x1, ..., xk) becomes
  (6; n+1, x1-1, x2-1, x3, ..., xk). The separators become r, q, r, ..., r and the far end becomes `0011`. The grown
  w-block is the new timer, which is why new timers are close to 4^k. Lean proves this
  for k = 2 and k = 3 (`overflow_2`, `overflow_3`): 148n + 46x1 + 28(x2 + ...) + const steps.
- **F2, the timer runs out at a q.** For the word `01 v^x1 s ... s v^xk 11`, the list becomes
  (6; n, x1+1, x2-1, x3, ...), and the separators and far end become r, q, r, ..., r and `0011` as in F1.

The other events are borrows reaching the far end while it is still being worn down. They are computed by running
the machine itself on a copy of the configuration with every block cut to 40 copies and n cut to 30. The copy is
run again with each block, and n, one larger, which shows how the result and the step count depend on each size.
Each event is computed with two different cuts (40/30 and 47/38), and the two must agree.

## The map against the machine

`py/macro.py` is this map: the tick rules, the other phase, the wall, and events from cut copies.
`c/rword.c` prints every tick boundary of the real run. `py/check_macro.py` checks each row against the one before
it.

- **The first 6·10^9 steps:** 22,198 of 22,198 moves reach exactly the machine's next row: the same n, the same
  word and the same step count. 53 of the moves are events.
- **The twin:** the same rows and the same check, run with the twin's own transitions, pass for
  1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC.

Run on its own from the first tick (`py/longrun.py`), the map reaches 1.0·10^19 steps, 627,024,786 ticks and
205 events, all with both cuts agreeing. The first 400 moves by the other phase and by the wall were
also compared with the machine. No cut copy halts. At the end the list is

    n = 613,394,514; blocks 1, 222,014,566, 1, 612,354, 493, 644, 9,920, 1,002

The run meets 89 overflows (F1 and F2), the last at about 3.5·10^18 steps. The largest new timers are 4,194,301 (at 1.1·10^15), 33,628,307 (at 2.2·10^16), 129,459,917 (at 3.3·10^17), 416,954,747 (at 3.5·10^18).

## Where it could halt

The machine halts only on F reading 0. Ticks never do that. A borrow arriving at the far end halts the machine when
the far end reads `01`, `101`, `1101`, `11101`, `101001` and similar: these are all the cases up to 8 bits
(`py/farend.py`). The run has shown 102 different far ends (what follows the last block of 10 or more). Closed under
borrow arrivals they give 128, and none of them halts. Every one of them falls into the 2-cycle `11` -> (overflow) ->
`0011` -> `11`. In that cycle the last block loses one at every overflow. So the far end cannot halt as long as the
last block lasts. That block is 1,002 at the end of the long run, and the far end is reached exponentially rarely (once in about 4^k ticks).
Whether halting ever happens comes down to what the list looks like when that block, and the ones before it, have
worn away.

## Rules proved in Lean (`lean/Rules.lean`, generated by `lean/rules.py`)

All of these hold for every length of the w-block and of the blocks shown:

- `tick_r`, `tick_q`, `tick_p`, `tick_s`: the four ticks, for every tape beyond the next block. `tick_s` is stated
  with the following separator a p.
- `tick_w`, `tick_q2`, `tick_p1`: the wall cycle (`0101 v^x` -> `<2>10 v^(x-2)` -> `<1>001 ...` -> `<1>1 ...`).
- `overflow_2`, `overflow_3`: overflow F1 with two and with three blocks, from the tick boundary to the next tick
  boundary.

## Status

**Open.** Proved in Lean: the halting configurations and no halt in 10^7 steps (`lean/Blank.lean`), nine tick and
overflow rules (`lean/Rules.lean`). Checked against the machine: the map reproduces every tick boundary of the first
6·10^9 steps exactly, and it runs on to 1.0·10^19 steps without a halting event. Heuristic: the far end
cannot halt while the last block lasts.

## For later

- Lean versions of the borrow chain (a run of s separators) and of F1 for every k, by induction on the list. The
  pieces (the sweep through one block and separator in each direction) should be symtm rules with arbitrary tapes
  on both sides.
- A proof of the far-end closure: the 128 suffixes and their moves, each as a symtm rule.
- What the list looks like when the last block is worn away, and whether a far end like `...01` can then appear. The era law (below) gives the wear in closed form between bursts; the burst lengths and the shape of the far end after the block before the last runs out are open.
- ~~Proving the twin correspondence in Lean~~: done (5 December 2026) by a closed tape language on the lockstep product, `TwinTape.lean` in the twin's folder.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/lean/check.sh
cd holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD
gcc -O2 -o /tmp/rword c/rword.c
/tmp/rword 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD 6000000000 | awk '$2%2==0' > /tmp/rows6.txt     # ~4 min
python3 py/check_macro.py verify < /tmp/rows6.txt
python3 py/farend.py < /tmp/rows6.txt
python3 py/longrun.py 2700 verify checkshifted=400                  # the map on its own, 45 min
gcc -O2 -o /tmp/twin c/twin.c && /tmp/twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC 1000000000
gcc -O2 -o /tmp/turns c/turns.c && /tmp/turns 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD 300000000 100000000 30 | python3 py/check_countdown.py
```

## Countdown hunt: through the top-level reset to 2.2·10^73459 steps (21 November 2026)

**No halt in the first 2.2470778089·10^73459 steps, and no break with the twin** (trusted computation). The run is
of the lockstep *product* of this machine and its twin
[`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md):

    1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE      states AA BB CC CE DD EF FC (this machine's state first)

Its only halting transitions are the three breaks: CC reads 1 (the two machines diverge), CE reads 0 (the twin
halts), FC reads 0 (this machine halts). It writes the same tape as either machine, so a run of it without a halt
is a run of both machines, in step, without a halt. `py/ratrack.py twin` builds it and checks it directly.

The run is the region-memo accelerator `tools/py/bbtools/regaccel.py` (blocks of 6, exact, step counts included)
with a log (`py/ratrack.py run`): each time the head is at the right end and the step count has gained 100 digits
(or every 30 s), the tape is decoded into the block list (runs of w = `111110` between separators of 7 and 8 ones;
at those moments the head has just swept the whole word). `py/ratrack.py test` checks the decoded snapshots
against a direct run (`tools/c/snap.c`, all 8 snapshots up to 2·10^9 steps agree). Wall time: 2,160 s to step
1.5·10^26306 (checkpoint at 10^22404), then 6,000 s resumed from 10^26289.

What the list did (timer first, last block = the far-end countdown):

| steps | event |
|---|---|
| ~10^78 | the last block (1,062 at 10^8, 1,002 at 10^19) runs out; the block before it (5,910) becomes the last block |
| ~10^297 | that one runs out; 561,946 becomes the last block |
| 10^500 to 10^26300 | steady: the last block loses 15.7 per decade (553,512 at 10^500, 147,852 at 10^26307) |
| ~10^26330 | the third block (about 10^10 at 10^2000, 47,139,466 at 10^26307) runs out; the list in front of the 10^13175 block is rebuilt from small timers |
| 1.5547978·10^26352 | while the front regrows (its timers have only thousands of digits, so the step count hardly moves), the far end is reached often: the last block runs from 146,770 to 0. **The top-level reset: no halt.** The far end goes from `... 7 we9 7 w<last> 8 0` to `... 7 we9 8 1` |
| 10^26353 to 10^73459 | steady again (13 decades per second) |

This is where the 1-hour region-memo run of 20 November stopped (1.55·10^26352): not a stall, but the stretch of the
run in which the step count grows only in low digits.

At the end the list is (copies of w, `[8]` = a separator of 8 ones): timer, 10^36729, 10^4689, 10^13175, [8]
10^175, 405,990,472,314, 10^102, [8] 10^147, 10^86, 90,403,965, [8] 1,275,792,951, and the far end `8 1`.
**Next deciding events:** the last block (1,275,792,951) losing about 16 per decade runs out near 10^(8·10^7) steps (a forecast from the rate, not a run); but by the era law below the block before it, 90,403,965, runs out first, near 10^(1.5·10^6)
(the next top-level reset); the 10^4689 block behind the growing front is the next middle block to run out (the
previous such block, about 10^10 copies, lasted about 24,000 decades).

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/ratrack.py twin 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC 1e6
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/ratrack.py test 1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE 6 2e9
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/ratrack.py run 1RB1LE_1RC1RF_1LA---_---0RA_1RD0LB_0LA1RG_---1RE 6 8200 ckpt=/tmp/prod.pkl every=100 hb=30
```

## The era law: 15 arrivals, lead block times 9 (5 December 2026)

Logged at **every** arrival of the head at the far end (the right end, top level) of the exact region-memo run of the
lockstep product, 28,090 arrivals to 10^2625 steps in 240 s (`py/eralaw.py 240`; trusted computation, the same
accelerator as the countdown hunt). Between arrivals the list keeps its shape for long stretches, and there the run
is an exact closed form:

* **Wear.** At each arrival, the block j places from the far end (j = 0 is the last block) loses exactly 2·4^j, for
  every block behind the largest one (20,244 of 20,244 arrivals checked). This is the base-4 countdown seen from the
  far end: one arrival is one overflow of all the digits.
* **Era.** The largest block, the *lead*, obeys X(a + 15) = 9 X(a) + c, where c is a constant fixed by the front
  blocks at that phase and the shape behind the lead (114,299,984 in the first steady stretch, 25,740,616,784 in the
  last; 75 phases, no exception). The step count follows: S(a + 15) / S(a) = 81 to within 2^-1300 (the steps grow
  like X²). So an **era of 15 arrivals multiplies the step count by 81** and takes 30·4^j from block j. Hence the
  rate in the countdown hunt: the last block loses 30 per log10(81) = 1.908 decades, 15.72 per decade.
* **Closed form.** In a stretch starting at S with blocks x_0 (last), x_1, ..., block j runs out after
  m_j = x_j / (2·4^j) arrivals, at about S · 81^(m_j / 15) steps; the first to run out is the one with the smallest
  m_j. Checked against the run: from 10^180.1 with last block 1,812 the law gives 10^295.41, and the last block ran
  out at 10^295.60; from 10^32.9 with 701 it gives 10^77.52 (actual 10^77.78).
* **Bursts** end the stretches: when the small block just behind the lead runs out, the front regrows a new lead
  block from small timers while the old lead sits behind it. The step count then keeps its number of digits for
  hundreds or thousands of arrivals, and the far end wears at 2 per arrival meanwhile: arrivals 52-101 at 10^19.5,
  552-1,039 at 10^77.8, 1,805-2,564 at 10^175.2, 3,502-7,165 at 10^295.6 (where the last block also ran out and
  561,948 became the last), 7,601-10,219 at 10^351.6. The number of arrivals in a burst grows with the size of the
  lead block (5 to 15 per decimal digit here); it has no closed form yet. The top-level reset at 10^26352 is such
  a burst, long enough to wear the whole last block away.

**What it says about the far end.** Halting needs a change of shape at the far end, and by `TwinTape.lean` it is
1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC that halts there first (E on a 0, blank to the right). At the end of the
countdown hunt (10^73459) the blocks behind the lead are, from the far end, 1,275,792,951, 90,403,965, 10^86, 10^147,
10^102, 405,990,472,314, ... With the wear law, the **block before the last runs out first**: 90,403,965 / 8 ≈
1.13·10^7 arrivals, near 10^(1.5·10^6) steps (73459 + 1.13·10^7 · log10(81)/15), long before the last block
(6.4·10^8 arrivals, the 10^(8·10^7) forecast above). Bursts on the way only bring it sooner. That event, a far-end
block vanishing while the last block is still about 1.2·10^9, is the next place a halt could come from. Caveat: the
wear law is checked on lists whose separators behind the lead are all 7s (one 8 before the last block); the list at
10^73459 has more 8-separators, so the 2·4^j wear there is a forecast, not a check.

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/eralaw.py 240 /tmp/eras.pkl     # 4 min, ~1 GB
```

## The era law at 10^73459, and the next two far-end events (7 December 2026)

The countdown hunt's saved state at 2.247·10^73459 steps (`/mnt/project-files/countdown-hunt/A_state/prod2.pkl`,
the exact region-memo run of the lockstep product) was run on for 4,345 more far-end arrivals in 60 s. **The wear
law holds on this tape too**, with its 8-separators: per arrival the last block (1,275,792,951) loses 2, the one
before it (90,403,965) 8, and 405,990,472,314 (five places from the far end) 2,048 = 2·4^5; 50 arrivals add 6.4 decimal
digits to the step count (log10(81)/15 = 0.127 per arrival). So the forecast above stands: the block before the last
runs out first, after about 1.13·10^7 arrivals, near 10^(1.5·10^6) steps.

What happens at the two next events, in **cut copies** of that state (`py/cutcopy.py`: one block shortened to about
1,000 by a multiple of 64, then the real accelerated machine runs on; a heuristic, since the arrivals skipped are
assumed to wear the list as the law says):

* **The block before the last runs out** (90,403,965 shortened): no halt. The far end keeps its shape
  `... w(10^86) 7 w(last) 8 1`, and the run enters a burst: the step count stays at 74 thousand digits while the
  front regrows a new lead block (10^653 after 10,000 arrivals and growing), and the last block wears 2 per arrival.
* **The last block runs out** (1,275,792,951 shortened): no halt. The far end goes from `w(x) 7 w 8 1` to
  `w(90,399,902) 8 2`, the block before becomes the last block, and a burst begins in the same way.

Both are the shapes the run has met before (10^78, 10^297 and the top-level reset at 10^26352), so neither event is
a halt as long as the list behind them keeps its present shape. Halting (by `TwinTape.lean`, only the
1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC halt at the right edge) needs a far end the run has not shown yet.

```sh
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/cutcopy.py prod2.pkl 80000000 100000000 1000 300
python3 holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/cutcopy.py prod2.pkl 1200000000 1300000000 1000 150
```

## Era jumps through the next two far-end events, to about 10^(8·10^7) steps (7 December 2026)

**Bursts obey the era law too.** In every burst of the logged run, the new lead block grows by exactly 9 every 15
arrivals (X -> 9X + c at each phase), while the blocks behind it keep wearing 2·4^j per arrival. A burst ends when the
new lead has caught up with the old one, so it lasts about **15·log9(X_old / X_start) arrivals**, X_start being the
new lead's size when the burst begins (small: a timer of the front). During a burst the step count hardly grows,
because the steps grow like the square of the largest block.

**The jump** (`py/erajump.py`). From a state of the exact region-memo run, measure the change of every run-length
entry over one era (15 arrivals) at a phase: the growing lead obeys X -> 9X + c, every other entry changes by a
constant. Then set the lead to 9^e X + c(9^e - 1)/8 and every other entry to x + e·d. This is the state e eras later if
the era law holds through them (checked on 20,244 era pairs; it is not proved). The machine itself (the accelerator)
then runs on from the jumped state. Starting from the countdown hunt's state at 2.247·10^73459:

| jump | eras | arrivals | lead after | steps (estimate, ×81 per steady era) | then the machine |
|---|---|---|---|---|---|
| until 90,403,965 is down to 600 | 753,359 | 1.13·10^7 | 755,619 digits | 10^1,511,234 | 87 arrivals later the block runs out: **no halt**, the far end keeps `... 7 w(last) 8 1`, a burst starts |
| through the burst, until the new lead is 3 digits short of the old | 791,832 | 1.19·10^7 | 755,620 digits | about the same (burst) | the new lead passes the old (10^755622) and the run is steady again |
| until the last block (now 1,229,436,459) is down to 40 | 40,981,211 | 6.15·10^8 | 39,861,644 digits | 10^79,723,261 | 34 arrivals later the last block runs out: **no halt**, the far end goes from `w 8 1` to `we86 8 2` (the 10^86 block is now the last) and a burst starts |

So, if the era law holds, there is **no halt before about 10^(7.97·10^7) steps**, and both far-end events on the way
end without a halt (the second is the last-block event forecast above as "near 10^(8·10^7)"). This is a forecast
resting on the era law, much weaker than a direct run; the two runs through the events are of the real machine.

After that the last block is the 10^86 block, which wears 2 per arrival: the far end changes again only after about
5·10^85 arrivals. Before then, the other blocks behind the lead (62,029,913,721 three places from the far end at
128 per arrival, then 10^102, 10^147, ...) run out one by one, and each starts a burst; in the jumps above, such
events changed only the front. The next change of the far end, the only place where
1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC can halt (`TwinTape.lean`), is then near 10^(10^85) steps.

The jumped states are kept in `/mnt/project-files/item19-countdown/jumps/` (`s1.pkl` after the first event, `s2.pkl`
after the burst, `s3.pkl` after the last-block event; `.lg` holds the log10 step estimate).

```sh
cd /mnt/project-files/item19-countdown/jumps
python3 $REPO/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/py/erajump.py \
    /mnt/project-files/countdown-hunt/A_state/prod2.pkl s1.pkl drain 80000000 100000000 600 --after 200   # 20 min
python3 .../erajump.py s1.pkl s2.pkl grow 3 --after 120                                                  # 20 min
python3 .../erajump.py s2.pkl s3.pkl drain 1200000000 1300000000 40 --after 50                          # 45 min
```

## Pages

- [`pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/explainer.html`](../../pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/explainer.html)
- [`pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/proof-status.html`](../../pages/holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same run as [`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md) (observed, not proved).** At every one of the first 10^7 steps from blank tape the two machines have the same tape and the head on the same cell. Their tables differ, and no renaming of the states turns one into the other. While they run, the states pair up as A–A, B–B, C–C, C–E, D–D, E–F, F–C (this machine first), which is not one to one. Transitions not used in these steps: this machine never uses F0 and the other never uses E0. Lean proves (`lean/Twin.lean` in the other machine's folder, `lock_or_break`, `not_halts_of_noBreak`) that the two runs have the same tape, the same head position and paired states up to the first break, a configuration where the paired states act differently, and that neither machine halts if no break ever comes. A halt of either machine is itself a break, and the halting transitions of the two do not correspond, so the two are not known to halt together.

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`](../1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F; it is this table started in state B

<!-- end of related machines -->

## The countdown in closed form: era jumps (4 December 2026)

Read from the head, the word between two events is `v^x0 c0 v^x1 c1 ... v^xK (rest)` with every separator one of
the four digits r = `0`, q = `10`, p = `001`, s = `1` (values 0, 1, 2, 3; in `macro.tokenize`'s greedy cut a p shows
up as `0`, a block of one, `10`). A tick adds one to the base-4 number `D = d0 + 4 d1 + 16 d2 + ...`, and the blocks
follow the digit transitions: at c_j (between x_j and x_(j+1)) r->q takes one from x_(j+1), q->p one from x_j, s->r
one from x_j and gives one to x_(j+1). So N ticks, as long as no borrow passes the last digit and no block runs
low, are a closed form (`py/odojump.py`):

* arrivals at c_j: B_0 = N, B_(j+1) = number of s->r at c_j = #{u < B_j : d_j + u = 3 (mod 4)}; new digits
  d_j + B_j mod 4; x_j loses its q->p and s->r counts and x_(j+1) loses r->q minus s->r;
* steps: 72(Nn + N(N-1)) + 182N + 6 Σ pos + 4 Σ_(j≥1) B_j + 10 (number of q->p), where Σ pos, the sum over the
  ticks of the bit position where each tick stops, is a finite sum: at its k-th arrival at c_j (j ≥ 1) the block x_j
  has lost exactly [d_(j-1) = 0] to c_(j-1) and #{u < k : d_j + u ∈ {1, 3} (mod 4)} to c_j.

The same jump works in the other phase of a tick (word `01 W`, every tick is W's tick with n - 1 and 90 more steps):
it is done on W and wrapped back. Checked (trusted): `py/odorun.py MACHINE 0 test 200000` compares the accelerated run
with the plain tick map at 5,230 states, word and exact step count, for this machine and for its twin
1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC; `py/testjump2.py MACHINE 500 3000` checks 504 jumps in the plain phase and
54 in the other phase, of 8 to 2,000 ticks, at states met up to 1.1·10^8 ticks: all agree.

What it does to the run: `py/odorun.py` (jumps, plus a linear jump of short translated cycles such as the wall)
reaches 10^19.6 steps in 150 s (the plain map needed a long run for 10^19), but stays far below the region-memo runs
(10^73,459). The remaining cost is not the counter but **compound separators**: blocks of one or none between two
digits (e.g. `r v s`, from a middle block that ran out), which take a borrow in a pattern of their own; the digit
model above stops at the first of them. Next: model each compound separator as a finite digit of its own (its cycle
of glue strings, the borrows it passes on, the changes to its neighbours), which would make every era a closed form.
