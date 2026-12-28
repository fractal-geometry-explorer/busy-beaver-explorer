# 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---

bbchallenge id 175626. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1LC | 0RF |
| C | 1LA | 0LD |
| D | 1LE | 1LC |
| E | 0RA | 0LC |
| F | 1RA | --- |

## What it does: a base-4 counter whose digits carry timers

Look at the tape each time the head is at the left end in state C (the start of a *sweep*). It is made of the word
`a = 001` and four separators, one per base-4 digit:

    C> a^n0  s(d1) a^n1  s(d2) a^n2  ...  s(dk) a^nk  01        s(0) = 0, s(1) = 011, s(2) = 00, s(3) = 0101

For example, from blank tape (steps on the left, `a5` is `a^5`):

    447   a5  0    a3 011 a3 01        digits 0 1 (lowest first)
    493   a6  011  a2 011 a3 01        1 1
    547   a7  00   a2 011 a3 01        2 1
    609   a8  0101 a1 011 a3 01        3 1
    697   a9  0    a2 00  a3 01        0 2   (carry)
    775   a10 011  a1 00  a3 01        1 2

**One sweep adds one to the base-4 number** V = d1 + 4 d2 + 16 d3 + ... . The head runs right over `a^n0` (each `001`
becomes `110` in state F), over every separator `0101` (a digit 3) and the block after it, to the first digit below 3,
turns there and runs back, restoring the `a`s. The digits 3 it crossed become 0 and the digit where it turned goes up
by one. The blocks change too: each block left of the turning digit gains one `a`, and the block right of it loses one
when that digit goes 0 → 1 or 2 → 3. The sweep takes 8 (n0 + ... + nj) + 10 j + 6 steps when it carries through j
digits. This is proved in Lean for every value of the blocks and any number of carries (`lean/Rules.lean`).

So the leftmost block n0 grows by one every sweep, and for every other digit the number N_i = n_i + c(d_i)
(c = 0, 1, 1, 2 for d = 0, 1, 2, 3) stays fixed except that it drops by one each time digit i wraps from 3 to 0, that
is every 4^i sweeps: every digit carries a **timer** that counts its own wraps down. Two things are not covered by the
sweep rule, and they make up the long-term behaviour:

* **Overflow.** When every digit is 3 the carry runs into the end `01`. The head then crosses the whole tape and
  comes back, every digit becomes 0, and a new lowest digit appears: its block is the old `a^n0`, so its timer
  starts at n0 = 4^k (k the number of digits); n0 starts again from 2. The tape grows by one digit.
* **A timer runs out.** When a block reaches 0 the separators on its two sides touch (`0101011`, `01100`, `0000`,
  `010`, `010100`, `0110101`, `01101` ...); within the next few cycles of the lower digit the two digits fuse into one
  and the counter loses a digit. For example (steps, tape):

      5622078  a112 0101 a999 0101 a123 00 a1 011 a50 0 a3 01
      5631976  a113 0    a1000 0   a124 0101011  a50 0 a3 01     the block a1 has run out
      5680420  a129 0    a996 0    a123 0 a1 00  a50 0 a3 01
      5730766  a145 0    a992 0    a122 01100    a50 0 a3 01
      5783024  a161 0    a988 0    a121 0000     a50 0 a3 01
      5837194  a177 0    a984 0    a120 010      a50 0 a3 01
      5890707  1010 a192 0 a980 0  a119 011      a49 0 a3 01     two digits have become one

  The block just before the end `01` loses one `a` at every overflow and is replaced the same way when it runs out.

A new digit gets the timer 4^k but wraps 4^k times in the next cycle alone, so most new digits fuse with their
neighbour soon after they are made; the number of digits still grows, slowly: about 0.83 digits per factor 10 in the
step count (248 digits after 10^300 steps). That is the exp/sqrt shape. Each sweep costs about 8 n0 steps and adds
three cells at the left end, so the tape grows to the left like the square root of the step count. The cells right of
the start hold the highest digits and the end `01`, which change only at overflows and merges, every 4^k sweeps: that
side grows like the logarithm.

## Does it halt?

Open, and **it cannot be settled by the shape of the tape alone**: tapes of exactly the counter form above, with
other block lengths, do halt. For example (both proved in Lean by evaluation, `lean/Perturbed.lean`; the step
counts agree between the exact accelerated simulator and a plain C simulator):

    C> a^2  0 a^4 01                    one digit (0), block 4              halts at step   309,457
    C> a^43 0101 a^4 0101 a^4 01        two digits (3, 3), blocks 4 and 4   halts at step 4,905,443

So any nonhalting proof has to use the particular values the timers take in the run from blank tape. A brute-force
search over all tapes with one or two digits, blocks 1..4 and n0 = 2..12 finds 136 that halt within 10^7 steps; of
300 random tapes with 2..7 digits and the block after digit i up to 4^(i+2) (the range seen in the actual run),
22 halt within 10^150 steps (`py/perturb.py random 7 300 150`).

**How a halt happens.** The only halting transition is F1, and F is entered only from B1. In a normal sweep F only
ever reads the 0s of `001` (proved). In the halting examples several timers run out close together: two digits fuse
while the blocks below them are short too, the fused patterns run into each other (`0110`, `000`, `01101101`,
`011011101`, ...) and the counter collapses until the end `01` is eaten (from `C> a^2 0 a^4 01` the end becomes
`010101`, `011011`, `0111`, `01111`, ... and finally `11`, where B reads a 1 and F the next one). In the run from
blank tape that never happens: up to 10^300 steps there is never more than one irregular pattern inside the counter
at a time (3,008 simulated sweeps with one, 2,405 with none, the rest at the left end or the end `01`).

**How far it has been checked.** The accelerated simulator `py/accel.py` runs the sweep rule in closed form between
irregular events (t sweeps at once: V += t, each timer minus the number of wraps of its digit, the step count summed
exactly) and simulates every irregular sweep with an exact run-length simulator. It reaches **10^2000 steps** from
blank tape without a halt; in all that time only about twenty different irregular separator patterns occur
(`python3 py/accel.py run 1e300` prints the catalogue), each over and over.

**Heuristic.** The random tapes above halt at steps with 6 to 25 digits (20 of the 22), then once near 10^52 and once
near 10^89: the rate of halting falls off as the timers get longer (a fusion is only dangerous when other timers run
out in the same short window, and with timers of size about 4^i such windows get rarer). This is the shape of a
cryptid: the run from blank tape is past the dangerous early stage, and that it keeps surviving is likely but not
forced by anything known.

A larger sample (27 December 2026, `py/perturb.py random SEED 700 50`, seeds 101 to 104): 135 of 2,800 random tapes
halt within 10^50 steps, namely 62 below 10^10, then 38, 26, 6 and 3 per further factor of 10^10. If the real run
behaves like them, a halt after 10^100000 steps has a chance below about 10^-5 (rough). Every round of the partner
machine is an exact rule on binary words, proved in Lean: see `../1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD/README.md`.

## For later

Stopped at (second pass): the counter and timer structure, the sweep rules in Lean, the accelerated run to
10^2000 steps, and the observation that the same tape shape halts with other timers (`lean/Perturbed.lean`). A
proof therefore needs an *arithmetic* invariant of the timers along the actual run, not a closed family of
patterns. Next: (1) write the fusion and overflow events as symbolic rules (a pair of digits with an empty block
between them, for each pair of digit values; the overflow with a short last block), so that the whole run becomes a
map on the list (V, N_1, ..., N_k) and `accel.py` can run without simulating any sweep; (2) find what the timers
satisfy right after each overflow (n0 = 4^k at the new digit's birth; the others look irregular: at sweep 41,168
they are 16384, 2884, 975, 2712, 3752, 678, 44, 31) and whether some inequality between neighbouring timers keeps
two fusions from overlapping; (3) measure along the run how close two timers come to running out in the same window
(a crude margin, min over lower digits j of n_j 4^j / 4^i at a fusion of digit i, has gone down to 0.15, at a
fusion of digit 10 near 10^13 steps, without trouble; a sharper measure is needed).

## Long accelerated run (16 November 2026)

**No halt in 10^7387 steps** (trusted computation; the old run stopped at 10^2000). Nothing stalled in `accel.py`: it
was slow, because it re-tokenised and re-parsed the whole tape at every event (about 80% of the time), O(digits) per
event. `py/accel2.py` applies the same rules locally:

* the tape is a list of chunks (separator, block length); a bulk touches only the digits below the highest digit
  that changes, and the next bulk end is taken from a heap of the times Vb_i at which block i would drop below 1
  (Vb_i does not change during bulks: when digit i wraps, V // 4^(i+1) goes up by one and N_i down by one);
* a simulated sweep runs `rlsim` on a window of chunks only (up to the first digit below 3 plus guard chunks), and is
  redone on a larger window when the head gets near the window's edge, so it is still the exact sweep;
* the overflow (every digit 3, then the end `01`) is done in closed form:
  `C> a^n0 (0101 a^n_i)_i 01` becomes `C> 1010 a^n0 (0 a^(n_i+1))_i 01` in 6 n0 + 6 (n_1 + ... + n_k) + 10 k + 15
  steps. This was checked against `rlsim` at every overflow of the compared stretch and on 300 random counters
  (`accel2.py overtest 300`).

`python3 py/accel2.py compare 1e700` gives the same tape, step count and sweep count as `accel.py` at every
simulated sweep up to 10^700 steps. The new run reaches 10^2000 in about 50 s; the old one took about 10 minutes.

From blank tape (`python3 py/accel2.py run 1e30000 CKPT`, checkpointed) the run reached 10^4403 steps in about
10 minutes. It was then stopped and resumed from its checkpoint, and after about 55 more minutes it reached
**10^7387 steps** with no halt. At that point it had done 10^3693 sweeps, the counter had 6,135 digits, and the run
had done 97,330 bulks, 138,314 simulated sweeps and 21,566 overflows. Every irregular sweep is still one of the few
patterns of the catalogue. It is simply still running: no event the rules do not cover has occurred. The run is
CPU-bound (about 100 decades of steps every 2 to 3 minutes at the end, slowing as the number of digits grows) and
can be resumed from its checkpoint.

## Lazy-timer run to 10^70169 steps (24 November 2026)

**No halt in 10^70169 steps** from blank tape (trusted computation; the run of 16 November stopped at 10^7387).
`py/accel2.py` still did O(number of digits) Python work at almost every event: its bulk visited every digit below
the highest one that changes, and nearly every simulated sweep ended in a full recompute of the counter. But the
irregular patterns sit at the bottom of the counter (in a run to 10^800, 95% of the irregular chunks are among the
lowest 10% of the digits, most of them in chunks 1 to 5), and the long upper part only counts. `py/accel3.py`
splits the tape there:

* **L**, the low part: chunk 0 and the concrete chunks up to the topmost irregular one, run exactly as in
  `accel2.py` (bulk of its normal prefix, simulated sweeps on a window with `rlsim`). It is a handful of chunks.
* **U**, the upper part: normal digits only, kept lazily. Index the digits from the top (j = 0 is the highest),
  let K be their number, V their value and E the number of overflows. Then digit j is `(V >> 2(K-1-j)) & 3` and
  its timer is

      N_j = A_j - 4^j E - floor(V / 4^(K-j))

  with a constant A_j: between overflows digit j wraps whenever V crosses a multiple of 4^(K-j), and each overflow
  (V: 4^K - 1 to 0) wraps every digit once, so a digit wraps exactly 4^j times per overflow cycle *whatever K is*.
  Adding or removing a lowest digit (V to 4V + d, or V >> 2) leaves the floor term of every other digit unchanged,
  so A_j is never touched while the digit stays in U. Block j runs out at the moment E + V/4^K =
  (4(A_j - 2) + 3)/4^(j+1) (or (4(A_j - 1) + 1)/4^(j+1) when N_j = 1), a constant kept in a heap.
* **Steps.** w wraps of a digit whose timer was M cost 8Mw - 4w^2 - 2w steps (each wrap costs 8(N - 2) + 10). The
  run adds that when a digit leaves U and computes the pending part only when the step count is printed.

A bulk in U is then a few big-integer operations (V += t, n0 += t and the n0 part of the step count), the overflow is
the closed form of `accel2.py` with the sum of the blocks read off the sum of the A_j, and a run-out or a carry into
the irregular part moves the lowest few U digits into L and back.

Checks (all with exact equality of tape, step count and sweep count):

* `python3 py/accel3.py compare 1e3000`: the same as `accel2.py` at all 64,912 non-bulk sweeps up to 10^3000 steps;
* `python3 py/accel3.py randcheck 300 150`: 300 random counter tapes (2 to 7 digits, block i up to 4^(i+2), as in
  `perturb.py`), the same as `accel2.py` at every non-bulk sweep to 10^150 steps; 21 of them halt, each at the same
  step in both;
* `python3 py/accel3.py halttest`: the two tapes of `lean/Perturbed.lean` halt at the proved steps 309,457 and
  4,905,443.

Speed: 10^8000 steps in 139 s (`accel2.py` needed about 65 minutes for 10^7387), 10^50000 in about 2.5 hours.
From blank tape the run went to **10^70169 steps** in about 6 hours of one core, checkpointed and resumed from its checkpoint along the way.
There it had done 10^35084 sweeps; the counter had 58,272 digits; there had been 205,632 overflows and 1,315,273
simulated sweeps (about 19 per decade of steps, as before), and the digit count still grows by 0.83 per decade of
steps, the rate seen since 10^300. No halt, and no event the rules do not cover. What stops it now is memory, not
time: the timers of the low digits have about 2K bits each, so the state is about K^2 bits (the checkpoint at
58,272 digits is 1.8 GB and the process needs 7 to 11 GB). Going much further needs a large-memory machine or a
representation of the timers that is not stored digit by digit.

## The run as a model on chunk lists, and what the timers do (9 December 2026)

**Every sweep of the run is one of 34 rules, and Lean proves that a halt needs a sweep start none of them covers.**
(Until 27 December 2026 there were 33; the last row of the table is new, see the next section.)
At the start of a sweep read the tape as a list of *chunks* (w, n): a word w followed by n copies of a = 001. The first
word is the *lead* (empty, or `1010` right after a carry ran into an end), then come the separators `0`, `011`, `00`,
`0101` (digits 0..3) or, where a block has run out and two separators touch, one of fourteen fused words (`010100`,
`0110101`, `01101`, `0101011`, `01100`, `0000`, `010`, `01010`, `011011`, `0111`, `0110`, `000`, `1`, `01`); the last
chunk is the end of the tape (`01`, `011`, `01101` or `010101`, with n = 0). A sweep runs right over the lead block
and over every chunk `0101` or `01010101` (two digits 3 with no block between: the list ts of carried digits),
stops at the next chunk, changes it and comes back. What happens depends only on that chunk, so one sweep is a
function on chunk lists with 34 cases (`py/model.py`, the table at its top):

| family | where the carry stops | rules |
|---|---|---|
| L | the lead is `1010` (right after an overflow): a new lowest digit `011` with the old lead block | 1 |
| T | a turn word: the three digit rules `0 -> 011`, `00 -> 0101`, `011 -> 00` and eleven fused words | 14 |
| T | the word `010`: an internal overflow (the lead becomes `1010`) | 1 |
| E | an end: `01` (the overflow), `011`, `01101`, `010101`, or no end word | 5 |
| I, J | an internal end `01` or `010101`, more digits 3, then `0`, `00` or `011` | 6 |
| I | an internal end `01`, more digits 3, then the end `01` | 1 |

After the rule, `norm` merges a chunk with no copies into the next one and an empty word into the block before it.

* `lean/ModelRules.lean` (generated by `python3 py/model.py lean`): each rule as the symbolic prover
  (`tools/py/bbtools/seqtm.py`) runs it, for every block length and every list of carried digits (`s_X`), then the
  same statement on chunk lists (`g_X`: from `tape IN` the machine reaches `tape OUT` in a positive number of steps),
  and the tables `turnOut`, `endOut`, `iOut`, `jOut` with their soundness lemmas. The runs that end in an overflow
  are written one cell out of phase (`(010)^x` for `(001)^x`); `rot_eq` re-phases them.
* `lean/Model.lean`: `sweep` (one sweep of the model, `none` where no rule applies), `sweep_sound` (a sweep of the
  model is a positive number of machine steps), `norm` with `tape_norm`, `iter`, `start` (step 176 is
  `C> 1010 a^5 01`, by `decide`), and **`halts_imp_stuck`: if the machine halts from blank tape, then
  `iter k c0 = none` for some k** (equivalently `not_halts_of_model`). Kernel only: `#print axioms` gives propext,
  Classical.choice, Quot.sound. `model_runs` (native_decide) runs the Lean function itself for 20,000 sweeps.
* `python3 py/model.py check 1e300`: the same function in Python agrees with the exact accelerated simulator
  `py/accel2.py` at each of the 6,540 sweeps it simulates up to 10^300 steps (the bulk sweeps in between are the
  rules T_0, T_00, T_011). So up to there the model never gets stuck. The explainer page runs it in the browser.

The rules cover every regular sweep of the counter form, short timers included; the model gets stuck only where two fused words meet or a carry reaches
a word outside the table (a carry that reaches the word `1` is a halt: F reads 1). On those two tapes it gets stuck
after 339 and 1,464 sweeps, where two fused words meet (`011011` at the end; `01101101` behind a carry), before the halts at
steps 309,457 and 4,905,443.

**What the timers do.** Index the digits from the top (j = 0 is the highest). `py/accel3.py` already uses that digit
j's timer runs out at a fixed moment X = E + V/4^K (E the number of overflows, V the counter value, K digits): the
constant key_j/4^(j+1), set when the digit is made and unchanged while it lives, whatever happens below it. So:

* A digit made at an overflow gets the old lead block, about 4^K for K digits, and the next overflow cycle wraps it
  4^K times: it runs out within a few sweeps of the next overflow and fuses with the digit above, which keeps its
  own timer (in the fusion `(2, 1) (2, x) -> ... -> (0, x+1)` the upper digit's timer x + 1 is unchanged). So "every
  timer is refilled longer than it was" (brainstorm-20-dec09 item 6) **is not true as stated**: most refills are
  short by construction, and a fusion refills nothing.
* The top timer (the block before the end, which loses one copy per overflow) is refilled, when it runs out, from
  the digit below: 3, 8, 35, 419, 1,036, 16,638 copies (overflows 1, 3, 11, 45, 464, 1,500; up to 10^3000 steps).
* The run-out moments of neighbouring digits spread apart. For neighbours j, j+1 of the lazy part U of `accel3.py`,
  g = |T_j - T_(j+1)| / 4^b, the gap between their run-out sweeps in periods of the lower digit (b its index from
  the bottom), is g = |4 key_j - key_(j+1)| / 4. Over the 247,616 pairs formed up to 10^3000 steps (`py/gaps.py
  3000`, 30 s) the smallest g is 7.75 (at 10^4 steps); after 10^100 steps no pair has g below 10^3.

A halt needs two fusions to overlap, which needs two neighbouring run-out moments within a few periods (g of
order 1), or a fusion in the low, concrete part of the counter at the wrong moment. The lazy part has never come
near; the low part (the newborn digits that run out at each overflow) is where the irregular sweeps happen, and
its timing is fixed by n0 at the overflow. What is left for a proof is an arithmetic statement about the
run-out moments of the run from blank tape: that the model never gets stuck.

## Past 10^100000 steps in Lean, and a rule that was missing (27 December 2026)

**Lean proves that the machine is still running after 3·10^100000 steps** (`runs_far` in `lean/Far.lean`; compiled code, about
seven minutes). That is further than `py/accel3.py` went (10^70169), and it no longer rests on a Python program.

*The program* (`lean/Fast.lean`) is the idea of `py/accel3.py` in a form that Lean can prove right. The regular digits of the
counter are one number v: digit i is v / 4^i mod 4 and its timer is a_i - v / 4^(i+1) with a constant a_i that never changes
while the digit lives. A stored limit, the smallest v at which a timer from digit i on runs out, says how far v can go. So any
number of sweeps between two irregular ones is one addition. Where a timer runs out, the lowest digits are taken out as chunks, the
irregular sweeps are made by the rules of the model, and the regular digits go back. More than eight regular digits below an
irregular chunk become a lazy number of their own. 10^5000 steps take 2 seconds, 10^20000 take 18, 10^80000 take 265.

*The proof* (`lean/FastSound.lean`, kernel): `Incs t` is t counts on a digit list, a run of at least t p + t(t-1)/2 steps
(`lean/CostRules.lean`: each sweep takes at least as many steps as the lead block has copies); `ups_count` says that t counts
turn v into v + t as long as no timer runs out; `adv_sound` covers every move of the program.

*The missing rule.* The model of 9 December had 33 rules, checked along the run to 10^300 steps. Near 10^5140 steps (a counter
of 4,269 digits) the run makes a sweep that none of them covers: every digit is 3, the top block has already fused into an
internal end `01`, and the carry crosses it and then runs into the end `01` of the tape. The two half-turns cancel, so the
internal end acts as one more digit 3:

    C> a^(p+2) (0101 a^(x+1)).. 01 a^(y+1) (0101 a^(z+1)).. 01   ->   C> a^(p+3) (0 a^(x+2)).. 0 a^(y+2) (0 a^(z+2)).. 01

This is rule `I_end` in `py/model.py` and `lean/ModelRules.lean`, for all block lengths. With it the model covers every sweep up to
3·10^100000 steps. It is also where the two halting tapes of `lean/Perturbed.lean` first got stuck, after 35 and 128
sweeps; with the new rule they go on to 339 and 1,464 sweeps.

What stays open: whether the model ever gets stuck later. The bound says nothing about that.

## The whole run as one map on timers (27 December 2026)

**Lean reduces the question to one arithmetic statement about a map on timer states** (`lean/KeyMap.lean`, kernel only,
axioms `propext` and `Quot.sound`). A state is the lead block n0 = p + 2, the digits with their timers (d_i, N_i), lowest
first, and the end word (`01`, `010101`, `01101`, `011` or none). The map `next` does two things. First it makes all the
ordinary sweeps up to the next event at once (`bulk`; their number `tNext` is a closed form in the counter value and the
timers). Then it makes the event, also as a closed form. `not_halts_of_keymap` says: **if `next`, started from `sInit` (lead 2,
one digit 1 with timer 5, end `01`, the tape at step 178), never returns `none`, the machine never halts from blank tape.**

The events, with P = 4^p, where p is the position of the digit whose block runs out, and w_i = 5·4^(p-1-i) + 1:

| event | when | result |
|---|---|---|
| overflow | all digits 3 | every digit becomes 0 with timer N - 1; by end word: `01` makes a new lowest digit 1 with timer n0 and lead 2; `010101` the same plus a top digit (0, 1), end `01`; `01101` gives a top digit (0, 1) and no end word; `011` gives no end word; with no end word the result is end `01` |
| top merge | the top digit's block runs out | its separator joins the end word: (2, 2) with `01` gives `010101`; (0, 1) with `01` gives `01101`; (0, 1) with no end word gives `011` |
| fusion T_q | digit p is (2, 2), every digit below it is 3, digit p + 1 is q | the digits below p become 0 with timers N_i - w_i; digits p and p + 1 fuse into one |
| T2 | q = 2 | the fused digit is (0, N_(p+1) - 1); n0 grows by 5P + 1 |
| T1 | q = 1 | a new lowest digit (1, n0 + 5P), the fused digit (1, N_(p+1) - 1); lead 2 |
| T0 | q = 0 | the N_(p+1) copies join digit p - 1 (or the lead if p = 0); n0 grows by 5P + 1 |
| T3 | q = 3 | a new lowest digit (1, n0 + 5P), N_(p+1) - 1 copies join digit p - 1, and 2 is added at digit p + 2 with carry; lead 2 |
| T3 at the top | q = 3 and the carry runs into the end word `01` (first near 10^5142 steps) | an overflow inside the fusion: with nothing above, the digits become (0, n0 - 3P), (0, N_i - w_i), (0, N_(p+1)), and the lead 16P + 1; with k ≥ 1 digits 3 above, (1, 16P), (0, n0 - 3P), (0, N_i - w_i) with N_(p+1) - 1 copies on the last, then (1, U - 1) and zeros, lead 2 |

Every event is proved in Lean as a run of the machine from the tape of the old state to the tape of the new one, for every
value of the timers and every p (`lean/Fusion.lean`: the fusions, each one fill-and-sweep five times with the visit
lemma; `lean/Timers.lean`: the events as moves of a state; `lean/KeyMap.lean`: the dispatcher and the theorem). A fusion
needs the digits below p to have room for five visits, N_i ≥ 5·4^(p-1-i) + 3; `next` checks this and returns `none` where it
fails.

So `none` does not mean a halt. It means that the run reaches a case the map does not cover: a short timer
below a fusion, a T3 whose carry runs off the top with another end word or with a digit below 3 above it, or a block that
runs out some other way. The statement "never `none`" is enough for non-halting but not necessary.

*Checks.* `py/keymap.py` (the same map) matches the simulator `py/accel2.py` at every one of the 1,677 events up to 10^300
steps (`py/keymap.py check 300`). The Lean function itself runs: `keymap_runs` (`native_decide`) makes the first 1,677 events,
and evaluated in Lean it agrees with `py/keymap.py` at 20,000 events (sweeps near 10^1832) and at 40,000 events, past the
first T3 at the top (event 27,966), on the fingerprint that `py/keymap.py run K` prints. `py/keymap.py` goes on without
getting stuck to sweeps near 10^6597 (steps near 10^13194, 10,955 digits): 72,124 events, of which 38,759 are overflows at
`01`, 22,322 T2, 7,691 T1, 2,181 T0, 1,121 T3, 21 top merges, 7 of each other overflow and one T3 at the top.

What stays open is the arithmetic statement: that `next` never returns `none`. In particular, the fusions keep the
timers additive (they only add and subtract), so the question is about how the timers of neighbouring digits compare.
The irregular lead after overflows (`WINDOWS.md`) shows that the start values are not a simple pattern.

## Where the timer map could get stuck (27 December 2026)

`py/timer_far.py` runs the map of the previous section with lazy timers (as `py/accel3.py`: digit j from the top has the timer
A_j - 4^j E - floor(V/4^(K-j)) with a constant A_j, so a bulk is one addition and an overflow at `01` is O(1)). It gives the same
states as `py/keymap.py` (`check 40000` prints the fingerprint of `keymap.py run 40000`) and is about 100 times faster.

**The map does not get stuck in 600,000 events: sweeps up to about 10^55024, steps about 10^110000, 91,392 digits** (20 minutes;
memory is the limit, since the timers take about K^2 bits). After the first few hundred events only the overflow at `01` and
the four fusions occur. There is one T3 at the top (event 27,966), and the last top merge and the last overflow at another end word come before event 2,830.

*How close it comes.* At a fusion of digit p the map needs every lower digit i to have room for the five visits,
N_i ≥ 5·4^(p-1-i) + 3. The log4 margin min_i log4((N_i - 3)/(5·4^(p-1-i))) over the 84,786 fusions with p > 0 in the first 300,000
events (`timer_far.py margins`):

* The digit that limits the margin is *old* (its timer is at least 4^(K-3)) in 72,976 fusions. Then the margin is at
  least (K - p) - 3.2. So only fusions within three digits of the top are at risk. There are five of them: events 22, 60, 381, 5,643
  and 27,966 (K - p = 3, 2, 3, 4, 2), with margins 2.30, **0.06**, 1.75, 2.63 and 0.61 (the last is the T3 at the top near
  10^5142 steps). These margins do not grow.
* In the other 11,810 the limiting digit is *young*: it was made by a lead reset a few events earlier, and its timer is one of a
  short list of values that recur exactly along the whole run (3, 4, 192, 564, 6,784, 94,985, 101,780, 108,576, 1,548,868, ...,
  most first made between events 447 and 535). Then p is small and the margin is at least 1.44 (event 87); after event 5,643 it is
  at least 2.86.

*Neighbouring run-out moments.* A digit's run-out moment, in overflows, never changes while it lives (T2 removes a
digit and leaves the others' moments; T0 and T3 move one; T1, T3 and overflows add a digit at the bottom). For each digit u,
let g_u be the gap from its run-out moment to the first lower digit that runs out after it, in periods of u. A fusion of u
needs g_u ≥ 5. Over all digits present at events 1,000 to 60,000, the smallest g is 26.8. The same values 29.4 and 66.4
come back at many positions (`timer_far.py gaps`).

*The top.* The run-out moments of the highest digits are frozen constants. After event 60,000 the top digit runs out at
overflow 14.20 million, the next at 22.25 and 38.48 million (`timer_far.py top`). That is about 26 million events away, with
about 4 million digits, well beyond an exact run (the timers alone would take about 2·10^12 bits). Until then every event is a
fusion of a digit that is not within three of the top, or an overflow.

**What an invariant has to say.** Two statements would together keep the map from getting stuck. Neither is proved.

1. *Young digits stay low.* A digit with a timer from a recent lead reset never sits below a fusion of a digit more than
   about log4 of its timer above it. This is a statement about the low part of the counter, which runs through the same
   small catalogue of patterns over and over: the 100,000 events up to sweeps 10^9168 fall into 1,085 distinct event words between
   overflows, and 16,756 + 12,278 + 6,436 of the 53,765 cycles are just nothing, one T2 at digit 0, or one T2 at digit 1.
2. *Deep fusions find old digits.* When one of the three highest internal digits runs out, the digits below have timers of at
   least 5·4^(K-3-i)·(1 + small). The margins seen there (0.06, 1.75, 2.63, 0.61) are not growing, so no simple monotone
   inequality between neighbouring timers can work. Each deep fusion depends on the lead value n0 at the latest overflows,
   and the next one is about 14 million overflows away.

So a proof would need a description of the low part that predicts its state at the frozen moments when the top digits run
out, without simulating the 4^K sweeps in between. The halting tapes of `lean/Perturbed.lean` show that such a description
must use the actual values.

## Files

- `lean/Fusion.lean`, `lean/Timers.lean`, `lean/KeyMap.lean`: the run as one map on timer states (`not_halts_of_keymap`);
  `py/keymap.py`: the same map (`check E` against `accel2.py`, `run K`); `py/timer_far.py`: the map with lazy timers, and the
  margins, gaps and top run-out moments (`check K`, `margins K`, `gaps K...`, `top K...`).
- `lean/Fast.lean`, `lean/FastSound.lean`: the program for many sweeps at once and its proof; `lean/Far.lean`: the run past
  3·10^100000 steps (`lean/check_big.sh`, not part of `check.sh`); `lean/CostRules.lean` (generated by `py/costrules.py`).

- `lean/Rules.lean` (generated by `py/rules.py`): `step0`..`step2`, one sweep without carry with its exact step count;
  `sweep0`..`sweep2`, one sweep with any list of carried digits (by induction on the list, `lean/Seq.lean`).
- `py/accel.py`: the accelerated simulator (`run`, `check` against the plain simulator, `fuzz`); `py/rlsim.py` the
  run-length simulator it uses. The sweep rule and the closed-form bulk were also compared with `tools/c/tmrun.c` at
  every sweep start up to 3·10^8 steps.
- `lean/Perturbed.lean`: `counter_2_0_halts`, `counter_43_33_halts`: two counter tapes with short timers that halt
  (`native_decide` on the list simulator), and `halts_of_eval`, the bridge from a bounded evaluation to `Halts`.
- `py/accel2.py`: the same accelerated run with local updates (chunked tape, windowed sweeps, closed-form overflow), checkpointed (`run 1eX CKPT`), with `compare` against `accel.py` and `overtest` against `rlsim`.
- `py/accel3.py`: the lazy-timer run (low part concrete, upper part as constants A_j with a heap of run-out times),
  checkpointed (`run 1eX CKPT`, exits to release memory when the process passes MAXRSS_MB and can be restarted
  from the checkpoint), with `compare` and `randcheck` against `accel2.py` and `halttest`.
- `py/model.py`: the chunk model (`check 1eX` against `accel2.py`, `lean` writes `lean/ModelRules.lean`);
  `lean/ModelBase.lean`, `lean/ModelRules.lean`, `lean/Model.lean`: the model in Lean (`halts_imp_stuck`).
- `py/gaps.py`: the gaps between run-out moments of neighbouring digits along the lazy-timer run.
- `py/perturb.py`: the search for halting counter tapes (`small`: all short ones; `random`: random timers, run with
  the accelerated simulator).

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`. Lean (`lean/Rules.lean`, kernel): the sweep rules. C
(`tools/c/triage.c`): no halt in 1,000,000,000 steps. Python (`py/accel.py`): no halt in 10^2000 steps; (`py/accel2.py`, same rules applied locally): no halt in 10^7387 steps; (`py/accel3.py`, lazy timers, checked against `accel2.py`): no halt in 10^70169 steps. Lean (`lean/Perturbed.lean`, `native_decide`): two
tapes of the counter form with short timers halt, so the tape shape alone does not decide the question. Lean
(`lean/Model.lean`, kernel): a halt needs the 34-rule chunk model to get stuck (`halts_imp_stuck`); Python
(`py/model.py`): it does not get stuck up to 10^300 steps. Lean (`lean/KeyMap.lean`, kernel): a halt needs the
timer map `next` to get stuck (`not_halts_of_keymap`); Python (`py/timer_far.py`): it does not in 600,000 events, about 10^110000 steps.

## Halts together with `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` (5 December 2026)

`../R04-pair/lean/Pair.lean`, kernel only: this machine halts from blank tape if and only if `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` does (`R04.halts_iff`; X = `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`, Y = `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`). With Y's states renamed F, A, B, C, D, E to A-F, the two tables differ only in C1 (`1RA` against `0RA`) and E1 (`1LF` against `1LD`). A joint machine on one tape with a third symbol, a *mark* for a cell where X has 1 and Y has 0, runs both: every step of it is one step of X and one or three of Y, and a closed tape language of 134 abstract configurations shows that marks are read only where the two machines agree, so the joint machine can stop only where both halt. The two holdouts are one open question, and this machine's proved run past 3·10^100000 steps is a run of X past 10^100000 steps (`R04.runsX`). See [`../R04-pair/README.md`](../R04-pair/README.md).

## Pages

- [`pages/holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/explainer.html`](../../pages/holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/explainer.html)
- [`pages/holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/proof-status.html`](../../pages/holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/lean/check.sh
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/accel.py check 3e6
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/accel.py run 1e300
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/perturb.py random 7 300 150   # about 10 minutes
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/accel3.py halttest
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/accel3.py compare 1e3000      # about 35 minutes
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/accel3.py run 1e8000          # about 2 minutes
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/model.py check 1e300        # every simulated sweep is one model rule
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/model.py lean | diff - holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/lean/ModelRules.lean
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/gaps.py 3000
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/keymap.py check 300   # the timer map against accel2.py
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/keymap.py run 20000   # about 40 seconds
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/timer_far.py check 20000   # same fingerprint, under a second
python3 holdouts/1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/py/timer_far.py margins 300000   # about 4 minutes
```
