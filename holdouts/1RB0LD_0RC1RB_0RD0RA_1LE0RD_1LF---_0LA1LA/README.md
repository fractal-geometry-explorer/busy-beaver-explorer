# 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA

bbchallenge id 12891. One of the six-state holdouts whose halting from blank tape is open. Family: **two long blocks of 1s, regrown from one end**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 0RC | 1RB |
| C | 0RD | 0RA |
| D | 1LE | 0RD |
| E | 1LF | --- |
| F | 0LA | 1LA |

## Status

Open. Lean: the machine halts from blank tape if and only if the orbit of the round map stops
(`lean/RoundsTM.lean`, kernel), and it does not halt in the first 7·10^27 steps (`lean/Long.lean`: the exact step
counts of 2·10^9 rounds, `native_decide`; see "Exact step counts" below). C: no halt in 10^9 steps.

## What it does

At left-end switches the tape is `0 0 1^x 0 1^y 0 1 1` (1428/2925, 3993/327, 1374/2907 near 10^9); at right-end
switches `1^4 0^u 1^v 0 0 1 1 1 0` (3828/493, 4043/244). The sizes are erratic.

Halting: E on a 1, entered only from D on a 0 (writing 1, moving left): a halt is exactly `1 D>0`.

Growth: 474 side switches in 10^9 steps; after 5·10^8 they are ≈ 0.246·w² steps apart and add ≈ 8 cells each, so
width ~ t^(1/3) (fitted 0.327; 4,362 cells). `py/shape.py` and `py/switches.py` print all of this from a `tmrun ... records` log.

## Few starts halt (27 December 2026)

The run from blank tape comes to round (4, 11) of the round map `rnext` (`lean/RoundsTM.lean`). One can start at (x, 11) for any x, or at (x, c) for any c, and ask
how many x lead to a halt.

**Lean (`few`, `lean/Few.lean`, kernel).** For every c and R: of **all** x, fewer than **4^(R + 1)** halt from (x, c) within R + 1 rounds. For x + c ≥ 15 the
machine does the same (`halts`, `runs`). For example, of the x below 2^1,000,000 fewer than one in 10^12,000 halts within 480,000 rounds.

**Why few halt.** Take x < x' whose runs make the same kinds of rounds: up, down with even c, down with odd c. The first run always has the smaller x and at least
as large a c (`Ord`). A halt needs 2x − c = 1 or 2, and 2x − c is always smaller in the first run. So the two runs cannot both halt in the same way, and
at most one start belongs to each history.

**Counts** (`py/few.py late`). Of the 4,096 starts x < 2^12, 18, 162, 853 and 1,508 halt within 10, 100, 1,000 and 10,000 rounds.

The sum x + c grows by only a few per round, so a long tape needs very many rounds to double. The bound speaks about the early part of a run. It counts
starts and does not say whether x = 4 is one of the rare ones. The machine stays open.

## Later

1. ~~Find the rule that maps one side switch to the next~~: done, see "Decoded" below (the round map, `lean/Rounds.lean`).
2. Run the round map far past 8.9e12 rounds (the job above; target 10^15 since 9 December, see "Faster hunt").
3. ~~Prove the round map from the machine itself~~: done, `lean/RoundsTM.lean` (no axiom; see below).

## First look

Growth class **power/power** (left: power, exponent 0.34; right: power,
exponent 0.32). After 1,000,000,000 steps: 4,363 cells visited (1,385 left of the
start, 2,198 right), 4,240 ones.

- left, step 966,244,023: `D>0 0 1^4125 0 1^161 0 1^2`
- left, step 993,152,325: `D>0 0 1^1428 0 1^2925 0 1^2`
- right, step 957,843,818: `1^4 0^458 1^3814 0^2 1^3 B>0`
- right, step 980,513,054: `1^4 0^3828 1^493 0^2 1^3 B>0`

## Decoded: the split point follows an expanding map (7 December)

This is the 8th Beaver Math Olympiad problem. DeepMind's halts-iff map (`lean/DeepMindMap.lean`, cited) works on
`P(b, k, c) = 1111 0^b F> (111)^k 0 1^c 011`. Taken a whole *round* at a time, from `P(x, 0, c)` (x zeros, c ones;
the left-end switches above are these rounds) it becomes a map on pairs, proved by the kernel in `lean/Rounds.lean`:

| case | round | Lean |
|---|---|---|
| `c >= 2x` | `(x, c) -> (3x+3, c-2x+2)` | `round_up`, `round_zero` |
| `c = 2h <= 2x-4` | `(x, c) -> (x-h-2, 3h+5)` | `round_down_even` |
| `c = 2h+1 <= 2x-3` | `(x, c) -> (x-h-2, 3h+8)` | `round_down_odd` |
| `c = 2x-2` or `2x-1` | the map stops: the machine halts | `round_halt_even`, `round_halt_odd` |

(the two exceptions `(3, 4)` and `(2, 3)` occur only at the start). What this means:

- **The total is almost conserved.** `S = x + c` grows by exactly 3 or 5 per round (about 4.33 on average), so the
  width grows linearly in rounds, and each round costs about S^2 machine steps: that is the width ~ t^(1/3) above.
- **The split point is chaotic.** `u = x/S` follows `u -> 3u` for u < 1/3 and `u -> (3u-1)/2` for u > 1/3, an
  expanding map of [0, 1] whose invariant density is uniform (both branches are onto). This is "how the split point
  moves". The machine halts exactly when a round starts on the split point itself: `3x = S+2` (c = 2x-2) or
  `3x = S+1` (c = 2x-1).
- **No congruence excludes the halt.** Along the run `x = 0` or `c = 2` (mod 3) after the first round, but the halting
  pairs occur in the reached residue classes at every modulus 3^j tried, and halting pairs have as many ancestors
  under the inverse map as other pairs (`py/ancestors.py 24 3000 3000000`).

### The round map from the machine itself (no axiom)

`lean/RoundsTM.lean` proves `halts_iff_rounds`: the machine halts from blank tape **if and only if** the orbit of
`rnext` (the table above) from `(4, 11)` stops. It does not use DeepMind's cited map: `#print axioms` lists only
`propext`, `Classical.choice` and `Quot.sound`. The pieces are 14 tape lemmas in `lean/RoundRules.lean`, generated by
`py/roundrules.py` (each a symbolic run of the machine checked by the kernel): the inner loop, the round ends for
x = 0, the `c >= 2x` end, the two `c < 2x-2` ends, and the halts (for `c = 2x-2`, a run to a fixed 1758-step tail; for
`c = 2x-1`, a run to a 1733-step tail). Blank tape reaches `P(4, 0, 11)` in 233 steps, and `x + c` grows by at least
3 a round, so only rounds with `x + c >= 15` are needed (which leaves out the two small exceptions). So a halt found by the hunt
is a halt of the machine with no cited step in between.

### Exact step counts and a long proved run (27 December)

Every piece of a round has an exact step count (`lean/RoundRules.lean`), and they add up to closed forms
(`lean/Cost.lean`, kernel): one turn of the inner loop with k words `111` on the right takes 8k + 7 steps, so a round
with c >= 2x takes 4j^2 + 14j + 38 steps (x = j + 1; 28 for x = 0), and a round with c = 2h or 2h + 1 below 2x - 2
takes 4h^2 + 11h + 34 or 4h^2 + 11h + 58 (`rcost`, `round_cost`: the machine goes from `P(x, 0, c)` to the next round
in exactly that many steps). `go` runs the round map from blank tape and adds up the counts, and `runs_of_go` turns
the total into a run of the machine (`no_halt_kernel`: 100 rounds take 986,847 steps, so no halt in 900,000, by the kernel). `lean/Long.lean`
evaluates 2·10^9 rounds with compiled code (`check_long.sh`, about 7 minutes, not part of `check.sh`): they
take 7,418,404,096,563,638,415,230,467,762 steps, so **the machine does not halt in its first 7·10^27 steps**
(`no_halt_long`). x + c grows by 3 to 5 a round and a round costs about its square, so n rounds take about n^3
steps; the 2.08·10^13 rounds of the halt hunt (a trusted C run) correspond to roughly 10^40 steps.

**Random model.** With x uniform in [0, S], a round halts with probability (2/3)/S, so with S about 4.33n the
expected number of halts in rounds n1..n2 is about 0.154 ln(n2/n1), or **0.35 per tenfold of rounds**: the sum
diverges, so in this model the machine halts with probability 1, but slowly. The near misses fit the model: in
10^10 rounds each value of d = c - 2x + 2 between -30 and 30 occurs about 1.5 times (expected 1.5), except that d = 0
and d = 1 (the halting values) never occur. The run has had no halt where the model expects about 3.5 (rounds 10^3
to 8.9e12, the depth reported upstream): a 3% event, so a hidden obstruction is possible but not shown.

**Halt hunt.** `c/hunt.c` iterates the round map at about 1.2e8 rounds a second and logs every |d| <= 3. It runs as
the resumable job `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA-bmo8-round-hunt` (target 10^14 rounds; S fits in 64
bits to past 10^17). It reproduces the near misses of the wiki's analysis (d = -1 at rounds 464, 6,056,799 and
2,012,212,667). Going from 8.9e12 to 10^14 rounds gives a halt with probability about 1 - e^(-0.37) = 0.3 if the model is
right. A halt found this way is a decision through the cited map, and the round numbers make it checkable.

**Faster hunt (9 December).** `c/hunt_fast.c` runs the same map about 5 times faster (6.5e8 rounds a second on the
thread machines against 1.3e8 for `hunt.c`). It works on S = x + c and d = c - 2x + 2 (so x = (S - d + 2)/3), where one
round is

| d | new d | new S |
|---|---|---|
| d >= 2 (up) | 3d - 2S - 8 | S + 5 |
| d < 0 (down) | floor((3d + 17)/2) + S | S + 3 (d even), S + 5 (d odd) |
| 0 or 1 | halt | |

(one formula covers both down cases, since floor((3d+17)/2) = 3d/2 + 8 for even d), and it picks the branch with
`cmov` instead of a jump, because the branch is a coin flip that the CPU cannot predict. Rounds with -2 <= d <= 3 leave
the fast loop and are logged and checked one at a time. It keeps `hunt.c`'s checkpoint format, so the longrun job
switched to it in place at round 2.045e13; `py/hunt_verify.py` checks a checkpoint's invariants on resume. It agrees
with `hunt.c` on 10^10 rounds from the round-2.027e13 state, and on 3·10^9 rounds from the start including every near
miss. The job's target is now 10^15 rounds (112 times the 8.9e12 reported upstream), about 17 core-days; under the
model the stretch from 8.9e12 to 10^15 holds a halt with probability 1 - e^(-0.35·2.05) = 0.51. (An earlier version of this
page said that nothing is faster than one round at a time. That was wrong, see the next paragraph.)

**Eight rounds at once (28 December).** `c/hunt_jump.c` does 1.35 to 1.43·10^9 rounds a second where `hunt_fast.c` does 0.64·10^9. The branch of a round depends on the leading digits of d,
the rounding on the last ones, and the two can be separated:

- With u = (d + 2S)/(3S) the branches follow u -> 3u/2 (u < 2/3) and u -> 3u - 2 (u > 2/3). [0, 1] is cut into 512 cells. All u of a cell, with a margin beside it, make the same next
  7.7 rounds on average. So a 64-bit copy of u alone tells the cells ahead of time.
- For a fixed word of branches with m down rounds, all the parities met on the way depend on one number, z = (d + rho S) mod 2^m, with rho fixed by the word. One table entry for z holds all the rounding.
- The cell around u = 2/3 has no word. It is done in single rounds, and a halt can only be there.

Checks: the margin is worked out when the tables are made, and the program stops if S leaves the range where it is enough (up to 1.7·10^16, about round 4·10^15). It ends in the same state as `hunt_fast.c` after 10^11
rounds of the real run from round 8.931·10^14, and as single rounds on 3.4·10^10 rounds from 180 other starts. It finds all 350 halts planted 1,000 to 4,000 rounds ahead (`py/plant.py`). At every
checkpoint it repeats 2·10^7 rounds one by one. The hunt stood at 8.93·10^14 rounds on 28 December, with no halt.

```sh
gcc -O2 -o /tmp/hf holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/c/hunt_fast.c && /tmp/hf --bench 3e9 4 11   # 3e9 rounds, 5 s
gcc -O3 -march=native -o /tmp/hj holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/c/hunt_jump.c -lm && /tmp/hj --bench 3e9 1597551765214821 2269814769982142   # 2 s
gcc -O2 -o /tmp/nearmiss holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/c/nearmiss.c && /tmp/nearmiss 10000000000   # 70 s
python3 holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/py/dm_rounds.py    # round map = DeepMind's next, 2000 steps
```

## Pages

- [`pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/explainer.html`](../../pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/explainer.html)
- [`pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/proof-status.html`](../../pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/lean/check.sh
holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/lean/check_long.sh   # 2·10^9 rounds with step counts, about 7 minutes
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA 1000000000 records 100000 > /tmp/rec.txt
python3 holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/py/shape.py /tmp/rec.txt a=10
python3 holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/py/switches.py /tmp/rec.txt a=10
```
