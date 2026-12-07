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

Open. Lean: only the generated files (halting configurations; no halt in 10^4 steps by the kernel, 10^7 by
`native_decide`). C: no halt in 10^9 steps.

## What it does

At left-end switches the tape is `0 0 1^x 0 1^y 0 1 1` (1428/2925, 3993/327, 1374/2907 near 10^9); at right-end
switches `1^4 0^u 1^v 0 0 1 1 1 0` (3828/493, 4043/244). The sizes are erratic.

Halting: E on a 1, entered only from D on a 0 (writing 1, moving left): a halt is exactly `1 D>0`.

Growth: 474 side switches in 10^9 steps; after 5·10^8 they are ≈ 0.246·w² steps apart and add ≈ 8 cells each, so
width ~ t^(1/3) (fitted 0.327; 4,362 cells). `py/shape.py` and `py/switches.py` print all of this from a `tmrun ... records` log.

## Later

1. ~~Find the rule that maps one side switch to the next~~: done, see "Decoded" below (the round map, `lean/Rounds.lean`).
2. Run the round map far past 8.9e12 rounds (the job above), and prove the round map from the machine itself, so
   that the cited axiom is no longer needed.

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

```sh
gcc -O2 -o /tmp/nearmiss holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/c/nearmiss.c && /tmp/nearmiss 10000000000   # 70 s
python3 holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/py/dm_rounds.py    # round map = DeepMind's next, 2000 steps
```

## Pages

- [`pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/explainer.html`](../../pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/explainer.html)
- [`pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/proof-status.html`](../../pages/holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/lean/check.sh
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA 1000000000 records 100000 > /tmp/rec.txt
python3 holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/py/shape.py /tmp/rec.txt a=10
python3 holdouts/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA/py/switches.py /tmp/rec.txt a=10
```
