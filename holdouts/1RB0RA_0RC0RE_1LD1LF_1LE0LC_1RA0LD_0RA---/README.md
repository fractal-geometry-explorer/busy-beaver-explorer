# 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a trusted computation, not a kernel proof. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 85142. One of the six-state holdouts whose halting from blank tape is open; analyzed by hand (group G02). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 0RC | 0RE |
| C | 1LD | 1LF |
| D | 1LE | 0LC |
| E | 1RA | 0LD |
| F | 0RA | --- |

## What it does

Sampled with the head in A at the right end, the tape has three zones (step 2,997,000; `c = 10`, `a = 110`,
`d = 110010`):

    c^40 0 c^61 a c^17 0 c^3 | d^148 0 c 0 c d 0 c 0 c d a^4 d 0 c 0 c 0 c a d 0 c 0 c d^2 0 c d^3 0 c | a^571 1 A>

- **Left counter**: a few runs of `10`; it changes only at rare moments (the left side grows like a logarithm).
- **Register**: cut into three-cell digits from the right it uses only `110` (1) and `010` (0). It has had exactly
  331 digits since step 764,833, when the tail of the time (329 blocks) was absorbed into it (it had 12 before).
  Its left part is still the fresh pattern `1010...`; every sweep changes digits only near its right (low) end:
  over the 4,244 sweeps to 10^8 steps the leftmost changed digit was within 20 of the end 93% of the time, never
  more than 60 away. The active zone eats into the fresh part very slowly (about 148 fresh digit pairs at 3·10^6
  steps, 136 at 3·10^9): a counter stepped once per sweep.
- **Tail** `(110)^t`, one block longer after every sweep (t = 21,472 at 3·10^9 steps): the bouncer, square-root
  growth. Going left the head rewrites each `110` as `001`, two blocks per 20 steps, and writes them back on the
  way right. Proved for all n (`pass`, `lean/Rules.lean`): `0 (110110)^n C> 001  ->  0 C> 001 (001001)^n` in 20n
  steps.

`py/register.py` prints the tail and the register's low end at each sample and the depth of each sweep's changes.

## Status

Open. The only halt is F reading a 1. F is entered after C reads a 1 (about 4% of steps); in the first 2·10^8
steps it always read a 0, almost always with `1011` to its left. The regular parts (tail, passes) cannot halt;
the register counter and the left counter are not understood, so the question is not reduced yet.

- Lean, kernel: halting configurations, 10^4 steps from blank (`lean/Blank.lean`); the leftward pass over the tail
  for every length, with a variant of `cross_l` that allows a fixed cell between head and repeats
  (`lean/Rules.lean`). `native_decide`: 10^7 steps.
- Computed: no halt in 10^10 steps (`tools/c/tmrun.c`); `bbtools.ctl` closes for K = 2..7 but allows F to read 1;
  n-gram CPS (widths 3..7, -H, -U) fails.

## Result: it halts (outside computation, 1 December 2026)

**It halts from blank tape after 1,047,664,076,384,998,016,388,098,204,077,682,431,819,579 steps** (about 1.05·10^42, the halting step included), in bounce
401,471,155,470,246,803,280, in state F reading 1. Found by [shok-ing/bb6](https://github.com/shok-ing/bb6/tree/main/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---) (commit `0b6e1a7`).

- **What it is.** Mirrored, with states A B C D E F renamed C D E A B F, its table is the table of
  1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- (which halts after 5.23·10^41 steps; see its README), started in state C. Both build the same wall
  and counter of block pairs; at step 775,178 this tape is the partner's bounce-349 tape with `1010` inserted near
  the end of the tail (`lean/Start.lean`, `start` and `start_is_insert`, native).
- **Why it halts later.** The inserted word moves about 1.3 cells left per tail visit and reaches the tail's active
  end at visit 101 (bounce 2.674·10^14, about 4.65·10^29 steps); the tails part there (their `sim/goodpair.py`), so
  `GoodPair` below fails and the two machines halt at different bounces (4.01·10^20 against 2.84·10^20).
- **How.** The partner's counter was re-used: in only 1,785 of the partner's 671,837 periods did a signal reach the
  cut, and the proved checker ran this machine's own cells there on the shared GPU output (its counter stayed equal
  to the partner's). From the partner's halting period it ran on its own, 4.7 hours on 4 RTX 5090s.
- **Rocq, compiled here** (Rocq 9.1.1, 2 December 2026): `Partner.v` with the partner's 27 files (byte-identical to
  those compiled on 1 December); `partner_halts_oracle` is closed. It rests on the GPU records being right, which
  were not re-run here.
- An earlier note here guessed it would halt in the same bounce as the partner, from short test tapes; those reach
  contact long before visit 101 and could not show the parting.

## Notes for later

- Decode the register: what the sweep does to its low end (it looks like a counter in an unusual numeration;
  compare consecutive samples from `py/register.py`), and when the left counter ticks.
- Then the halting question should become a question about that counter.

## Pages

- [`pages/holdouts/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/explainer.html`](../../pages/holdouts/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/explainer.html)
- [`pages/holdouts/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/proof-status.html`](../../pages/holdouts/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`](../1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
