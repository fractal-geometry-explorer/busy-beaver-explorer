# 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC

bbchallenge id 131324. One of the six-state holdouts whose halting from blank tape is open (group G13). Family: **Collatz-like counters (doubling chains of a unary block over a stack of pair runs)**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1RC | 0RB |
| C | 0RD | 1LF |
| D | 1LE | 1RE |
| E | 1LA | --- |
| F | 1RA | 0LC |

## What it does

Write a for the pair `1 0`. Sample the run each time the head is in state A at the right end of the visited tape,
on a 0. The tape is then `P a^k 1^m` (P does not end in a pair).

### Doubling chains

A chain starts at `P a^k 0 1^5` and then, with P fixed, (k, m) runs through
(k, 11), (k-1, 18), (k-14, 48), (k-41, 110), (k-100, 232), (k-219, 478), (k-462, 968), ...:
m_0 = 18, m_t = (92*2^t + (-1)^t)/3 - 13, and the pairs fall by d_t = (m_(t+1) - m_t)/2 - (2 if t even else 4).
In the form proved in Lean:

- m = 4j+2: `P a^(K+2j+5) 1^(4j+2)` -> `P a^K 1^(8j+16)`;
- m = 4j+4: `P a^(K+2j+5) 1^(4j+4)` -> `P a^K 1^(8j+22)`.

One step: the head turns the block into pairs on the right, then zigzags; each round trip
(`P a^(p+2) 1^(8u+4) C>1 0 0 a^(r+2) 1` -> `P a^p 1^(8u+12) C>1 0 0 a^r 1`) moves two pairs from the left run into
the ones and uses up two pairs on the right.

### Chain ends

P is a list of pair runs separated by markers `1 0 0` or `1 1 0`, e.g.
`a^209 1 a^344 0 a^32 0 a^112 0 1^5` at step 4,999,243. When the last run cannot pay for the next step, the block is
converted back into pairs and the runs near the end are merged, doubled or split; then a new chain starts. Examples
(sample before -> after, as `P | k m`): `a^65 1 | 4 174 -> | 55 208`, `| 55 208 -> a^110 00 | 0 104`,
`a^5 0 | 24 110 -> a^9 1 a^47 0 a^30 0 | 0 5`. The section on halting below has proved
rules for nearly all cases.

How far back a transition reads (`py/ends.py 1000000000`, with `c/ev.c`; the leftmost cell the head visits between
two samples): of 1,506 transitions, 229 stay in the final ones, 1,015 read into the last run, 115 into the run
before it, 1 into the third run from the right, and 146 reach the left end of the tape. The number of runs rose
from 1 to 4 (first 2 runs at step 3,994, 3 at 20,402, 4 at 4,999,243). A trace of the left turns of the head
(step 244,872: `a^213 0 a^10 1^18`) shows that the round trips of a chain step do not stop at a `0` marker: when
the last run is used up, the marker is absorbed (`a^213 0 11 A>` becomes `a^213 1 A>`) and the round trips go on
taking pairs from the run before it, with the right part in a shifted phase (`a^p 11 A> a^q 11 0 a^r 11`).

So the samples are not a finite set of frames with block-length parameters. The method of
1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC (fit affine cases on whole-tape frames) does not apply as it is. It
would need frames with a left context: a window of the last runs, and steps that move a run between the window and
the context. In Lean that move is only a rewrite of the tape term.

### Halting

The machine halts on E1. Look at frames `L a^p D> 0 a^r R`: the head between a run of p pairs and a run of r pairs. Each
inner cycle uses two pairs of both runs. When both runs are used up together, that can decide the run (`lean/Ends.lean`):

- `match_halts`: `a^r D> 0 a^r 1 1 R` with only blank on the left and r >= 3 odd halts, for every tape R.
- `match_halts_below`: the same with `a^n 0` below on the left, n >= 2r + 2, and any tape further left.
- `match_even_never`, `match_odd_never`: `a^r D> 0 a^r` (r even) and `a^(r+1) D> 0 a^r` (r odd) on an otherwise blank
  tape reach the loop `1 A> a^m -> 1 A> a^(m+3)` (`loop_never`), so they never halt.

Matches further out exist too: with one more run behind, the machine can use up that run exactly as well and then never
halts (seen, not proved).

Rules for one frame, found with the simulator `c/rounds.cpp`, used in it, and proved in Lean for every length:

- the right run is used up first, and behind it stand nothing or one last run: the table in `lean/RightUp.lean` (seven
  cases, any tape L; the first two are the doubling chain);
- nothing on the left: the right side is carried over and a chain starts at a^11, `carry_all` in `lean/Carry.lean`, for
  any number of runs of at least 7 pairs;
- the left run is used up first, in `lean/UsedUp.lean` (`used0_even`, `used0_odd`, `used1_even`, `used1_odd`), for any
  tapes L and R:

  - 2 <= p <= r - 1, separator 0 or nothing below: `L 0 a^p | a^r R` -> `L | a^(2p) s a^(r-p) R`, s = 1 for p even, 0 for p odd.
  - 2 <= p <= r - 1, separator 1^(2k+1): `L 1^(2k+1) a^p | a^r R` -> `L | a^(2p-1+k) s a^(r-p+1) R`, s = 0 for p even, 1 for p odd.

Not covered: a right run used up first with two or more runs behind it, separators of an even number of ones,
very short runs, and runs that nearly match.

Together with `match_halts` the last rule gives `halt_before`: `a^(2p-1) 1 a^p D> 0 a^r R` with p >= 3 odd, r >= p and
only blank further left halts. So a halt is prepared when a run is one pair shorter than twice its neighbour.

`./rounds check` compares the frames with the plain machine cell for cell: up to frame 2,007, in 3*10^9 steps (a
whole chain from a^11 counts as one). `./rounds ends 0 4500 20000` follows 4,500 random tapes `a^x 0 a^y D> 0 a^11` (300 <= x, y < 2300) for 20,000
frames: 10 halt, 539 run for ever, 3,951 are open; many of them run together (4 different halts, 16 different endless
runs), and all 4 halts are the match of `match_halts`. From blank tape, `./rounds run 3600 26045991512` passes 26,045,991,512 frames,
26,012,398,766 of them (99.87%) by a proved rule, up to 53,738,104,949 pairs on the tape, without an end.

## Status

Open.

- Lean, kernel (`lean/Rules.lean`, generated by `py/gen_rules.py` with `bbtools.symtm`; `lean/Chain.lean` by
  hand): `chain_even`, `chain_odd` (one doubling step, for all K, j and any tape L on the left), `chain_start`.
- Lean, kernel (`lean/ChainEnd.lean`, pieces `absorb0`, `eat`, `cycR` in `lean/Rules.lean`): a chain end at a `0`
  marker. The marker is absorbed, then t turns of the eating cycle `L (10)^(x+2) C>(10)^(k+1) 110 (1010)^(n+1) R ->
  L (10)^x C>(10)^(k+5) 110 (1010)^n R` follow (`end0`). In the first 10^9 steps the run passes 51 times through the start
  of `absorb0` and 73 times through an eating frame (`c/end0.c`). The ends of the eating cycle are not proved.
- Lean (`lean/Blank.lean`): no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- Lean, kernel (`lean/EndRules.lean`, generated by `py/gen_ends.py`; `lean/Ends.lean` by hand): the two ways the run can
  end, see Halting; `lean/UsedUp.lean` by hand: the chain ends at which the left run is used
  up first; `lean/RightUp.lean` and `lean/Carry.lean` by hand: those at which the right run is used up first, and the
  carrying of the pairs when nothing is left on the left.
- C + Python (`py/chains.py 1000000000`): 162 chain starts and 776 chain steps in the first 10^9 steps, all as
  the rule says; 406 other transitions (chain ends).

## Later

1. Prove the rules for a right run that is used up first with two or more runs behind it.
2. Use the rules to jump over many chains at once, and follow the run much further.
3. Look for a relation between neighbouring runs in the run from blank tape that forces or excludes a match.

## Pages

- [`pages/holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/explainer.html`](../../pages/holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/explainer.html)
- [`pages/holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/proof-status.html`](../../pages/holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/lean/check.sh
python3 holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/py/gen_rules.py > holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/lean/Rules.lean   # regenerate the pieces
python3 holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/py/gen_ends.py > holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/lean/EndRules.lean
g++ -O2 -std=c++17 -o rounds holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/c/rounds.cpp && ./rounds check 1000000000
python3 holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/py/chains.py 1000000000   # the chain rule on the run, ~30 s
python3 holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/py/ends.py 1000000000     # how far back each transition reads
cc -O2 -o end0 holdouts/1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC/c/end0.c && ./end0 1000000000   # absorb0 / eat frames on the run
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 2, runs from blank tape without a halt to 4.56·10^25 machine steps (exact; tape:
4,566,439,366 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(18,530,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC 2 1000000000000000 run.ck 300`.
