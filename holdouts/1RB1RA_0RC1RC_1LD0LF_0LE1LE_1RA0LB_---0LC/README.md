# 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC

bbchallenge id 24009. A BB(6) holdout whose halting from blank tape is open; listed on the bbchallenge wiki as *probviously halting* (mxdys, with 16 related holdouts of near-identical behaviour). Family: **Collatz-like epochs (y ↦ ⌈3y/2⌉ countdown)**. Decision: **open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 0RC | 1RC |
| C | 1LD | 0LF |
| D | 0LE | 1LE |
| E | 1RA | 0LB |
| F | --- | 0LC |

## What it does

The run returns again and again to

    X(n, m) = 0^∞ C>0 0^n 1^m 0 1 0^∞        (n even)

Between two of them the head fills the 0s with 1s from the left, two per round trip while the tape grows by one
cell at the left, and takes 1s off the `1^m` block. The rules (n ≥ 2 even):

| case | next |
|---|---|
| m ≥ 2, n ≡ 0 (mod 4) | X(3n/2 + 4, m − 1) |
| m ≥ 2, n ≡ 2 (mod 4) | X((3n + 10)/2, m − 2) |
| m = 1 | n ≡ 0: X(3n/2 + 4, 0); n ≡ 2: new epoch X(4, 3n/2 + 6) |
| m = 0 | n ≡ 0: new epoch X(4, 3n/2 + 5); n ≡ 2: **halt** |

With `y = n/2 + 4` the main rule is `y ↦ ⌈3y/2⌉`, m losing 1 (y even) or 2 (y odd). Every epoch starts at n = 4.
From blank tape: X(4, 5) after 50 steps; epochs start with m = 5, 57 (step 2,619), 210,273,201.

**The third epoch, computed exactly** (`py/epoch.py 210273201 22`, 35 s with gmpy2): 140,180,848 macro steps, the
number growing to 82 million bits; it ends at m = 1 with n ≡ 2 (mod 4), so the run does *not* halt there and a
fourth epoch starts with m = 3n/2 + 6, a number of 82,000,544 bits (about 24,684,623 decimal digits,
m mod 2^64 = 15369781771884450229).

How: the parities of t steps of `y ↦ ⌈3y/2⌉` depend only on `y mod 2^t`, since
`f^s(2^L h + l) = 3^s 2^(L−s) h + f^s(l)` for s ≤ L. `py/fastwalk.py` iterates the low half, combines with a power
of 3, and recurses (O(M(T) log T)). It agrees with plain iteration on epochs up to m = 10^5; two block sizes agree.

## Status

* Trusted: the rules (`py/macro.py check`, all even 2 ≤ n < 60, m < 12, against direct simulation); the first
  three epochs (`py/macro.py epochs`, `py/epoch.py`).
* Lean (`lean/Blank.lean`): the halting configurations, no halt in 10^4 steps (kernel), 10^7 (`native_decide`).
* Lean (`lean/DMMap.lean`, kernel): **the machine halts iff the orbit of DeepMind's map stops**
  (`deepmind_halts_iff`; it used to be a cited axiom). Each clause of the map is a rule of `lean/DMRules.lean`,
  written by `tools/deepmind/dmproof.py` from DeepMind's configuration templates. Axioms: propext, Classical.choice,
  Quot.sound.
* Lean (`lean/Epoch.lean`, kernel): **the machine halts iff the epoch game stops** (`epoch_halts_iff`). `game` is
  the table above on (n, m); every `X(n, m)` is a state of DeepMind's map with a = b = 0 (`E`), and the map's inner
  loops (`T (a+1) b ↦ T a (b+1)`, lemmas `i7` … `i296`) and outer loops (two from c, three to b: `o77`, `o231`, `o75`,
  `o230`) add up between two of them to one case of the table (`ch0a` … `ch3b`, eight cases). So the macro rules hold
  for every n and m, and the halt happens only at `X(n, 0)` with n ≡ 2 (mod 4). Same axioms as `deepmind_halts_iff`.
* Lean (`lean/Fourth.lean`, kernel; `lean/FourthRun.lean`, `native_decide`, `lean/check_far.sh`): **no halt in the first 2^(2^82,000,000) steps**
  (`no_halt_far`), more than 10^(10^24,684,459). The third epoch (140,180,848 rounds) is evaluated with `tools/lean/TM/ResidueWalk.lean` in 27 s. The
  fourth starts with a count m of 82,000,544 binary digits. An epoch cannot stop while m ≥ 3, and a round takes at most 2 from m and
  makes n larger by a half or more, so after m/4 rounds n is above 2^(2^82,000,000) (`round`, `grow`). There is a 1 on the tape beyond
  cell n, and the head needs at least one step per cell.
* Heuristic: with fair-coin parities an epoch halts with probability 1/3, so the machine halts with probability 1,
  after about 10^(10^7.39) macro steps or more.
* Open: the fourth epoch's end.

## The exact share of epochs that halt (27 December 2026)

All in `lean/Share.lean` (kernel; uses `tools/lean/TM/FairShare.lean`). Write n = 2z + 4. A turn takes 1 off the countdown for even z and 2 for odd z, and
sends z to 3z/2 + 3 or (3z + 7)/2.

**The share (`share`).** Of any 2^j values of z in a row, with j > m, exactly **(2·2^j + (−1)^m 2^(j−m))/6** halt from `X(2z + 4, m)` at the end of the epoch.
The share is 1/3 + (−1/2)^m/6. The others start a new epoch with a countdown of at least 11 (`fate`). For every m there is a start of each sort
among any 2^(m+1) values of z in a row (`both_ends`). So "an epoch halts with chance 1/3" is exact over the starts n. The heuristic part that is
left is that the run's own epochs behave like such starts.

**One sequence decides every epoch.** The run starts every epoch with n = 4, that is z = 0. The numbers z of all epochs are therefore the same sequence
`num` = 0, 3, 8, 15, 26, 42, 66, ... Let `cost t` = 0, 1, 3, 4, 6, 7, 8, ... be what its first t turns take off the countdown (`reads`). Then for the epoch
`X(4, m)`:

| countdown | end of the epoch | Lean |
|---|---|---|
| m = cost t, num t odd | **halt** | `halts_of` |
| m = cost t, num t even | new epoch `X(4, 3 num t + 11)` | `next_of_even` |
| m = cost t + 1, num t odd | new epoch `X(4, 3 num t + 12)` | `next_of_odd` |

Every m is in exactly one row (`cover` proves at least one). Example: 5 = cost 3 + 1 and num 3 = 15, so the next countdown is 3·15 + 12 = 57. The
halting question is whether the walk 5 → 57 → 210,273,201 → ... on this one table ever meets a halting row.

**Counts** (`py/share.py bits`). Of the countdowns m below 100, 1,000, 10,000 and 100,000, 32, 328, 3,345 and 33,231 halt.

This does not decide the machine. The run has so far met three countdowns, none in a halting row, and the fourth has 24.7 million digits.

## Next steps

Done: "halts iff DeepMind's map stops" (`lean/DMMap.lean`) and "halts iff the epoch game stops" (`lean/Epoch.lean`,
27 December 2026) are kernel theorems. Deciding the machine is out of reach: it is the end of the fourth epoch.

## Pages

- [`pages/holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/explainer.html`](../../pages/holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/explainer.html)
- [`pages/holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/proof-status.html`](../../pages/holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/lean/check.sh
holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/lean/check_far.sh   # the third epoch, 1 minute
python3 holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/py/macro.py check && python3 holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/py/macro.py epochs
pip install gmpy2; python3 holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/py/epoch.py 210273201 22
```
