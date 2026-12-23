# Hunting the one-number map of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` (23 December 2026)

The decode in [`../README.md`](../README.md) (C2, parts 1 and 2) reduced the machine to a map f on single tapes:
from `0 0 (1 0)^(n-1) 1` with C on the left 0, the run reaches the next single tape with f(n) ones, and the run from
blank tape is the orbit 2 → 5 → 11 → 20 → 23 → … . The machine halts from blank tape exactly if some f-call on that
orbit halts before it returns. Everything here is trusted computation (C++ and Python), nothing is proved.

## Results

* **No start halts below 4·10^8.** f(n) was computed for every n from 1 to 400,000,000 (all residues, not only the
  orbit): every call returns to a single tape, with f(n) − n a positive multiple of 3. So the run from blank tape does
  not halt before its single tape passes n = 4·10^8, which is about 10^25 steps (the cost grows like n³: 1.3·10^21
  steps at n = 2·10^7).
* **A fast exact f.** `c2hunt.cpp` runs the repo's accelerator `tools/c/rleaccel.cpp` (block size 2 with the back
  symbol, every jump proved by a symbolic replay) from a single tape to the next: about 66,000 calls a second near
  n = 10^8. Direct simulation needs about n² steps per call. Checks: equal to `c/single.c` for every n ≤ 900 (value
  and step count, which is 9 higher here because the call is cut 9 steps later), equal to the Python accelerator
  (`lists.py`, a different sampling of the run) for n ≤ 5,082, and equal digests with the plain block-2 machine on
  n = 100,000 … 100,999.
* **What a halt looks like.** Write the tape at C-at-left-edge times as blocks of `10` separated by markers
  (`|` = `11`, `x` = `1000`, `y` = `100`). `halting_lists.py` runs every list of up to three blocks of length 0 to 6:
  the lists that halt before the next left-edge time are those where a sweep meets **an empty block between two
  markers** (`| |`, or `y |`, or a `|` at the very front), for example `[20 | 0 | 10]`. An empty block at the right end
  is harmless and does occur (`[62 | 1]` → `[62 x |]`). None of these patterns occurs in the 4,564 transitions logged from n ≤ 1,201.
* **f reads n in binary.** With j(n) = (f(n) − n)/3: j = 1 for even n, j = 2 for n ≡ 1 (mod 4), and in general j is
  constant on most residue classes mod 2^m, for all three residues mod 3 alike. The share of classes mod 2^m on which
  j still varies (n ≤ 3·10^6) is 25% at m = 3, 9.4% at m = 5, 2.7% at m = 10, 0.71% at m = 15, 0.34% at m = 18,
  a factor of about 0.77 per digit. The counts in the scan are exact dyadic fractions: of every 10^8 consecutive n,
  exactly 5·10^7 have j = 1, 2.5·10^7 have j = 2, 1.25·10^7 have j = 3, 3,125,000 have j = 4 and as many j = 5. The
  largest j below 4·10^8 is 55 (n = 332,562,223). On the orbit the mean j is 3.0 (2,205,115 calls to n = 2·10^7).
* **The deep cases do not halt either, as far as sampled.** A number is "deep" when the call has to read all of
  its binary digits. `c2deep.cpp` walks down the tree of undecided classes, choosing a random undecided digit at each
  level, and checks every value it evaluates: 3,000 walks to 60 digits (650,735 calls, j around 45 at the bottom)
  and 1,300 walks to 90 digits (424,072 calls, j around 66). No halt. An undecided child existed at nearly every
  level (2,994 of 3,000 walks reached 60 digits).

## What this says about halting

A halt needs a block that has been halved down to nothing while markers remain on both sides of it. No single tape
below 4·10^8 does that, and no sampled deep one up to 2^96. So halting starts, if there are any, have density
below about 10^-8 among all n, and the orbit visits only about one n in nine. No halting start is known, so there is
no model yet that gives odds for the orbit; a longer run is cheap but should not be expected to find a halt. The
useful next step is a proof: the complete block-list rules (part 2 of the decode stopped at the three-block shapes),
then an invariant that keeps interior blocks non-empty. The dyadic structure of j suggests stating the rules on the
binary digits of the block lengths.

## Long runs

Four checkpointed jobs (`notes/long-runs.md`) ran for two chunks on 23 December and were then paused, with no halt:

* `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA----c2-orbit` followed the orbit from n = 2 to **n = 3,678,880,307**
  (405,600,000 returns, mean j = 3.02, largest j = 53 at n = 446,698,511). By the n³ scaling that is about 8·10^27
  steps of the machine. `PROGRESS`: `calls=405600000 stops=0 maxj=53 dig=1e2f15e48f762a0d`.
* `…-c2-scan-0`, `-1`, `-2` computed f for every n in [400,000,001, 1,022,860,000], [2,400,000,001, 3,023,120,000]
  and [4,400,000,001, 5,017,640,000]: 1.86·10^9 more starts, none halts, largest j = 53. With the first scan, **every
  n up to 1,022,860,000** returns to a single tape. The dyadic counts hold exactly on aligned ranges (of the
  623,120,000 starts of the second range: 311,560,000 with j = 1, 155,780,000 with j = 2, 77,890,000 with j = 3,
  19,472,500 each with j = 4 and j = 5).

The jobs are resumable (`longrun.py retry`, then `run`; a checkpoint is a few kilobytes): the orbit toward 10^11
and the scans to 6.4·10^9. Each `PROGRESS` line carries an FNV digest of the f values for independent reruns.

## Files and checks

    g++ -O2 -w -o c2hunt holdouts/F10-clusters/c2hunt/c2hunt.cpp
    ./c2hunt table 1 900              # n f(n) steps; compare with c/single.c
    ./c2hunt scan 100000 101000       # FINAL ... dig=38d11a462b283426
    ./c2hunt orbit 20000000           # FINAL orbit n=20000009 calls=2205115 ... dig=12999c317109a1ee (40 s)
    g++ -O2 -w -o c2deep holdouts/F10-clusters/c2hunt/c2deep.cpp && ./c2deep 7 3000 60
    python3 holdouts/F10-clusters/c2hunt/lists.py 47         # the block lists of one call
    python3 holdouts/F10-clusters/c2hunt/halting_lists.py    # which small lists halt (about 2 minutes)

`orbit` and `scan` write `state.txt` and `PROGRESS` in the current directory (or `$LR_CKPT`) and resume from them;
`verify.py` checks a checkpoint. `scan400M.txt` holds the summaries of the four scan parts below 4·10^8 (j histograms
and digests).
