# Closed-set test on 1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC (id 91503), 13 Nov 2026

Everything here is exploration by simulation. Nothing is proved. Scripts and raw results are in this folder.

## Summary

- The run is a chain of epochs `E(n, T) = A> (01111)^n T` with a short tail T. n grows about 8x (or 4.5x, 11.5x, 20x) per epoch.
- For every tail except S1 = `00111101111001` (and the empty tail) the next epoch depends only on n mod 4 or mod 12.
  These are finite tables and fit the closed-set method as it stands.
- An S1 epoch contains a **binary counter** whose final value is about n. The next tail depends on all binary digits
  of n, not on a remainder. S1 epochs produce S0, S3..S7, F1(1), and two families with geometric rarity: F1(j) for
  even j and F2(j) for odd j, where j can be as large as about (width of n in bits - 4) / 2.
- **Halting classes exist.** With `F2(j) = 0011110111101111 (001111)^j 000111`, the epoch `E(n, F2(j))` halts for
  j = 0, 2, 4, 6, 8, 12 and for every odd j from 17 to 29, for every n tested (100..123; j = 4, 17, 19 also at
  n = 400..403, 1000..1003, 2500, 2501). It does not halt for j = 1, 3, ..., 15 and j = 10.
- **S1 epochs reach the halting class (predicted).** For n_k = 2^(4k+6) + binary((0111)^k 000111) + 16 the S1 epoch
  ends with tail F2(2k+1). Checked by direct simulation for k = 1, 2 (n = 1495, 24023) and by the shortcut for
  k = 3..9. So **E(403154263511, S1) (k = 8) is predicted to reach E(n', F2(17)) and halt**, and likewise
  E(6450468216279, S1) (k = 9). The reduced configurations of both were run directly and do halt
  (after 6,136,725 + 21,265,191 steps for k = 8). The step from the reduced configuration to the real epoch rests on
  assumptions A1 to A3 below; the real epoch is about 7*10^26 steps long, too long to simulate.
- No even F2 tail was produced by any S1 epoch in about 75,000 sizes (all even n to 41,800, all odd n to 60,000, 900 by direct simulation, 24,000 random up to 10^12).
- Conclusion for the method: there is no closed set of the kind "finite list of tails, all sizes n >= c". If the
  prediction is right, some sizes of S1 epochs halt and others do not, depending on the binary digits of n, so the
  machine is a cryptid at the epoch level: the real run halts only if it ever meets such a size (roughly one S1 size
  in 10^9 or 10^10 by the geometric rarity, an estimate, not a count). Deciding it needs an exact epoch map (exact n')
  to follow the real sizes, and then either a hit or an invariant on the digits.
- Correction made during the work: an earlier candidate (a long tail at n about 5*10^17) came from shrinking the
  count d too far (to 24..35 blocks). With d and c kept at 120 or more it disappears. All large-size results below
  use the safer setting; `rand_*.txt` and `rand2_*.txt` used the unsafe one and their "long" tails are not reliable.

## Tails

    S0 0011110111110111   S1 = F1(0) 00111101111001   S2 = F2(1) 0011110111101111001111000111
    S3 001111011110111    S4 0011110111100111         S5 00111101111001100111
    S6 0011110111110011110111                         S7 0011110111101111001
    F1(j) = 00111101111 (001111)^j 001                F2(j) = 0011110111101111 (001111)^j 000111

Next tail by n mod 4 (n = 100 to 131; `tails2.txt`, `fam_all.txt`, and the README table for S0 to S5):

- S6 -> S3, S1, S4, S0. S7 -> S4, S3, S0, S1. F1(2) = S8 -> S1, S4, S3, S0. All F1(j), j = 2..12 except 8, have
  period 4 with outputs in {S0, S1, S3, S4}. F1(8) -> F1(2), F2(1) (period 2). F1(1) -> S5, S7, S6 (period 3).
- F2(odd): F2(1), F2(5), F2(7) period 4; F2(3), F2(9), F2(11) period 12; outputs in {S0, S1, S3..S7, F2(1)}.
- F2(even) halts for j = 0, 2, 4, 6, 8, 12. F2(10) does not halt and gives new tails (not examined).
- The empty tail behaves like S1 (irregular).
- Long tails seen from S1 (`long_res.txt`): 6 of 8 have period 4 with outputs in {S0, S1, S3, S4}; one is irregular;
  one gives F1(1) (even n) and F2(0) (odd n).

## The S1 epoch

From `E(n, S1)` the main regime eats the reservoir and builds `(001111)^K`, K about n/2. Then a counter starts
(trip = one visit to the left end):

    even n:  [0] 011111 (00111)^a 1 (001)^c 11100111 (001)^d 11 DIGITS 0011110011 (001111)^k ...
    odd n:   [0] 111    (00111)^a 1              (001)^d 11 DIGITS            (001111)^k ...

DIGITS is a binary number, most significant first, digit 0 = `001`, digit 1 = `00111`. Stable state (w, V) = width w,
value V. Closed form, fitted to a recorded counter run and equal to it on all 41,975 stable states of widths 3 to 15
(`ctrlaw.py`):

- trips since the counter started: `5*2^(w-1) - 4 + V - popcount(V) + 2*ceil(V/2) + floor(V/2)`;
- cells of `(001111)^K` used: `3*(2^w + V) - 5 + 2*[V odd]` (one word per two increments);
- blocks of `(001)^d` used: `w - 2` (one per overflow).
- Start values: even n: a = 2n+2, c = 2n, d = 2n-2, 3n cells; odd n: a = 2n+4, d = 2n-1, 3n+9 cells.

So the counter ends at 2^w + V = n - 19 or so. When the words run out the counter collapses, the eater eats `(001)^d`
(and `(001)^c`), and the next epoch starts.

**Shortcut** (`gen.py`): build the stable state with at least 60 cells of words left, replace a, c, d by small values
in the same class mod 12 (c and d kept at 120 or more), and simulate to the next epoch record. It gives the next tail, not the exact n'.

## Assumptions (each must be discharged in a proof)

- A1. The counter zone after t trips does not depend on K, a, c, d (while enough words and blocks are left). Checked:
  harvest-based shortcut equals direct simulation for all 256 even n in 100..611 and 109 more up to about 1000.
- A2. The closed form above holds for all widths. Checked for widths 3 to 15 only.
- A3. The epoch's end depends on a not at all, and on c and d only mod 12, provided c and d are at least about 40
  blocks (the shortcut keeps them at 120 or more; 120 and 240 gave the same tail on 600 random sizes up to 10^30). Checked: a+1..6 changed 0 of 150 cases;
  c or d + 12, 24, 60 changed 0 of 120 each; c or d + 1, 2, 3, 4, 6 do change the tail. Shortcut with reduction equals
  direct simulation on 2,366 reference cases (n up to 41,800).
- A4. The epoch tables for the other tails hold for all n in each class. Checked on 24 or 32 values of n only.
- A5. An epoch record is "left end in state A, tape (01111)^m + at most 60 cells, m >= 20". Tails longer than 60 cells
  would be missed.
- The exploring simulator `h2.py` jumps on four equal periods (assumptions A1, A2 in its docstring). It was used to
  find the forms, not for any count above.

## Synthetic counter starts (superseded)

`ctr.py` started the counter from arbitrary digit strings up to 9 or 11 digits with a fixed suffix: 16,360 starts, no
halt before the next epoch, but 10 of them gave F2(0). Most of those states are not reachable (the suffix depends on
the position inside an increment), so they only show that the halting tail is close by.

## Real run

Epochs at steps 42,291 (n = 63), 853,349 (293, S0), 54,698,577 (2363, S0), 3,502,378,736 (18924, S1). The shortcut
predicts tail S3 for the epoch after 18924.

## Open

- Check assumptions A1 to A3 at width 38 by some independent route (for example an accelerated simulator that runs
  the counter symbolically), so that the halting prediction for n = 403154263511 is more than an extrapolation.
- Exact n' for S1 epochs, so that the real run can be followed for many epochs with big integers.
- Why F2(j) halts for even j and for odd j >= 17 but not for odd j <= 15 (only observed).
- The epoch record misses tails longer than 60 cells unless `dump4` is used (limit 600). The scans up to 60,000
  cannot contain longer family members anyway (j is bounded by the width), but the random samples up to 10^30
  under-report F1(j >= 8) and F2(j >= 7).

## Files

`gen.py` (shortcut by closed form), `ctrlaw.py` (closed form and its check), `sc.py`, `sco.py`, `odd.py`, `scan.py`
(harvest-based shortcut), `dump*.c` (simulators that print counter records), `fam.py`, `one*.py`, `longt.py`,
`ctr.py`, `oddscan.py`; results `s1_*.txt`, `scan_even_100_41800.txt`, `rand*.txt`, `fam_all.txt`, `tails2.txt`,
`long_res.txt`, `sens.txt`, `ctr_*.txt`; exploring simulator `h2.py`, `rle.py`, `hacc.py`.
