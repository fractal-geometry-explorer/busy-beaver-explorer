# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB

bbchallenge id 110453. One of the six-state holdouts whose halting from blank tape is open. Family: **blocks of 1s split in halves and thirds**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LC | 0RE |
| C | 1LD | 1LC |
| D | 1LA | 1RD |
| E | 1RF | 1RB |
| F | --- | 0RB |

## Status

Open. Lean: the generated files (halting configurations; no halt in 10^4 steps by the kernel, 10^7 by
`native_decide`) and the block map. C: no halt in 10^9 steps (plain), 1.6·10^26 (rleaccel), about 10^30 (the era map,
below). **Trusted computation (December 2026): the orbit runs along a trunk `C0(k)` visited at era 27k + 2, and every
k < 2^64 returns to the trunk with no odd-weight era, so no halt in the first 27·2^64 + 2 eras (at least 6.7·10^59
steps, about 1.2·10^62).** See "The era map" below.

**27 December 2026: a halt needs a tape of seven blocks or more, and there are at most five for every tape below size 2^120
(no halt in the first 3·2^118 ≈ 10^36 eras, about 10^108 steps).** See "Why the last block does not run out" below.

**27 December 2026: no halt in the first 10^105 steps, now a Lean proof** (`lean/check_far.sh`). See "The same in Lean" below.

## What it does

At the left end the tape is two to four blocks of 1s split by single 0s, with lengths cut in halves and
thirds from one trip to the next (`0 1^1318 0 1^1975 0 1^655`, `0 1^661 0 1^2312 0 1^989`, `0 1^332 0 1^1489 0 1^1652 0 1^494`,
`0 1^2651 0 1^1323`). At the right end it is an alternating stretch then a solid block (`(10)^1333 1^1336 0`).

Halting: F on a 0, entered only from E on a 0 moving right: a halt is exactly `E>0 0` (equivalently `B>1 0 0`).

Growth: 1,401 side switches in 10^9 steps; after 5·10^8 they are ≈ 0.107·w² steps apart and add ≈ 2.9 cells each, so
width ~ t^(1/3) (fitted 0.335; 4,002 cells). `py/shape.py` and `py/switches.py` print all of this from a `tmrun ... records` log.

## Later

1. Find the rule that maps one side switch to the next (sizes of the runs), as was done for the hole-wandering
   machines of this group (e.g. `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`), and prove its pieces with `bbtools.symtm`.
2. Show that the halting pattern can never arise from the shapes seen.

## First look

Growth class **power/power** (left: power, exponent 0.336; right: power,
exponent 0.334). After 1,000,000,000 steps: 4,003 cells visited (2,433 left of the
start, 813 right), 2,945 ones.

- left, step 974,655,988: `C>0 1^332 0 1^1489 0 1^1652 0 1^493`
- left, step 993,844,057: `C>0 1^2662 0 1^1332`
- right, step 970,224,729: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 988,521,386: `1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `

## Pages

- [`pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/explainer.html`](../../pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/explainer.html)
- [`pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/proof-status.html`](../../pages/holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/lean/check.sh
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB 1000000000 records 100000 > /tmp/rec.txt
python3 holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/py/shape.py /tmp/rec.txt a=10
python3 holdouts/1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/py/switches.py /tmp/rec.txt a=10
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 2, runs from blank tape without a halt to 1.60·10^26 machine steps (exact; tape:
2,177,370,876 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(17,620,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB 2 1000000000000000 run.ck 300`.

## The era map (stack family "halving", December 2026)

Source: DeepMind's stack reduction (cryptids PR 58, `BB6/Accelerations/StackReduction/M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB.lean`),
`nextStack516`. A mode-0 configuration is `0^inf A>0 1^(d1+1) 0 1^(d2+1) 0 ... 0^inf`, written R = [d1, ..., dn].
One era is the run to the next such configuration: A steps onto the first block, B eats it two cells at a time,
an odd remainder crosses the separator into the next block (`w010`), an even remainder turns back, and the leftward
drain rebuilds the blocks. DeepMind proves in Lean (kernel, their repository) that for even weight
W(R) = sum(d+1) the machine goes from R to `nextStack516 R` (`step_mode0_exact`), with W growing by 4, or by 5
when the turn happens right after crossing into a block with d = 0 (`turnHeadBonus`); a halt needs the scan to reach
the right end with an odd remainder (`scan_odd_tail_halts`), which even weight excludes. So **a halt needs an era
of odd weight first, i.e. a scan that crosses an odd block and stops on a block with d = 0.**

- `py/era.py`: the map transcribed literally (`nxt`), with the halt case for odd weight, and a run-length form
  (`nxt_rl`, the word list `ws` as counts) that costs O(len R) per era; exact machine steps of an era
  (`era_steps`, a closed form in the counts). `python3 era.py validate 3e6`: every mode-0 configuration of the
  first 3·10^6 machine steps is the next era of the previous one (140 eras, blank tape reaches [3] at step 5);
  `python3 era.py validate_steps 1e7`: the step formula is exact on all 212 eras of the first 10^7 steps.
- `c/erarun.c`: the same in C (identical lists to py on 3,000 eras, identical step sums on 10^5). From [3]:
  10^10 eras without a halt, 9.98·10^29 machine steps (steps ≈ 0.998·eras³), in 6.5 minutes. Every era has even
  weight (W = 4e + 4 at era e, no bonus era); lists have 2 to 5 entries; the smallest entry after era 11 is 5.
- **The trunk.** `C0(k) = [72k + 8, 36k + 2]` (DeepMind's `era516_even`, `era516_mod8_5`, `era516_mod8_7` prove
  `C0(k) ->^27 C0(k+1)` for k even, 5 or 7 mod 8). On the orbit, C0(0) is era 2 and C0(k) is reached exactly at era
  27k + 2 or skipped: from C0(k) the orbit reaches C0(k + d) in 27d eras. To 10^10 eras: d = 1 for 346,498,773 k,
  d = 2 for 11,935,695, d = 3 for 69 (first at k = 4,397,283). In between it passes 3-element hubs
  `H_c(a, z) = [2a + 4, 2z + a + c, z]` where a is halved once per era (DeepMind's `hub516_*`): the excursion
  depends on the 2-adic digits of k, a halving tower.
- `py/trunk.py K`: the map on residue classes k = p + q·u, lists of affine forms in u, a class split when a
  parity depends on u. A class is closed when C0(k) reaches C0(k + d) for constant d with every era of even weight.
  `python3 trunk.py 64` (65 s): every class mod 2^64 closes (d = 1 to 4; 41,050 classes) except 17,248 classes of
  modulus 2^65 (measure 4.7·10^-16), whose single members below 2^64 are run directly (d = 4 or 5). Fraction with
  d = 1: 991/1024 = 1 − 33/1024. **So every k < 2^64 returns to the trunk without an odd-weight era: no halt in the
  first 27·2^64 + 2 eras.** With the step formula (the first era from C0(k) alone takes 1620k² + O(k) steps and at
  least one k in every 5 is visited) that is at least 6.7·10^59 machine steps; by steps ≈ eras³ about 1.2·10^62.
- **Lean** (`lean/Era.lean`, `lean/EraCover.lean`, written by `py/eralean.py 6`, in `check.sh`, core Lean): the
  map in run-length form; `start` ([3] reaches C0 0, kernel); `trunk_native_100000` (the first 2.7·10^6 eras keep the
  trunk pattern, `native_decide`); for the nine classes closing at modulus ≤ 2^6, one lemma per era for every u
  (`era_step`: unfold the scan one block at a time, `omega` decides each comparison) and `cls_p_q`:
  C0(p + q·u) → C0(p + q·u + d) in 27d eras; `returns`: every k ≥ 64 not ≡ 35, 49, 99, 113 mod 128 returns to the
  trunk (kernel). The link to the machine is DeepMind's (`step_mode0_exact`), or `era_sound` in `lean/EraRun.lean`; a larger K only adds lemmas
  (K = 6: 270 lemmas, 2.5 minutes).
- **What a proof needs.** The classes still open shrink in measure (3.9·10^-8 at 2^32, 4.7·10^-16 at 2^64) but grow
  in number (336, then 17,248): the jump d grows without bound along 2-adic limits of k, so finitely many
  classes cannot cover all k. A proof needs the self-similar structure of those deep classes (a level map, as in the
  H2 proofs of PR 64 and PR 66), or a closed set of hub families with the even-weight shield. Since the trunk visits
  every k in order, a single halting class would make the machine halt at its first member.

## Why the last block does not run out (27 December 2026)

Everything here is about the era map of `py/era.py`. R = [R0, ..., R(n-1)] has n blocks, W = sum(R_i + 1). An era crosses
j blocks (j = 0 if R0 is odd; else R0 even, R1..R(j-1) odd, Rj even) and is an affine map for each (n, j). With
h_i = floor(k_i / 2), k_0 = R0 + 1, k_i = R_i, and a missing block read as -1:

- j = 0: [R1 + 4 + h0, R2 + h0, R3, ...]
- j >= 1: [h0 + 2, h1 + h0 + 2, h2 + h1 + 1, ..., R(j+1) + 3 + h_j + h_(j-1) (+1 if j = 1), R(j+2) + h_j - 1, R(j+3), ...]

The number of blocks changes by +1 (j = n-1, an **end pass**), 0 (j = n-2) or -1 (j <= n-3); from two blocks j = 0 gives two.

1. **When it can halt.** A halt needs odd W. W grows by 4 per era unless the scan stops on a block with R = 0, and W = 4 at
   [3], so W = 0 mod 4 until an inner or last block is 0. New blocks other than the last are >= 1 by the formula, so
   the last block has to reach 0. (R0 >= 5 is kept as well.)
2. **Positive coordinates.** a_0 = R0 - 4, a_i = R_i - 7 - a_(i-1)/2. In these every (n, j) is a matrix without negative
   entries plus a constant: crossed blocks give a_i' = (a_i + a_(i-1))/2, then a_j' = a_(j+1) + a_j + a_(j-1)/2 + 19/2, and
   the rest move one place left. The last coordinate c = a_(n-1) is the **conserved quantity**: c' = c + const (j <= n-3),
   -c/2 + const (j = n-2), c/4 + const (end pass). It lies in a fixed coset of 2^-(n-1) Z, so it takes finitely many
   values for each n. For two blocks D = R0 - 2 R1 = -(2c + 10) stays in [-5, 21].
3. **No two end passes in a row** from n >= 3 blocks: that would need R = [0, 3, ..., 3, 0] mod 4, so W = 2 mod 4.
4. **Chains.** Let rho_k be the sum of the last k blocks. Eras with j <= n-k-3 do not touch them. An end pass at worst
   halves rho_k (up to a constant). Every other era with n-1 > k gives rho_k' >= rho_(k+1)/6 - const, by the matrices. Between
   two such refreshes only end passes and eras with j <= n-k-3 occur, and since c is divided by 4 at each end pass but has to stay
   in its coset, a finite search over (n, c) bounds the end passes: 13, 7, 4, 1 for k = 1, 2, 3, 4 with n <= 6.
5. **Result.** The offsets (lower bounds for the a_i, i < n-1) stay >= -8.2 for n <= 6. So while the list has at most six
   blocks, R(n-1) >= W/2^36.9 - const, with W the total. All sizes below 2^120 are covered directly, so a halt needs a list of **seven
   or more blocks** at some size above 2^120.

`python3 py/blocks.py` checks 2 to 5 (1 s). With seven blocks allowed the chains are still finite but its offsets are not
bounded, so nothing is claimed there. This is a computer-checked argument on paper, not a Lean proof.

**The sizes covered.** `c/classes.cpp K` follows every [2B + D, B], D in [-5, 21], W = 0 mod 4, B < 2^K, to the next two-block
list by residue classes of B. K = 120 (30 s, 4 cores): all return, D again in [-5, 21], at most 171 eras, at most five blocks. Only D = 0, 8,
16 branch. Tapes with B < 2^25 that lose a block are skipped there (B <= 6 only) and belong to the start of the run, which is run directly.

**The same in Lean.** `lean/EraRun.lean` proves that one era is a run of the machine (`era_sound`, kernel; before, this rested on
DeepMind's proof in their repository) and that it takes at least (m0/2 - 1)^2 steps, with m0 the first block. `lean/EraClasses.lean`
has a program that follows whole classes a + b u of two-block tapes, as `c/classes.cpp` does, and proves it right (`check_sound`).
`climb` adds up the trips: each makes the tape at most 1000 cells longer and pays at least (y - 4)^2 steps, y the second block, so
w^3 <= w0^3 + 40000 * steps for the size w. `lean/EraFar.lean` runs the program for all y from 1024 to 2^120:
**`no_halt_10_105`: no halt in the first 10^105 steps** (`native_decide`; ten minutes on 4 cores, in `check_far.sh`, not in
`check.sh`). The work grows about tenfold for every 20 binary digits, and the exponent of the step bound by 18.

**Self-similarity.** Let T([r, ...]) = [4, r + 3, ...]. Then next(T(R)) = T(next(R)). A list [4 + 2^s·odd, ...] follows such a copy for s
eras, and the copies met are T of the run itself, extended backwards: [4, 2] = T([-1]), [-1] -> [3, -1] -> [5, 1] -> [8, 2]. So the
number of blocks at size W is one more than at sizes of about 4 log2 W, plus what comes after the descent. Six blocks need a descent of some
hundreds of eras; `py/deep.py` builds such tapes (250 to 1,400 eras): most reach six blocks, none seven, W / last at most about 70.

**What is missing.** A bound on the number of blocks (the copy T suggests an induction on the size, but after a descent the
list has a new first block and is no longer a copy), or a bound for the last block that works for every n.

**Can the tape reach seven blocks?** (follow-up, 27 December.) Not ruled out. What was found:

- `py/states.py m` follows trips symbolically, one representative per class mod 2^m. It closes: 512 states for m = 5, 2,020 for m = 7,
  31,418 for m = 11, doubling with each digit. Four and five blocks come within 4 free digits of the starting size, six only after 258,
  seven not at all. One representative per class is not a proof.
- After a descent the new list again follows a small copy: its total is a small integer (four times the number of eras in
  the trip so far, plus a constant) modulo a power of two that grows with the digits used. If the copy has two blocks it is one of the
  two-block tapes above. If it has three or more, its inner blocks are fractions rather than small integers, and
  nothing proved here limits them. This is the step where an induction on the size breaks.
- The number of classes of starting tapes still open at 2^K grows like 2^(K/6), so checking classes cannot reach the sizes (about 2^260)
  where six blocks first appear.
