# 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC

bbchallenge id 113170. Halting from blank tape is open. The run is a marker whose position doubles inside a block of pairs; the whole run is the orbit of an explicit map on short lists of block sizes (fitted and checked against the machine, not yet proved), and it halts iff that orbit meets a list `[k, k]`: Collatz-like.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 1LC | 0RA |
| C | 0RF | 0LD |
| D | 1LE | 1LA |
| E | 1RC | 0LB |
| F | --- | 1RC |

## What it does

Write `a = 10` and `b = 110`. At the moments the head, in B, extends the tape to the left, the tape is one block of
pairs cut by markers `b`:

    P[k0, k1, ..., kn] = B> 0 0 a^k0 b a^k1 b ... b a^kn 1          (blank on both sides)

Blank tape reaches `P[1, 1, 1]` at step 72 (Lean). From there on the run is the orbit of an explicit map on these
lists (fitted and checked, **not proved**; `py/map.py`). The run only meets two blocks `[k, m]` and three blocks
`[k, m, n]` with n odd:

| list | condition | next |
|---|---|---|
| `[k, m]` | m ≥ k+2 | `[2k+3, m−k−2]` (the marker doubles its distance from the left end) |
| | m = k+1 | `[1, 2k+3, 1]` |
| | m = k | `[2k+3]`, a block with no marker, **which halts** |
| | m < k, k−m odd | `[k−m, 2m+3]` |
| | m < k, k−m even | `[1, k−m−1, 2m+3]` |
| `[k, m, n]`, n odd | m ≥ k+2 | `[2k+3, m−k−2, n]` |
| | m ≤ k | `[1, 2k+n+4]` |
| | m = k+1 | `[1, 4k+n+10]` |

Example (steps 195 to 3,647): [1,7] → [5,4] → [1,11] → [5,8] → [13,1] → [1,11,5] → [5,8,5] → [13,1,5] → [1,35].

The first block k doubles (k → 2k+3: 1, 5, 13, 29, 61, ...) and eats k+2 pairs of the second block each time. When
the second block is too short for the next doubling (m < k+2) the marker runs off: what is left over, k−m, becomes
the new first block (if odd) or a second marker (if even), and the tail is rebuilt as 2m+3 pairs. With two markers
(n odd) the same overflow wipes everything into one block of 2k+n+5 pairs with a fresh marker.

**Halting.** A block with no marker, `P[N] = B> 0 0 a^N 1`, halts after 2N+7 steps, for every N (Lean,
`single_halts`): F and C walk right over the pairs and F reads the blank cell after the tape. In the map this
happens exactly from `[k, k]`: the second block is exactly as long as the first. So, by the fitted map:

    the machine halts from blank tape  iff  the orbit of [1, 1, 1] meets a two-block list [k, k].

In the orbit k is always odd, and m changes parity at every doubling, so parity does not exclude m = k; neither does
any residue of k − m modulo 3, 4, 5, 7, 8, 9, 12, 16, 24, 32 or 48 (each residue 0 occurs at the expected rate in
3·10^6 iterations). This is a Collatz-like question, a "cryptid" in the bbchallenge sense, as the community tracker says. The blocks grow
exponentially, but a hit is not as unlikely as that suggests, because the run keeps coming back to small numbers (next section).

## The levels

In DeepMind's map every round starts at some `A(2, b)`. Write `b = 2^(i+2) − 4 − i + v` with the largest i that fits. The *level* i is
about the binary logarithm of the tape, and the run passes through the levels one after another. The following is proved for all
sizes (`lean/Levels.lean`).

- **Leaps.** n doublings at once: `A(a, b)` goes to `A(2^n (a+2) − 2, r)` with r = b + n + (a+2) − 2^n (a+2).
- **Even level i.** In terms of x = 2^(i+2) − 4 − i − v, a round takes the largest power of two out of x and doubles the rest. As soon as
  a power of two above 2i + 8 divides x, the level ends in x = 0. The next level then starts with a number that depends on i alone:

      s = 2^(q+3) − i − 3,     q the smallest number with i + q + 8 ≤ 2^(q+3)          (the *normal* start of level i + 1)

- **Odd level I with start s.** If 3s ≤ I, one round leads to the next level, which ends as above. So two levels are one step on small numbers
  (`two_levels`). Otherwise s goes to 4s + 8 + I again and again while there is room (`odd_run`), and a few rounds with no simple law follow.

So although the counters at level i have about i binary digits, the run forgets nearly all of them: almost every odd level starts with its
normal number, and whether the machine ever halts is a question about each level by itself. For I between about 1.5·2^k and
2^(k+1) − 60 the normal start is short and the level is harmless. The other levels are simulated on small numbers.

A start is not the normal one when x stays just below a power of two, about one long level in seven. The run is back at normal starts soon after.

**How far this goes.**

- Lean's kernel: no halt in 2·10^70 steps (`short_run`). With compiled code: no halt in **2·10^30,000,000 steps**
  (`far_run`, level 100,000,001, 25 minutes on four cores), and 2·10^39,000 on full numbers (`long_run`, 150 s).
- A program (`c/levels.cpp`, with `py/levels_far.py`): one unbroken run from level 1,001 to level 25,769,803,877 without a halt. It has
  8,310,368,630 long levels; 474,729 did not fit the fast program and were redone exactly. The tape is then longer than 2^(2.5·10^10) cells, so
  this is more than 10^(7.7 billion) steps. The part beyond level 2,147,483,588 took about four hours on three cores (`py/levels_far.py 35` does the
  same run without restarts). The levels below 1,001 are covered by `long_run`.
- The program was compared with DeepMind's map on full numbers at all 1,449 odd levels up to 2,999 (`py/levels.py check`).

**The odds.** A halt at an even level i after T rounds needs 2^T | i + 2, and a − b = 0 at that round. Near misses (a − b < i) are rare. Summed over
them, 2^T / i is the expected number of halts, if a − b behaves like a random number below i with the right residue:

| levels | near misses | expected halts |
|---|---|---|
| 2^17 to 2^18 | 5 | 0.0040 |
| 2^19 to 2^20 | 15 | 0.0047 |
| 2^21 to 2^22 | 34 | 0.0038 |
| 2^23 to 2^24 | 71 | 0.0031 |
| 2^25 to 2^26 | 138 | 0.0020 |
| 2^27 to 2^28 | 270 | 0.0019 |
| 2^29 to 2^30 | 504 | 0.0013 |

The run has since gone about 4.5 doublings past this table, without a halt.

For even exponents there are almost none. If the numbers go on falling like this, the chance of a halt beyond the run is somewhat below one percent. An
earlier version of this page said 10^-300; that treated the counters as random numbers of their full size, which they are not. Both
are heuristics.

## Few starts halt (27 December 2026)

Every level of the run starts at some `A(2, b)`. One can start DeepMind's map there with any b and ask how many b lead to a halt.

**Lean (`few`, `lean/Few.lean`, kernel).** For every m and R: of the b with b + 6 < 2^m, fewer than **(3 (m + 2R) + 1)^(R + 1)** halt within
R + 1 rounds. A round is a row of doublings (a < b) and the move after it. From every other b the machine makes at least R steps (`runs`).
For example, of the b below 2^1,000,000 fewer than one in 10^14,000 halts within 44,000 rounds.

**Why few halt.** Take b < b' whose runs make the same kinds of moves. In every `A(a, b)` the first run has the smaller b and at least as large
an a. In every `B(a, b, c)` it has the same a, the larger b and the smaller c (`Lt`). The moves keep this. A halt needs a = b, which then
cannot hold in both runs. So at most one start belongs to each history. The counting is `count` in `tools/lean/TM/History.lean`.

**Counts** (`py/few.py`). Of the b in [2^j, 2^(j+1)) for j = 2, ..., 13, each followed until the tape is 2^20 times larger, 1, 1, 1, 2, 1, 1, 24, 1,
12, 36, 12, 3 halt. A random b of 2,000 bits gains one bit in 2,000 rounds, with about 1,750 doublings a round. So for large b the bound
speaks about the first part of the first level. The real run starts nearly every odd level from a special small number, and the theorem does not
say whether that is one of the rare ones. The machine stays open.

## What is proved (Lean, kernel; `lean/check.sh` prints ALL CHECKED)

- `lean/Halt.lean`: `blank_to_P` (blank tape reaches `P[1, 1, 1]` in 72 steps) and `single_halts` (`P[N]` halts for
  every N).
- `lean/Rules.lean` (from `py/rules.py`): the sweeps `d_run`, `a_run`, `b_run`, `a_left`.
- `lean/Blank.lean` (generated): the halting configurations, no halt in 10^4 / 10^7 steps.
- `lean/DMMap.lean`: **`deepmind_halts_iff`, the machine halts iff the orbit of DeepMind's map stops** (it used to be
  a cited axiom). The map (google-deepmind/cryptids) is on `A(a, b) = 0^∞ C> 0 (10)^a 110 (10)^b 0^∞` and
  `B(a, b, c) = 0^∞ C> 0 (10)^a 110 (10)^b 110 (1010)^c 0^∞`: A(a, b) halts iff a = b, otherwise it goes to A or B
  with doubled counters. Proof: `min(a, b)` rounds by induction (`rounds`, each round moves a `10` from both
  counters, two into the middle), the B cases with a second loop (`zloops`), and 18 rules from `py/dmrules.py`
  (`lean/DMRules.lean`, symbolic runs). Axioms: propext, Classical.choice, Quot.sound.

- `lean/Levels.lean`: the leaps and the laws of the levels, as above.
- `lean/LongRun.lean`: a run that uses them, each jump checked against the theorems, and `short_run`: no halt in 2·10^70 steps.
- `lean/LongBound.lean`: `long_run`, no halt in 2·10^39,000 steps (`native_decide`; not part of `check.sh`, use `lean/check_long.sh`).
- **No halt in the first 2·10^229 steps by Lean's kernel alone (27 December 2026).** The kernel runs 16,385 jumps along the map (`kadv` is `advance` written for the kernel). About 1 minute, 2 GB. (`long_run`, `lean/LongKernel.lean`)
- `lean/ShortDef.lean`, `lean/Short.lean`: **a level on short numbers.** A program that takes a level i from 2,000 on and its start to the
  next odd level and its start, and the proof that whatever it answers is right (`level_to`). A number N is kept as K·N = y·2^E + r with
  E = i − 30 (or i − 62, i − 200, i − 800 when that is not enough) and small K, y, r. During a round T = a + b stays about the same and a is doubled again and
  again modulo T; when the large part y of a comes back, the same steps repeat until the small part has grown to the size of 2^E. They are
  done at once by a closed form (`jump_sound`). About 0.1 ms for a long level, and no answer was missing in the run below.
- `lean/LevelRun.lean`, `lean/Far/`: `reaches`, the run from the blank tape comes to level 100,000,001 with the start 34,217,725, and `far_run`, no halt in
  2·10^30,000,000 steps (`native_decide` with compiled code, eight parts; not part of `check.sh`, use `lean/check_far.sh`).
- `even_exit` now also has the levels i = 2^m − m − 4 (m even), where the last round meets a = b in a state B, which does not halt. The start
  of the next level is given by the same formula. In the run to level 100,000,001 this happens a few times, for instance at level 2^26 − 30.

## Checked, not proved

- `py/map.py table`: the formulas against a direct run of the machine from `P[k, m]` and `P[k, m, n]`, k < 9,
  m < 13, n < 8 (1,053 lists, including n even, where the formulas are different and are in `py/map.py`); `P[N]`
  halts for N < 40.
- `py/map.py check 4e7`: from blank tape the machine follows the map at all 214 marker configurations up to step
  36,965,083 (`[1021, 819]`).
- `py/dmorbit.py 3e9`: DeepMind's proved map `DM.next` (transcribed case for case) from A(2, 0): no A(a, a) in
  3·10^9 iterations (18 minutes); the counters end at 1,357 and 2,198 bits. By `deepmind_halts_iff` that is no halt
  in the first 3·10^9 map steps.
- `py/map.py far 3e8`: no list `[k, k]` in 3·10^8 iterations of the map from `[1, 1, 1]` (exact integers, about 3 minutes); the blocks
  are then numbers of about 1,000 bits.

## Open

- Halting: whether the orbit of `[1, 1, 1]` ever meets `[k, k]`.
- The block-list map above is still not a theorem, but DeepMind's map is (`lean/DMMap.lean`), so halting is now
  exactly a question about the orbit of that map: does it reach some A(a, a)?
- "Level I halts" is now a proved computation on short numbers (`lean/ShortDef.lean`), for normal starts a condition on the number I alone.
  Next step: a reason why it never holds. In the run a halt at an odd level never came close.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/lean/check.sh
python3 holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py/map.py table
python3 holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py/map.py check 4e7
python3 holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py/map.py far 3e8
holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/lean/check_long.sh                                  # 150 s
holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/lean/check_far.sh                                   # 25 minutes, 4 cores
python3 holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py/levels.py check                          # 16 s
python3 holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py/levels_far.py 23                         # 10 s; 31 for the long run: 15 minutes, 4 cores
./tokrun 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC 1000000000 a=10,b=110 L     # the tape at left extensions
python3 holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/py/rules.py > lean/Rules.lean
```

## Pages

- [`pages/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/explainer.html`](../../pages/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/explainer.html)
- [`pages/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/proof-status.html`](../../pages/holdouts/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC/proof-status.html)
