# 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD

bbchallenge id 25899. One of the six-state holdouts whose halting from blank tape is open (group G07).
Family: **marker crawling through blocks of 2s, with signal events that rebuild the tape**. Decision: **open**.

In one sentence: a marker crawls through a growing block of 2s and eats the markers in front of it; each time it turns
into a signal 1, one long excursion rebuilds the block and part of the tail, and that excursion ends in a rebuilt
tape, in a full reset `4 2^N`, or in a halt, the last two only when the block and the tail fit exactly
(`2^(4b+3) 1 2^b 1` resets, `2^173 1 2^42 1` halts; the machine itself passed `2^171 1 2^42 1` at step 219,107).
An exact accelerated run finds no halt in 10^300 steps.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | 1LF |
| C | --- | 1LD |
| D | 1LE | 0RA |
| E | 1RE | 1LB |
| F | 1RD | 0LD |


## What it does

Read the tape as runs of 1s separated by single 0s and write each run as its length: the tape becomes a list of
digits, almost all 2 (`110`), with a few markers 1, 3, 4, 6, 7, 10. The head sweeps across the whole list and back;
each round trip adds one digit at the left end (the left end grows like the square root of the step count, the
right end has not moved since about 10^7 steps).

**The marker.** A 3 inside a block of 2s moves one digit right every two sweeps, through the intermediate form 6
(the cells `111 0 11` become `111111` and then `11 0 111`):

    3 2  ->  6  ->  2 3

With the head at the left end in state D (`Mk a b R = 0^inf D> 0 0 (110)^a 1110 (110)^b R`):

    Mk a (b+1) R  ->  Mk (a+3) b R    in 24a+70 steps          (lean/Rules.lean `marker`, lean/Phase.lean `marker'`)

and `markers` in Phase.lean iterates it: Mk a (b+j) R reaches Mk (a+3j) b R. The block in front of the marker
loses one digit, the block behind it gains three (one from the marker, two grown at the left end).

**Collisions and signals.** Every local change between two consecutive visits of the left end, collected over the
first 3·10^8 steps (`py/rules.py` proves the marker; the table comes from comparing consecutive tapes):

| before | after | | before | after |
|---|---|---|---|---|
| `3 2` | `6` | | `3 3` | `7` |
| `6` | `2 3` | | `7` | `2 4` |
| `6 3` | `2 3 3` | | `4` | `2 1` |
| `3 6` | `10` | | `10` | `2 7` |
| `3 1` | `5` | | `5` | `2 2` |

(each rule keeps the number of cells: `3 3` = `111 0 111` = 7 cells = `7`). So when a marker reaches the next one,
they merge and decay into a 1: `6 3 -> 2 3 3 -> 2 2 7 -> 2 2 2 4 -> 2 2 2 2 1`. A 1 is a fast signal: in one
sweep it crosses a whole block of 2s and turns into a 6 (a new marker) at the far end. Rarely, the head stays in
one of the other phases for a whole sweep and a long block at the left end is rebuilt at once; these *epochs* start
from `0^inf D> 0 1111 0 (110)^N ...` with N = 2, 8, 214, 1220, 2528, 7645 (steps 59, 4111, 331,768, 13,012,071,
92,514,139, 480,853,980), and the list of blocks and markers on the right is reorganized at each.

## Fourth pass: signal events, and an exact run to 10^300 steps

**The tape at left-end visits.** At each new leftmost cell reached in state D (`c/dv.c`) the tape, in run lengths, is

    2^n  M  TAIL          TAIL = 2^b1 m1 2^b2 m2 ... 1

and only the first marker M moves (3 -> 6 -> 2 3, one digit right per two visits, n grows by 3 per two visits); the
markers of the tail stand still. When M reaches the next marker they merge and decay (`3 3 -> 7 -> 2 4 -> 2 2 1`)
into a **signal** 1 at the end of the block. Then the head does not come back to the left end for a long time: one
*signal event* rebuilds the block and the left part of the tail. All signal events to 4*10^10 steps:

| step | before | after (next visit) |
|---|---|---|
| 7,931 | `2^30 1 2^11 3 2 1` | `2^39 6 2^2 3 2 1` |
| 17,074 | `2^52 1 2 1` | `2^4 6 2^28 3 2^14 6 2^8 3 2 1` |
| 68,143 | `2^95 1 2^14 6 2^8 3 2 1` | `2^39 6 2^41 6 2^42 1` |
| 219,107 | `2^171 1 2^42 1` | `4 2^214` (**full reset**, step 331,768) |
| 8,958,378 | `2^1221 1 2^59 3 2 3 2^24 3 2^14 6 2^8 3 2 1` | `4 2^1220 6 2^32 6 2^52 1 2^14 6 2^8 3 2 1` |
| 66,841,200 | `2^3668 1 2^32 6 2^52 1 2^14 6 2^8 3 2 1` | `4 2^2528 3 2^366 6 2^152 3 2^436 3 2^30 6 2^116 3 2^18 6 2^66 3 2^34 6 2^42 1` |
| 323,002,199 | `2^7590 1 2^366 6 2^152 3 2^436 3 ...` | `4 2^7645 6^2 2^653 3 2^244 3 2^30 6 ...` |
| 2,586,455,459 | `2^22943 1 6 2^653 3 2^244 3 2^30 ...` | `4 2^11138 3 2^8019 6 2^3429 3 2^843 6 2^349 3 2^201 6 2^49 6 2^40 3 2^34 6 2^42 1` |

Inside an event (`c/turns.c` prints the tape at the head's turning points) a wall `3` retreats through the block two
digits per round trip while the part behind it is rewritten, several passes in a row; the block is cut into pieces
whose sizes depend on n and on the tail. The event is not an affine function of the counts.

**A signal event can halt.** Started from tapes of the same form (`c/syn.c`, the plain machine from a run list):

- `2^173 1 2^42 1` **halts** after 299,509 steps (head at the blank left end in state B). The machine itself was at
  `2^171 1 2^42 1` at step 219,107, and that tape resets to `4 2^214`.
- Single-block tails `2^n 1 2^b 1`, n = 40..59, b = 0..24 (500 tapes): almost all are rebuilt; **`n = 4b+3` gives the full
  reset `4 2^(5b+4)`** (also checked for 13 values of n up to 399); a halt for (n, b) = (40, 8), (45, 10), (48, 11),
  (49, 1), (53, 12), (56, 3), (56, 13), and for n = 8j+5, b = 2j at n = 173, 181, 221, 261, 301 but not at 61, 101,
  141, 341, 381.
- The reset tapes themselves: `4 2^N` halts for N = 5 (after 524,398 steps) and N = 8 (8,684 steps); N = 2 is the
  machine's own tape at step 59 and leads to `4 2^214`.
- With the tails of the other real events and n changed by -8..8, no halt.

So a halt, like a full reset, needs the block and the tail to fit exactly: the excursion must use up the block and the
tail at the same moment. The run from blank tape hit the reset line once (n = 171 = 4*42+3).

**Exact accelerated run.** `c/msim.c` / `py/msim.py`: the tape in blocks of 3 cells on a fixed grid, run-length coded;
the head crosses a run of equal blocks at once when it leaves a block on the far side in the same state with the
same block behind it; on top of that, linear cycle jumps at the head's turning points, with the condition under which
they are exact stated in the file (every count that moves stays above the number of macro steps of a cycle). The C
version agrees with the plain machine (state, head, tape hash) at 12,569, 1,000,612, 300,013,355 and 2,000,125,467
steps, with and without jumps at 10^13 and 3*10^15 steps, and with the Python version (unbounded integers) at 10^18
and 10^36 steps: step count, macro steps and tape (`py/msim.py check`). Result: **no halt in 10^300 steps**
(`py/msim.py run 300`, 26 minutes, 108 million macro steps and 521,000 jumps); the tape then has about 800 runs of blocks.

**Heuristic.** n grows by a factor of about 3 per event and the events are about a decade of steps apart. A halt
needs an exact fit between numbers of that size, so if the fits behave like chance its probability per event falls
like 1/n and the sum over all events converges: the machine probably never halts, but nothing here proves it.
The fit is between n and the first block of the tail only: of the 3,072 tapes `2^n 1 2^b1 m 2^b2 1` with n = 40..71,
b1 = 1..12, m = 3 or 6 and b2 = 4, 9, 20, 41, 41 halt, 36 of them with b1 within 1 of n/4 - 2 (for example
n = 48, b1 = 10, m = 6 with every even b2), whatever the length of the second block. In the real events the first
block of the tail was 11, 1, 14, 42, 59, 32, 366, 0 for n = 30, 52, 95, 171, 1221, 3668, 7590, 22943: it hit the line
once, at n = 171, on its reset side. (The tail itself keeps growing: the smallest number of runs of blocks on the tape
within each decade of steps is 3 or 4 up to 10^7 steps, 17 at 10^9, 33 at 10^15, about 100 at 10^36 and about 220
at 10^90.)

**Signal tapes of the accelerated run.** `py/signals.py` reads the tape each time the head is at the left end in
the exact accelerated run and prints every tape of the form `2^n 1 2^b1 m ...` with n, b1 and the distance
n - (4 b1 + 3) from the reset line: 224 signal tapes in 10^100 steps (about two per decade of steps; one excursion
can make several). The first block of the tail is not small against n: b1/n ranges from 0 to 8 and lies above
1/4 for 57 of the 224 tapes and below for 167, so no inequality keeps the run off the line; only the exact values do. After the
reset at step 219,107 (read as n = 170, b1 = 42) the closest approaches were |n - (4 b1 + 3)| / n = 0.027 near
10^22 steps (n = 51,939,665,580, b1 = 13,337,544,002) and 0.049 near 10^66 steps: no near fit, as chance would give
for numbers of 10 to 50 digits. This is evidence for the heuristic above, not a proof; no invariant that excludes a
fit was found.

## Where it could halt

The machine halts only on C reading 0, and C is entered only from B reading 0 (B writes 1 and moves left). So a
halt needs B to read a 0 with another 0 on its left. Inside the digit list every 0 is single, so this can only
happen at the left end of the tape: the head arriving at the blank left end in state B (the CTL search of
`bbtools.ctl` with K = 6 confirms that its halting configurations have blank tape on the left). In the run the
head always arrives at the left end in state D, E or F, so a halt needs an unusual epoch event.

Tape samples (runs of 1s separated by single 0s, left to right; `a^k` is k runs of length a; a long middle is cut with `...`):

- step 10,000,000: `1 2^584 3 2^365 4 2^123 6 2^178 6 2^52 1 2^14 6 2^8 3 2 1`
- step 100,000,000: `1 2^1095 4 2^270 6 2^2072 3 2^366 6 2^152 3 2^436 3 2^30 6 2^116 3 2^18 6 2^66 3 2^34 6 2^42 1`
- step 1,000,000,000: `1 2^10415 4 2^975 3 2^3848 6^2 2^653 3 2^244 3 2^30 6 2^116 3 2^18 6 2^66 3 2^34 6 2^42 1`

## Status

Open. Proved in Lean: the halting configurations, no halt in 10^7 steps (`lean/Blank.lean`), the marker rule and its
iteration (`lean/Rules.lean`, generated by `py/rules.py` with `bbtools.symtm`; `lean/Phase.lean`). Found by
simulation (not proved): the collision and decay rules in the table, the epoch starts. What decides the
epoch events is now known exactly: see "The excursions, exactly".

- **Kernel:** `step_none_iff`, `blank_runs_kernel` (`lean/Blank.lean`), `marker`, `marker'`, `markers`.
- **Trusted computation:** no halt in 10^300 steps (`py/msim.py`, exact macro run with linear cycle jumps,
  validated as above); the table of signal events; the halting and reset tapes of the fourth pass.
- **Heuristic:** a halt needs an exact fit whose probability falls geometrically from event to event.
- **Open:** whether it halts. A proof of non-halting needs the signal event as a map on (n, tail) and an invariant
  that keeps the run off the halting fits.

### Next steps

- (Done, 27 December 2026: a signal event as operations on blocks, with the reset line and four halting lines for every size.)
- Find the rule for the epochs: the tape just before each epoch start as a function of the previous one (the
  block sizes N = 214, 1220, 2528, 7645 suggest sums of block lengths), then the map between epochs.
- Prove the collision rules with symtm as rules between visits of the left end, and a CTL certificate restricted
  to the digit language (digits 1-7, 10 separated by single 0s).

## One table, two starts (25 December 2026)

Started in state D (not A), the table of [`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`](../1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/README.md) follows this machine's run in the mirror, except for a few extra steps where the tables differ. This is proved in Lean (kernel, `../two-starts/lean/Marker.lean`).

So rules proved for one run can be reused for the other. The two starts differ, and the runs did not meet in 5·10^8 steps, so this does not
tie the two halting questions. All pairs of this kind: [`two-starts`](../two-starts/README.md).

## The excursions, exactly (27 December 2026)

**What is new.** An excursion is no longer a black box. It is a short list of operations on whole blocks, proved in Lean for blocks of every size; from them follow one
excursion that resets the tape and four that halt, for every size, and a proved run (now 10^4000 steps, see the next section). The machine stays **open**.

**The map** (`lean/StackMap.lean`, kernel). Write each half of the tape as the list of its digits, each less by 1, nearest first: the digit 2 (`110`) is the number 1, the signal is
the number 0, the marker 3 is the number 2. Twenty-two rules of at most 13 steps, on two such lists, are the whole machine. `halts_iff_map`: the machine halts from blank tape iff the
orbit of the map stops. `halts_iff_end`: it halts iff the head, on its way to the growing side, meets a lone 1 with nothing after it. The map is the same, rule for rule, as that of
[`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`](../1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/README.md) (first proved by DeepMind for that table); only the step counts of five rules and the first tape differ.

**The operations** (`lean/Excursion.lean`, kernel; each for all sizes and all tapes around). At a turn, let the head have a digits 2 beside it, then a wall, and n digits 2 on the other side.

| wall | what happens |
|---|---|
| a marker 3 in front of k digits 2 | each of these digits costs 4 of the n and gives 5: a grows by 5k, n falls by 4k (`eat`) |
| a marker 3 in front of a digit c | the wall takes it in: c + 4, a + 2, n − 2 (`eat2`) |
| a digit of 4 or more | loses 3: a + 3, n − 2 (`eat3`) |
| a 1 | the wall is used up: a − 1 becomes the new n, and a new marker 3 stands in front of the rest (`reflect`) |
| the marker with nothing on the other side | each digit gives 3 (`walk`; this is the marker rule above) |

So a passage multiplies by 5/4, the way of the marker by 3, and an excursion is several passages in a row, one for each marker it runs into. This is why its result was not a
linear function of the counts.

**Excursions of every size.** The tape is a list of digits as above, the head in state F on the blank cell left of it.

| tape | result | Lean |
|---|---|---|
| `2^(4b+3) 1 2^b 1` | full reset to `2^(5b+5)`, for every b | `carry_reset` |
| `2^(4x+8) 1 2^x 3 2^y ...`, x even, 4y > 5x + 7 | halts | `mark3_even` |
| `2^(4x+7) 1 2^x 3 2^y ...`, x odd, 4y > 5x + 8 | halts | `mark3_odd` |
| `2^(4x+9) 1 2^x 6 2^y ...`, x even, 4y > 5x + 11 | halts | `mark6_even` |
| `2^(4x+10) 1 2^x 6 2^y ...`, x odd, 4y > 5x + 10 | halts | `mark6_odd` |

The first line was known from 38 sizes, the others from the table of halting tails computed for the other machine. For x = 6 to 11 and y = 80 these are the only
n below 4x + 40 that halt before the head is back at the left end (`py/excursions.py law`).

**A long run** (`lean/LongRun.lean`). A simulator that uses `eat` and `walk` on whole blocks, proved for every start (`go_run`). No halt in 10^9 steps by the kernel alone (`short_run`),
in 10^100 steps with `native_decide` (`medium_run`, in `check.sh`), and in 10^360 steps with 15 million operations (now 10^4000, see the next section). The same simulator, compiled, went on past 10^1650 steps (300 million operations, 6 minutes; `lean/FarRun.lean`) without a halt (computed, not a Lean theorem). The step counts are lower bounds.

**What is still open.** Whether the run ever meets one of the exact sizes. The halting sizes are single values of n, next to values that do no harm, so no inequality keeps the run away from them.

    holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/lean/check.sh && holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/lean/check_big.sh
    python3 holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/py/excursions.py check
    python3 holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/py/excursions.py law

## The map on sizes, and no halt in 10^4000 steps (27 December 2026, later)

**The map** (`lean/SizeMap.lean`, kernel, for all sizes). At most turns the head has a marker 3, a block of x digits 2 and the next marker m on one side, and a block of
b digits 2 on the other. Then the whole passage up to the next such turn is one operation on the sizes. Write b = 4k + r with r = 0, 1, 2, 3.

| case | the gap x in front of the marker becomes | the other side | Lean |
|---|---|---|---|
| k < x, r = 0 | 5k digits, a new 6, x − k − 1 digits | b is used up | `stop0` |
| k < x, r = 1 | 5k + 2 digits, a new 6, x − k − 1 digits | b is used up, the next block loses 1 | `stop1` |
| k < x, r = 2 | 5k + 3 digits, a new 3, x − k − 1 digits | b is used up | `stop2` |
| k < x, r = 3 | 5k + 5 digits, a new 3, x − k − 1 digits | b is used up, the next block loses 1 | `stop3` |
| b ≥ 4x + 2m/3 + 4, m = 3, 6, 9, ... | gap and marker are gone, the next gap is in front | a new block of 5x + m + 4 digits, behind it the other b − 4x − 2m/3 − 4 | `pass` |

(In the last row the digit directly behind the new block grows by 1: a 2 becomes a 3.) So the tape is two stacks of
numbers, and each operation divides the top number of one stack by 4 and multiplies by 5. The remainder decides which marker is written. In a run of
20 million operations this map covers 95% of them; the rest are walks and turns at the two ends.

**No halt in 10^4000 steps** (`long_run`, `lean/LongBound.lean`, `native_decide` with compiled code, 110 million operations, `check_big.sh`). The bound before was 10^360. The step count is a lower
bound, taken from the walks alone. The work grows like the square of the number of digits: the tape has about as many markers as its length has binary digits, and an excursion visits a good part of them.

**How close it comes.** In the four halting kinds above, the block on the growing side is the last one there and b − 4x is 6, 7, 8 or 9. In a run of 20 million
operations (`py/sizes.py run 40`, blocks of up to 2^2966 digits) the last block was in use 9,904 times, and 5,769 times it was long enough for the gap (b ≥ 4x). The smallest values of
b − 4x were 3, 10, 39, 48, 176, 537, 622 and 985, all with gaps x below 100. This supports the guess that the machine never halts, and proves nothing.

    holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/lean/check.sh && holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/lean/check_big.sh
    python3 holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/py/sizes.py check        # 30 s
    python3 holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/py/sizes.py run 40

## Pages

- [`pages/holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/explainer.html`](../../pages/holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/explainer.html)
- [`pages/holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/proof-status.html`](../../pages/holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/lean/check.sh
cd holdouts/1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD
python3 py/msim.py check                 # macro simulator against the plain machine, jumps against no jumps, C against Python (40 s)
python3 py/msim.py run 100               # no halt in 10^100 steps (2 min); run 300 takes 26 min
python3 py/signals.py 40                 # the signal tapes of that run to 10^40 steps, n against 4 b1 + 3 (5 s; 100 takes 1 min)
gcc -O2 -o /tmp/dv c/dv.c && gcc -O2 -o /tmp/syn c/syn.c && gcc -O2 -o /tmp/turns c/turns.c
/tmp/dv 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD 1e9 D | grep -A1 ' 2^[0-9]* 1 '      # the signal events
echo "0^2 2^173 1 2^42 1" | /tmp/syn 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD 1e9 f D   # HALT 299509
echo "0^2 2^171 1 2^42 1" | /tmp/syn 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD 1e9 f D   # 112661 0 4 2^214
/tmp/turns 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD 31500 16445 6                       # inside the event at step 17,074
```

## Accelerated run

Trusted computation: `python3 tools/py/bbtools/rleaccel.py 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD 6 169000000` runs 169,000,000 macro steps from blank tape without a halt, more than 9.71·10^13
machine steps (tape: 12,705,084 cells). The simulator codes the tape in runs, crosses a run in one step and jumps cycles whose
one-cycle rule it has first proved symbolically; it is tested cell for cell against direct runs
(`tools/tests/test_rleaccel.py`).

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
