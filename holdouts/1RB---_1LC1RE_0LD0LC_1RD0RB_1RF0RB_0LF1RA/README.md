# 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA

bbchallenge id 132322. One of the six-state holdouts whose halting from blank tape is open (group G11, family *separator counter*). It is a sibling of `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`: same event rule and halting pattern, different overflows. **Halting is
reduced in Lean to one equation on an explicit integer map** (section "The overflow rule, and exactly when it halts").

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1LC | 1RE |
| C | 0LD | 0LC |
| D | 1RD | 0RB |
| E | 1RF | 0RB |
| F | 0LF | 1RA |

## What it does

**Events.** An event is E on blank at the right end; the tape is `1^x1 0 ... 0 1^N E>0`. The last block is a
binary counter with 3-cell digits; the left blocks are a bit string read from the separators (after the first
two 1s, cells in pairs (separator, 1); a separator 1 is a set bit; the first is the top bit). Each event adds
2^j, j = (N+2)/3, and N grows by 3, unless the addition carries out of the top bit. Checked on all 47 such events
of a 4e11-step run and on every string of at most 6 bits run directly (`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/bitmodel.py`, state E).

**The event rule is proved (Lean, kernel).** With the states renamed (B, C, D, E, F of `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` are
E, F, B, C, D here) the two tables agree except there C0 = 1RD, here F0 = 0LF. In the counting phase that
transition is used only on a counter digit: `E> 0 0 x` is E0 1RF, F0 0LF, F1 1RA, A0 1RB, then B on x, the same
effect as there in 5 steps instead of 3. So `lean/Count.lean` is that machine's proof with the states renamed and
two step counts changed: `count`, `iter`, `event_rule` (P(d, b1 :: lo ++ h) reaches P(d+1, b1 :: lo ++ inc h)
when lo has d bits and h has a 0), `event_to_P`, `blank_to_P` (P(0, bits `1100111` lowest first) at step 311).
See that machine's README for the configurations P. Consequence (of `blank_to_P` and `event_rule`; the deduction is not itself a Lean theorem): **the machine can only halt at an overflow.**

**Exact accelerated run.** `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/accel.py` follows the run from one P configuration to
the next with the proved rules (jumps whose endpoints are proved; the step counts are checked, not proved: the steps of a count are 32 + 8t + 8r for carry lengths t, r, summed in closed form;
this matches a direct run on every phase to 3·10^6 steps) and simulates only the overflows (`c/transient.c` there).
It reproduces the direct run's overflows (P at steps 1,308 and 1,491,493) and finds the third: at step
1,649,096,662,853 the 36-bit string `100000000000011011011000011010110001` (P form, d = 34) overflows; 1,347,301
steps later the run is at P(28, `00000000000000000000000000000011100111110110110`), step 1,649,098,010,154, without a
halt. The fourth overflow is near d = 46, about 10^15 steps.

**Overflows.** The 4e11-step run has 3 (steps 176, 1,173, 1,491,439). After them N is 1 or 7, sometimes with a
block of four 1s for one event; the last leaves 36 bits `000000000000011011011000011010110111` with j = 3. The
formula is in the section "The overflow rule" below (the overflow map of `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` does not apply). All 240 overflowing phases
P(d, bs) with at most 6 bits, run directly (`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/overflows.py`): the next P has d = 0 in 219
cases (1 to 3 otherwise) and a string 4 to 17 bits longer (mostly 5 to 12), depending on more than the low bits of
R; the only 5 that halt are P(M-2, `10...01`), the phases ending in the all-ones pattern below.

**Halting.** By direct simulation of all strings of at most 6 bits, it halts only for the all-ones string with
j = M: `1^(2M+2) 0 1^(3M-2) E>0`, proved to halt in Lean for M = 4, 5, 6 (746, 1,514, 3,050 steps). The bits below
j never change inside a phase; at the last event of the run (step 206,159,921,357, j = 33) those 33 bits contain
0s, so the current phase cannot halt. It overflows near step 1.6e12.

## The overflow rule, and exactly when it halts (25 December 2026)

**Result (Lean, kernel, `halts_iff` in `lean/Phase.lean`): the machine halts from blank tape if and only if the orbit of an
explicit map on three numbers, started at (M, Y, C) = (7, 103, 1), ever meets `Y = 2 C + 1`.** Whether it does is open.

**The three numbers.** The head stands in state E between a string of `M` bits with value `Y` and a counter with value `C`
(in the notation above, `P(d, bs)` has `C = 2^d`). A count adds 2 to `Y` and 1 to `C`. So `H = C + 2^(M-1) - floor(Y/2)` stays the
same during the counts, and it is the counter's value when the string overflows. Everything that follows depends only on `M`,
on `H` and on whether `Y` is odd.

**The rule.** The string is reset (to `0^M`, or to `1 0^M` when `Y` is even) and the head comes back one cell (*K*, `Y` odd) or two cells
(*J*, `Y` even) out of step with the counter. It then eats `H` from the lowest digit:

- K reads `0^z 1`. The `z + 1` digits become new low bits of the string (`0^(3z/2) 1` for even `z`, `1 0^((3z-1)/2) 1` for odd `z`). Next state: J for even `z`, K for odd `z`.
- J reads `0^z 1` and one more digit `d`. With `d = 0` the digits become low bits in the same way, for `l = z + 1`. With `d = 1` the new
  low bits are `1^(3l/2) 0` (`l` even) or `0^((3l-1)/2) 1` (`l` odd; then the rest of the counter also goes up by 1 and the next state is K).
- Between two pieces the machine counts on, so the upper part of the string also grows: by `2 (2^z - 1)` in K, by `6 * 2^z - 2` in J.
- For odd `z` and either digit, J is in step with the counter again and the overflow is over. What is left of `H` is the new `C`.

The change against `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` is one transition: after E, F the head reads a 0 in state A and goes on in B here, but in
that machine's counting state there. So the 1 of a J state is not crossed but turned at, and the next digit counts too.

**Halting.** There is always room in the string for these counts, except when `H = 2^(M-1)`, that is `floor(Y/2) = C`. Then the string
overflows a second time. For `Y = 2 C + 1` the head next meets `0 1 1` and halts (`halts_of_eq`). For `Y = 2 C` it meets `1 1` and goes on (`even_reach`).

**Checks.** `py/phasemap.py machine 6`: all 2,720 configurations with 3 to 6 bits and `C < 2^(M-1)`, run on the machine itself, agree with the map, and
the 60 that halt are those with `Y = 2 C + 1`. The orbit reproduces the known overflows: (36, .., 3) has the 36 bits and (47, .., 268407417) the 47 bits
found by the exact run below.

**The orbit so far.** `c/phasefast.cpp` keeps the counter as one long bit array (it agrees with `py/phasemap.py` at every 100th of the
first 1,500 overflows; Lean evaluates the first 200). In 30,000,000 overflows (20 s, 3.2 GB) no halt; the string then has 10,723,435,547 bits, which takes about 10^(3.2*10^9)
steps. A halt needs the lowest 1 of `H` at the place `M - 1`; from the 21st overflow on it never came higher than 3.1% of the string. So a halt is
very unlikely, but this is a count, not a proof.

**The counter is a queue.** Say an overflow eats the `e` lowest digits of `H`. The next `H` is the rest of the digits, minus the small number
`floor(Y/2)` (about `3e/2` digits), plus one new digit 1 at the top. So digits are eaten at the low end and written at the high end, and an
overflow looks at nothing in between. In overflows 1 to 2,999 `e` is always odd and `M` grows by `(3e + 1)/2`: the top gets `(5e - 1)/2` zeros and a 1
(measured, not proved for all sizes). `H` has few ones, about 1,900 among 250,000 digits at overflow 3,000. A halt needs one overflow to eat the whole
queue. That is why `lean/QueueRun.lean` can run the map in nearly constant time per overflow: `loc` is one overflow on a window of low digits,
`loc_sound` proves that it agrees with `phase` whatever stands above the window, and `tools/lean/TM/BlockQueue.lean` (shared with
`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`) feeds the window and takes the new gaps. When a
window might be all of `H = 2^(M-1)`, `loc` refuses, so a run that comes back has met no halt.

The queue does not decide the question. How much an overflow eats depends on the gaps written long before. At overflow 40 the rest of the queue
was even smaller than `floor(Y/2)`, so that the subtraction reached the new top digit; from overflow 42 to 30,000,000 this did not happen again
(`loc` would have refused), but no rule was found that forbids it.

**What is left.** To show `Y != 2 C + 1` at every overflow. The digits read from `H` are written into the string in reverse order, and `H` is
the difference of the two, so no invariant on a fixed number of low digits is in sight (not searched for here; the search for
`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` found none).

## Status

- Lean (kernel): `Blank.lean`, `Rules.lean` (erase, fill, walk, pairs, shift), `Shapes.lean` (allones_4/5/6 halt),
  `Count.lean` (the event rule for every size, from which, with `blank_to_P`, halting only at an overflow follows).
- Trusted: no halt in 4e11 steps (`tmrun ... at E R`); the exact accelerated run to step 1.649·10^12 (third overflow).
- Lean (kernel): `Bits.lean`, `Overflow.lean` (every rule at an overflow), `Phase.lean` (the map, `phase_ok`, **`halts_iff`**), `OrbitCheck.lean`
  (the orbit evaluated; axioms propext, Classical.choice, Quot.sound).
- Lean (kernel, 27 December 2026): `Steps.lean`. Each count before an overflow changes the configuration, so it takes a step
  (`count_ge`), and the run is defined for 2^(M-1) - 1 - Y/2 steps once the orbit reaches (M, Y, C) (`runs_of_orbit`).
  With 2,000 overflows (M = 170,625): no halt in the first 2^170000 steps (`no_halt_kernel`, in `check.sh`, 20 s).
- Lean (compiled code, `native_decide`, 27 December 2026): `FarRun.lean`, `check_far.sh`. **No halt in the first 2^10,723,000,000 steps**: 30,000,000
  overflows (M = 10,723,435,547), run with the queue below (17 minutes). The kernel alone checks 3,000 overflows, 2^250,000 steps
  (`no_halt_queue`, `QueueRun.lean`, in `check.sh`).
- Trusted: the same 30,000,000 overflows with `c/phasefast.cpp`, which ends at the same M.
- Open: whether the orbit ever meets `Y = 2 C + 1`.

## Scripts

- `py/phasemap.py machine 6 | orbit K`: the map of `lean/Phase.lean`, against the machine, and iterated.
- `c/phasefast.cpp` (`g++ -O2 -o phasefast c/phasefast.cpp && ./phasefast 30000000`): the map iterated fast, 20 s, 3.2 GB; `./phasefast 1500 100` prints remainders to compare.
- `py/leanspec.json`: rules and halting shapes written to `lean/` by `python3 holdouts/1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/leanfiles.py M NS py/leanspec.json lean/`.
- `python3 holdouts/1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/accel.py 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA E 3 --c=PATH` (PATH: `gcc -O2 -o PATH holdouts/1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/c/transient.c`): the exact run to the third overflow, in a second.
- `python3 holdouts/1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/pchain.py 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA E 3e6`: P configurations of a direct run, checked against `event_rule`.
- Event rule (old check): `python3 holdouts/1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/py/bitmodel.py exhaust 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA E 6`, and `events 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA E LOG` on a `tmrun 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA 400000000000 at E R 400` log.

## Pages

- [`pages/holdouts/1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/explainer.html`](../../pages/holdouts/1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/explainer.html)
- [`pages/holdouts/1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/proof-status.html`](../../pages/holdouts/1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/lean/check.sh
```

## chain2x run (10 December 2026)

The split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on the machine as written from blank tape, reaches 1.05·10^219 steps without a halt (110-minute run; the longest earlier run reached 1.65·10^12 steps (direct run to the third overflow)). Its event tapes equal plain C simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.
