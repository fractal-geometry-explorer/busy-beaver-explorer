# 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---

bbchallenge id 52729, group G08 (two-sided square-root growth). Whether it halts from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 0LC | 0RF |
| C | 1LD | 1LC |
| D | 1RA | 0RD |
| E | 0LA | 1LA |
| F | 1RD | --- |

## What it does

A two-sided bouncer over an irregular tape: runs of 1, 2 or 3 ones with gaps of 1 to 8 zeros, short repeats like
`(1101)^k` and `(010)^k`, no word repeating across the tape.

Shift rules (Lean, any n): `1^n C>1 -> C>1 1^n`, `D> 1^n -> 0^n D>`, `(11)^n A>1 -> A>1 (10)^n`,
`(10)^n A>1 -> A>1 (00)^n`, `(11)^n E>1 -> E>1 (01)^n`.

## How it would halt

F1 is the only halting transition. F is entered only from B1, B only from A0 (`enter_F`, `enter_B`): a halt is
exactly `A>0 1 1`. A is entered from D0 (moving right) and from E0 / E1 (moving left, `enter_A`). E is entered only
from A1, which writes 0, and the following B or F reads that 0 (`enter_E`, `via_E0_safe`, `via_E1_safe`). So a halt
needs `D>0 0 1 1` (`halt_D`). In 2*10^9 steps D read 0 about 2.4*10^8 times and never before `0 1 1` (`c/ctx.c`).

## The left side is linear modulo 2 (25 December 2026)

Right of the start the tape grows as a plain block (`0111 0111 ...`); left of it, every four cells (a *level*) pass on a
running parity of what they receive. This is the structure that decided `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`
(`tools/parity-screen/README.md`).

- **Signal.** At the boundaries -3-4m the crossings are made of two tokens: `eF eA` and `cD dA` (lower case: the head
  goes left in that state; upper case: it comes back in that one). A signal is a list of bits c_k: is there a `cD dA`
  before the k-th `eF eA`. At level 0 all bits are 1.
- **Settled level.** Its four cells are `0001`, `1011` or `1001` (which is `0001` still owing one `e`). It passes on
  c'_k = 1 + p + c_0 + ... + c_k modulo 2, with p = 1 for `1011` and 0 otherwise.
- **Jump.** A level is a division by 1 + x, so J = 2^k levels are one division by 1 + x^J: new(i) = old(i) + new(i - J).
- **Front.** Only the last 60 to 300 cells before the left end are not settled. A level uses up 1.923 tokens on average
  before it settles.
- **Halt.** In the front, a pair of cells that has sent a letter halts if it is answered by F with content `10` or `11`,
  or by B with content `11`. F has only been seen after the letter e, where it is harmless. B after the letter c does
  occur with content `10` (610 times in the first 14 million levels) but has never been seen with `11`.

`c/parity_front.cpp` follows the front with these jumps (about 170,000 levels a second). Checks: a slower program that
walks every level (`c/parity_levels.cpp`) agrees with the raw machine on 1,500 of 1,500 levels (`py/parity_check.py`, 1.5*10^9 raw steps), and the fast program agrees
with the slower one on the tokens used and the next 64 bits of the signal at levels 655,360, 1,015,808 and 1,998,848.

**No halt in the first 800,000,000 levels.** That is more than 9*10^18 steps: when the front leaves level M, each settled
level m has passed at least 1.923 (M - m) tokens at 16 steps each, together 15.4 M^2 steps (the raw machine takes about 4.3
times that, measured from 10^6 to 10^10 steps). The rule and the bound are computations, not Lean theorems.
The machine's own signal looks like a random one to the front: three random signals of 100 million levels each used the same
number of tokens a level (1.923) and reached the same depth of rollback, also without a halt.

### Can the left half halt at all?

Yes, for some signals. `c/halting_signal_search.cpp` feeds the left half random tokens and keeps the rarest tapes; it finds
signals of about 100 to 250 tokens after which the start tape halts, with every earlier answer the normal one.
`py/halting_signals.py` replays three of them on the plain machine table. So **no set of left halves that is closed under
both tokens and contains the start tape can exclude the halt**: a proof that the machine never halts has to use the actual
signal, 1/(1 + x)^L modulo 2, not just the shape of the left half.

Such signals are rare: they have to build up words that the front hardly ever holds (two of the three pass through 8 ones
in a row; runs of 5 and 6 ones are already about 20 and 45 times rarer than runs one shorter). A weighted sampling
estimates the chance that a random signal halts within its first few hundred tokens; three runs gave 10^-20, 2*10^-17 and
2*10^-16, and no rate for later tokens was obtained. Such a sampling tends to come out too low, so this is only a rough guide, but it says that following more levels (170,000 a second) is very unlikely to meet the halt. If the signal
behaves like a random one forever, the machine does halt, far out of reach.

## What is established

- **Kernel** (`lean/Halt.lean`): `halt_F`, `halt_B`, `halt_A`, `halt_D`, `enter_F`, `enter_B`, `enter_A`, `enter_E`,
  `via_E0_safe`, `via_E1_safe`.
- **Kernel** (`lean/Rules.lean`): `cleft`, `derase`, `aleft11`, `aleft10`, `eleft`, and the counter `trip`.
- **Kernel / native** (`lean/Blank.lean`): the halting configurations; no halt in 10^4 / 10^7 steps.
- **Trusted** (C): no halt in 10^11 steps (`c/longrun.c`); the contexts of D0 (`c/ctx.c`).
- **Heuristic**: no regular words.
- **Failed**: window CTL (K <= 7), n-gram CPS (`tools/c/ngramcps.c`): plain at widths 4, 6, 8, and with LRU history (`-U`) or fixed history 2 and 4
  (`-H`) at widths 3 to 9, all UNKNOWN or over the configuration limit; also `-U` and `-H 2` at width 10: over the limit of 3*10^7 configurations.

## The right half is a clock (25 December 2026)

The tape splits between cells -3 and -2 (the start cell is 0). Right of that sit a gate of five cells and the counter
`(1 0 0 0)^n 1 0 1 1`, followed by blank tape; only the left half is irregular. (The `trip` below starts from cell -8,
so its first six cells are the two blocks nearest the split, as they stand at that moment.) Both halves grow like
the square root of the step count, the right one about 2.2 times as fast (at 8.4*10^9 steps: 45,069 cells left,
100,571 right). The machine enters the right half in state F at the start cell, walks to the far end, adds one
block and walks back in state C:

- **Kernel** (`lean/Rules.lean`, `trip`): `L F> 0 0 0 1 0^7 (1000)^n 1011 0^inf` reaches
  `L C> 1 1 1 0^8 (1000)^(n+1) 1011 0^inf` in `16 n + 84` steps, for every n and every left tape `L`.
- **Computation** (`c/autonomy.c`): at the 50th trip, a copy of the tape with 1 or 37 extra blocks gives a left
  half identical to the original's at every one of the next 3,000 trips. The block count never feeds back: the
  counter only marks time, and the halt, if any, has to come from the left half alone.
- **Computation**: a run that resets n to 0 at each trip start (so only the left half costs time) reached
  1.7*10^10 steps and 14,135 trips without a halt; the left half was then 100,683 cells wide. It is no deeper in
  real time than `c/longrun.c`.

So the open question is about the left half with a wall on its right that sends back `1 1 1 0 ...` after each
visit.
- **Kernel** (`lean/Level.lean`, written by `py/gen_level.py`): the settled block rule of the left half, letter by
  letter. For Z = `0001`, S = `1011` and P = `1001` and each letter of an incoming bit (`eF eA` for 0,
  `cD dA eF eA` for 1), assuming the deeper tape answers every letter the block sends as a settled level does
  (`Ans`), the block gives the expected answer and the stated new content: Z and P pass on the bit flipped, S passes
  it on unchanged, and a bit 1 swaps Z and S. That is c'_k = 1 + p + c_0 + ... + c_k (mod 2), 18 theorems.

### The whole machine is the left half fed bit 1 forever (25 December 2026)

- **Kernel** (`lean/Source.lean`). Seen from the left half (cells -3 and below), the gate and the counter only ever
  send `c d e e` and expect `D A F A` back: the signal bit 1, again and again. Four lemmas cover the gate's four
  forms (`src0`, `src1`, `src2`, and `srcF`, which is the trip over the counter, `16 n + 49` steps). `round`: if the
  left tape answers the four letters as a settled level does (`Ans`), one bit later the right part has the same form
  with one more block. `start`: blank tape reaches that form after 51 steps, with left tape `1`.
  `not_halts_of_good`: the machine never halts if some property of left tapes holds for `1` and survives every bit.
  Axioms: propext, Quot.sound.

So `trip`, `Level.lean` and `Source.lean` reduce the question, in Lean, to the left half under the all-ones signal.
The front of 60 to 300 cells at the left end is what is left. No closed set of fronts can do it, because some signals
make the left half halt (see above). A proof has to use the actual signal.

### Many levels at once, proved (27 December 2026)

`lean/Stream.lean` proves the calculation modulo 2, so the long run no longer rests on a C++ program.

- **Any left tape** (`lean/Blocks.lean`, written by `py/gen_blocks.py`). The left half is a list of blocks of four cells. Tables give one crossing of a block for every state, side and content, and `go`
  follows the head until it leaves the left half (`go_ok`).
- **One level** (`peel`). `Good n s L` says that the left tape L answers the first n bits of the signal s as a settled level does. A block `0001`, `1011` or `1001` in front can be taken off:
  L with the block is good for s if the tape behind it is good for the running sum of s.
- **2^k levels** (`Lag`, `run_ok`). J = 2^k levels turn s into s' with s'(i) = s(T + i) + s'(i - J), where T counts the bits used up. `run` goes down by halves: the first J levels only need about 3 J bits,
  and all later bits follow from this rule by shifts and exclusive ors of binary numbers.
- **Steps** (`good_runs`). n good bits are at least 8 n² steps, because each one costs a trip over the counter (`round` in `lean/Source.lean`, at least 16 n + 60 steps).

A block may look settled and still be hit by an odd answer later. The program takes a block off when a few blocks in a row look settled, does a stretch again with more of them when that was too early, and
is careful at the end of long stretches. No proof is needed for this choice: a wrong one makes `run` fail, it cannot make it lie.

**Results.** No halt in 4·10^8 steps by the kernel alone (`lean/StreamRun.lean`, 4,096 levels). **No halt in 10^17 steps** with `native_decide` (`lean/StreamLong.lean`, 2^26 levels). Lean had 10^7 steps
before. The C++ program above has gone further (800,000,000 levels). The machine stays open.

## Open, and next steps

Open. Next: the D0 contexts are very lopsided (`0 1 0` in 79% of cases), which suggests a local invariant around
D's rightward runs; try a CTL whose states remember the last few cells D has erased. Later: the tape itself looks
chaotic. (Since 25 December: it is linear behind the front, see above. A local or regular
invariant of the left half cannot work, because some signals make it halt. What is left is an argument about the signal itself.)

## Files

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | generated: the machine, its halting configurations, bounded runs from blank tape |
| `lean/Halt.lean` | how a halt comes about: the halting patterns and the ways into the halting state (kernel) |
| `lean/Rules.lean` | shift rules for any count (kernel, written by `tools/py/bbtools/symtm.py`) |
| `c/parity_front.cpp` | follows the left end level by level, with jumps modulo 2; can save and resume |
| `c/parity_levels.cpp`, `c/bond_letters.c`, `py/parity_check.py` | the slow reference without jumps, the raw letters, and their comparison (10 seconds) |
| `c/halting_signal_search.cpp`, `py/halting_signals.py` | finds signals that make the left half halt; replays three of them |
| `c/longrun.c` | the run from blank tape, with the tape's extent at powers of ten |
| `c/runhist.c` | the run lengths of the tape at every moment the head reaches a new cell |
| `c/trfreq.c` | how often each transition is used |
| `lean/Source.lean` | the right part sends bit 1 forever; never halts if a left-tape property survives every bit (kernel) |
| `lean/Level.lean`, `py/gen_level.py` | the settled block rule of the left half (kernel) and its generator |
| `lean/Blocks.lean`, `py/gen_blocks.py` | the left half in blocks of four cells (kernel) and its generator |
| `lean/Stream.lean`, `lean/StreamRun.lean` | the signal modulo 2, 2^k levels at once; 4·10^8 steps (kernel) |
| `lean/StreamLong.lean`, `lean/check_long.sh` | 10^17 steps (`native_decide`, not in `check.sh`) |
| `c/autonomy.c` | adds blocks to the counter at one trip and compares the left half at later trips |
| `c/ctx.c` | counts the tape windows around the head each time a given state reads a given symbol |

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 12, history 1 up to width 9, history 2 up to width 6, history 3 up to width 4 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 8, p = 3 up to width 8, p = 4 up to width 8, p = 6 up to width 8.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 0 under the head, 1 right, 1 two right.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/lean/check.sh
holdouts/1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/lean/check_long.sh      # 10^17 steps, 11 minutes
python3 holdouts/1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/py/gen_blocks.py | diff - holdouts/1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/lean/Blocks.lean
cd holdouts/1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/c
gcc -O2 -o longrun longrun.c && ./longrun 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- 100000000000      # about 20 minutes
gcc -O2 -o runhist runhist.c && ./runhist 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- 10000000000
gcc -O2 -o trfreq trfreq.c && ./trfreq 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- 100000000
gcc -O2 -o ctx ctx.c && ./ctx 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- 2000000000 D 0 3
```
