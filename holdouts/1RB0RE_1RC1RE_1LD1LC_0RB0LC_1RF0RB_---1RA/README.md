# 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA

bbchallenge id 98995. One of the six-state holdouts whose halting from blank tape is open (group G09: the visited tape grows like the square root of the step count on both sides).

**What it does.** A bouncer. The right 60% of the tape is the word `01011111` repeated, crossed word by word by both sweeps (proved); the left 40% is a zone in which every run of 1s is odd and every 0 single (observed at every sweep end), rewritten every round trip like a cellular automaton. The leftward sweep just moves each 0 one cell left; the rightward sweep zigzags through the zone. The halt (F0) needs E on two 0s in a row, which no run has shown. Decision: open. Since 26 November the whole run is known to be the iteration of one 4-state automaton on a bit word (section "The bit model").

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1RC | 1RE |
| C | 1LD | 1LC |
| D | 0RB | 0LC |
| E | 1RF | 0RB |
| F | --- | 1RA |

## The sweeps

Each round trip adds 1 cell at the left end and 3 at the right (2,094 and 2,090 of 2,100 visits in the first 2·10^7 steps). The leftward sweep is C
running left over the 1s (`left_ones`); a 0 with a 1 before it moves one cell left (`shift_zero`: `1 1 C>0` becomes `C>1 0 1`). The rightward sweep
zigzags through the irregular zone (B, E, F, A; `right_E`, `right_A`, `right_F` inside long stretches) and runs straight through the periodic block
(`right_block`) to the right end, where A, B and C write three new cells and C turns back (`right_end`).

## The tape as words

The right end of the tape is `(01011111)^n`, a steady 60% of the tape (at visits to the left end: 2,088 of 2,818 cells at step 2.2·10^6, 15,448 of 25,718
at step 1.9·10^8). The rest, at the left, satisfies at every sweep end checked (816 visits to the left end, 817 to the right, first 3·10^6 steps): every
run of 1s has odd length and every 0 is single (apart from the two 0s at the left end and the three at the right end). For example, run lengths of 1s at
one visit to the left end: `3 1 1 3 3 1 1 3 3 7 5 1 1 7 5 1 3 5 5 9 1 3 1 1 1 1 1 1 9 11 5 7 ...` So the zone is a list of odd numbers; a round trip
rewrites the list with no known rule, and the zone grows by about 1.6 cells per round trip while the block grows by 2.4.

## The bit model (26 November 2026): one round trip is a 4-state automaton

The model is proved in Lean (`lean/BitModel.lean`, kernel only): `lap` says one round trip of the machine is one step
of the map below, for every word, and `halts_iff_model` says the machine halts from blank tape if and only if the
orbit of the word `0 0 1` under the map stops. What the orbit does is computed, not proved. Scripts: `py/bitmodel.py`
(the model and its checks) and `c/model.c` (the model run far).

**The tape is a bit word.** At a left-end turn (D on the leftmost visited cell) the tape is `w0 1 w1 1 ... wm 1`
with `w0 = 0`: every second cell is 1, and the other cells spell a word w. The "odd runs, single 0s" rule above is
this fact. The periodic block is `w = ... 0011 0011 0`.

**One round trip.** The new word is g(w) with two or three bits added at the end. g keeps w0 and reads w1, w2, ...
with this automaton, started in X:

| state | read 0 | read 1 | mode |
|---|---|---|---|
| X | write 1, go to P | write 0, stay in X | invert |
| P | write 1, go to X | write 0, go to Y | invert |
| Y | write 0, go to X | write 1, go to Q | copy |
| Q | write 0, go to Y | write 1, go to Y | copy |

Read as tokens: in invert mode `1` becomes `0`, `00` becomes `11`, and `01` becomes `10` and switches to copy mode;
in copy mode `10` and `11` stay as they are, and `0` stays and switches back to invert mode.

**The end of the pass decides everything.**
- Pass ends in P: the machine adds `1 0` and turns back.
- Pass ends in Y: it adds `1 1 0` and turns back.
- Pass ends in X or Q: **the machine halts** in that round trip.

So from lap 3 on (step 15, w = `001`) the machine is this iteration, and it halts exactly when a pass ends in X or Q.

**How the machine does it (the Lean proof).** Going right, state E at a word bit is X and state A at a word bit is P;
each reads the bit and the 1 after it and leaves the written bit and a 1. After P reads a 1 the machine is in state B
and leaves `0 0`, then `0 1` for every further 1: cells that are not final yet. At the next 0 the head walks back over
them, turns, and crosses them again as a run of zeros in states E and A alternately, which writes `0 1 1 ... 1`. The
parity of the run of ones (Y or Q) decides whether it arrives back in E or in A, and that is the whole memory of the
copy mode. At the right end the blank tape plays the 0. Going left, state C moves every cell one place left.

**Checks.**
- From blank tape the model reproduces every one of laps 3 to 2,561 (the first 3·10^7 steps), bit for bit
  (`bitmodel.py run 30000000`).
- 20,000 random words of 4 to 40 bits, each run for one round trip on the machine: 0 disagreements. 11,082 of them
  halt, in the machine and in the model alike (`bitmodel.py random 20000`).

**What it explains.**
- *The block repairs the pass.* On `(0011)*` the automaton enters the cycle X P X X from any state and any phase
  within 10 bits (all 16 cases listed), and from then on it inverts the block, which is the same block two bits
  along. A pass that crosses 10 clean block bits therefore ends in P. A halt needs the irregular zone to come within
  10 bits of the right end.
- *The zone is not chaotic.* g is invertible on words of each length, so every prefix of w repeats: the first 4
  cells of the tape with period 2 in the lap number, 8 cells with period 4, 20 with 8, 24 with 16, 32 with 32, 48
  with 512 (model, laps 400 to 6,000). The zone is the orbit of one automaton, like the digits of a counter.
- *The race.* The word grows by 2 bits per lap. In 200,000 laps of the model (about 1.8·10^11 machine steps) the
  last copy-mode state sits at 0.42 to 0.43 of the word from lap 16,384 on, the pass never ends in X or Q, and after
  lap 4 it always ends in P.

**No invariant of the shape "zone, then enough block" can work.** `c/allwords.c` runs the model from every word of
12 bits followed by K periods of the block and a final 0, for 3,000 laps. Some of them halt, even with a long block:
1,272 of 2,048 for K = 0, 577 for K = 1, 412 for K = 2, 185 for K = 3 and 9 for K = 5 (20 block bits), the latest at
lap 162. A zone can also advance faster than the word grows for a while: among 16-bit zones the fastest covers 273
bits of block in 96 laps, against 192 bits of growth. In every such case tried the burst ends and the zone then
falls behind again (six start words, 100,000 laps each, no halt). So whether the real run halts depends on its own
zone, not only on the zone's shape, and the bound has to be about the orbit of `001`.

**What is missing for a proof.** (1) The model itself in Lean: the rightward and leftward sweeps as two passes over
the bit pairs, by induction on the word. The cases are finite and small. (2) A bound that keeps the last copy-mode
state away from the end of the word. With (1) this is a statement about the 4-state automaton alone:
for the word U = `001` followed by the block forever, the first point where g^t(U) leaves the block pattern stays
below 2t.

**Even runs are inert (checked by enumeration, not proved in Lean).** Cut the word into runs of equal bits. A
stretch in which every run has even length, entered in state X at the start of a run, is only complemented by the
pass (X reads a run of 1s in place, and a run of 2k zeros as k tokens `00`), and the pass leaves it in X. So such a
stretch is the same stretch two laps later. The periodic block is the case where every run has length 2. Entered
in another state, the pass is back in X at a run start after at most 4 runs: at the run level, a 0-run sends
X, P, Y, Q to X, P, P, X and a 1-run sends them to X, Q, Y, Q. The runs crossed before that come out changed, so
the active part can grow by up to 4 runs in a lap, while the word gains one run a lap at the right end. An
odd run of 1s crossed in X stays silent for one lap and starts a copy stretch on the next, so neither "the last
odd run" nor "the last copy-mode state" is a front that only moves right: both jump back and forth by tens of
runs.

**No conserved quantity found.** At lap 4,096 the word has 4,121 runs and 1,077 of them are odd; the number of
odd runs grows by about 0.26 a lap, so the active part is not a fixed set of moving defects. The orbit of a prefix
has a period that grows exponentially with its length (24 bits: 512 laps), and the automaton is not affine over
GF(2). What is left is a statistical statement: in the first 60,000 laps the last copy-mode state gains at most
86 bits on a pace of 2 bits a lap, in any window, while the distance it would have to make up is 0.58 of the word.

**The long run.** `c/model 1000000` from `001`: 1,000,000 laps (a word of 2,000,007 bits, about 4·10^12 machine
steps) without a halt; the pass ends in Y four times, all in the first laps, and in P otherwise.

## The long run, proved (27 December 2026)

`lean/Fast.lean` rewrites the word 16 bits at a time: the irregular zone as a list of numbers looked up in a table, the
periodic block as one number with a repeat count that a pass crosses in one move. `stepF_sound` proves that this is
the word map, `lap_steps` that a round trip ending with the word v takes at least 2|v| steps, and `far` that L passes
are at least 2L² steps from blank tape without a halt. `lean/FastLong.lean` evaluates a million passes with compiled
code (`native_decide`, run by `lean/check_long.sh`): **no halt in the first 2·10^12 steps**. The true count at that
point is about 4·10^12, the run of `c/model` above. This says nothing about whether the machine ever halts.

## Powers of g, and the potential of the lead list (7 December 2026)

Lead item 13 of 7 December asked for a potential (zone length against word length) that the pass automaton cannot
raise past 1. Two results say that no such potential can depend on the zone's shape alone, and that the orbit has no
finite-state description of the kind that settles counters.

- **Shape-only potentials are ruled out by the halting words above.** `c/allwords.c` already found words that halt
  with 20 bits of clean block after the zone (9 of 2,048 twelve-bit zones), and zones that gain 273 bits of block in
  96 laps against 192 bits of growth. Any potential computed from the zone's shape and the block length would have
  to be large on those words, so it would bound nothing on the real run unless it also encodes where the real orbit
  is. The drift bound is therefore a statement about the orbit of `001`, not a growth argument.
- **No self-similar structure in g.** `py/powers.py` builds the Mealy automaton of g^m (started in X) and minimizes
  it. Every reachable state is distinct, and the counts are 4, 14, 46, 141, 418, 1,212, 3,418, 9,407, 25,461,
  67,917 for m = 1 to 10 (178,698, 464,543 and 1,195,692 for m = 11 to 13, by the same code), a factor that falls
  slowly from 3.5 to 2.57 per power. For the binary adding machine the powers a^m have about 2 log2 m states, and
  for contracting automaton groups the counts grow polynomially; here they grow geometrically. So the orbit of
  `001` cannot be computed digit by digit by a finite transducer built from g's powers (the "2-adic odometer"
  route of lead item 3 does not apply to this machine), and g is not affine in the 2-adic sense either (checked on
  all 12-bit words, both bit orders, all four start states).

So this entry belongs with the arithmetic-orbit questions: the machine halts exactly when the orbit of `001`
under one explicit invertible automaton map ends a pass in X or Q, and neither a shape invariant nor a finite-state
renormalization is available. `python3 py/powers.py 10` (2 s).

## The zone front (9 December 2026)

Lead item 15 of 9 December asked for a potential on the boundary between the irregular zone and the periodic block,
instead of a renormalization. Result: no potential that looks at a bounded stretch of bits at the boundary can work, and
the boundary behaves like a chaotic travelling wave whose speed (0.84 bits a lap, against 2 bits a lap of word growth)
is a statistical property of the zone. Nothing here is proved in Lean; the statements about the window abstraction are
exact finite computations, the rest are measurements. Programs: `c/window.c`, `c/frontrun.c`, `c/damage.c`.

**The front.** Write the block aligned with the end of the word (the word ends `... 0110 0110`, 4-periodic from the
end). The front F is the largest index, over all laps so far, of a bit that differs from that block. A halt needs the
pass to leave the block out of step, so it needs the front within a few bits of the end.

**In the frame of the block, a pass flips the bits it crosses in copy mode.** Let v be the word XORed with the aligned
block. In step with the block the pass runs the cycle X P X X (P on the bits at distance 3 mod 4 from the end), and
every bit crossed in X or P is inverted, as the block itself is inverted each lap. So the new deviation word is
v' = v XOR c, where c marks the bits crossed in Y or Q. The zone grows exactly where a copy-mode state gets past the
front; on clean block a stray state is back in step within 9 bits (checked for all 4 states and 4 phases), and on the real orbit the front never moves more than 6.

**What the front does on the real orbit** (`c/frontrun.c`, 10^6 laps from `001`, 13 minutes):

- The front moves by 0, 2, 4 or 6 bits a lap, never more: 0 in 822,516 laps, 2 in 17,787, 4 in 77,547, 6 in 82,131,
  a mean of 0.839 a lap. F/n settles at 0.419 to 0.426 from lap 30,000 on (0.4193 at lap 10^6).
- The largest catch-up, the maximum over all windows of laps of (front advance minus 2 per lap), is 94 bits (over
  59 laps, found by lap 262,144) in 10^6 laps, while the gap between the front and the end grows by 1.16 bits a lap
  (1,161,438 bits at lap 10^6).
- Catch-up excursions (heights of the walk sum(a - 2) above its running minimum) have a tail that falls by about half
  every 6 to 8 bits: 28,074 of height 2, 1,094 of height 18, 87 of height 34, 9 of height 50, one each at 70, 72, 74, 76, 80, 82, 88 and 94.

**No window potential exists.** The window abstraction keeps only the K bits that end at the front and its phase mod
4, treats the block after the front as clean, and lets an adversary choose the state that enters the window's first bit
each lap. Every lap of the real model is a lap of this abstraction, so a potential on window states with "advance +
change of potential <= 2" would prove the front never catches the end. `window exact K` computes the largest mean
advance per lap over all input sequences by value iteration on all 4·2^K window states: it is 6 bits a lap for every
K from 1 to 16 (6.01 after 256 laps for K = 16). So the adversary can drive the front at the maximum speed for ever,
and no potential of this kind exists for windows of up to 16 bits. A greedy adversary with three laps of lookahead
still gets 5.8 bits a lap at K = 64.

**The front is a travelling wave that forgets its input.** With K = 256 and the window first heated by 20,000 laps,
the input stops mattering: constant input X gives 0.830 bits a lap, uniform random input 0.831, constant P 0.833,
constant Q 0.829 (10^6 laps each), and the greedy adversary only 0.78. The real orbit (input X at the left end of the
whole word) runs at 0.84. So the ratio 0.42 is the speed of a self-sustaining wave set by the last few hundred bits of
the zone, not by anything deeper. The automaton is synchronizing (the shortest synchronizing words have 6 bits; 14 of
the 256 words of 8 bits synchronize all four states), which is why a hot window shields the front from the input.

**But the zone is chaotic.** Flip one bit at depth J behind the front at lap 20,000 or 50,000 and run both words on
(`c/damage.c`): the bits differ only to the right of the flip, but the difference reaches the front within 8 laps for
J = 100, 128 laps for J = 1,000, and 1,024 laps for J = 10,000, so it moves right at about 10 bits a lap, five times
faster than the word grows. After that the two fronts differ by hundreds of bits (34,099 against 32,991 after 20,000
laps for J = 1,000) while both keep the speed 0.84. So the front depends on the whole zone, and the 0.84 is an average
over a chaotic process.

**What this means for a proof.** A sound bound on the front has to control the stream of states that the zone sends
to the front, and the zone propagates perturbations to the front faster than the front moves. Every abstraction that
keeps a bounded stretch at the boundary hands that stream to an adversary that wins (exactly for K <= 16). What
remains is a statement of the same kind as the Collatz-like orbit questions: the wave's speed, 0.84, is far below 2,
and the largest catch-up seen in 10^6 laps is 94 bits against a margin of over a million, so the machine almost surely
does not halt, but nothing finite-state forces it. The board class S (structural) should probably read as an orbit
question with a large margin, like the counter machines whose halting needs a rare arithmetic coincidence.

Checks: `gcc -O2 -o window c/window.c && ./window exact 12 512` (5 s), `./window input 256 1000000 1 0 0 0`,
`./window greedy 64 3 5000 20000`; `gcc -O3 -o frontrun c/frontrun.c && ./frontrun 100000` (8 s);
`gcc -O2 -o damage c/damage.c && ./damage 20000 20000 1000`.

## Halting

F0 is the only halting transition and F is entered only by E0 (write 1, move right): the machine halts exactly when E reads two 0s in a row. With every
0 single inside the tape, that needs a new double 0 or E at the blank right end; the periodic block always brings A there instead. In the first 10^9
steps F is entered 60,675,981 times and reads 1 every time.

## Sweep rules (`lean/Rules.lean`)

Generated by `py/rules.py` with `tools/py/bbtools/symtm.py`; every rule holds for all values of `n` and every tape `L`, `R`, with the exact step count. `S>` is the head in state S on the next cell, `(w)^n` is n copies of w, `0^inf` is blank tape.

| rule | from | to | steps |
|---|---|---|---|
| `left_ones` | `L 1^n C> 1 R` | `L C> 1 (1)^n R` | n |
| `shift_zero` | `L 1 1 C> 0 R` | `L C> 1 0 1 R` | 2 |
| `left_block` | `L (11010111)^n C> 1 R` | `L C> 1 (01011111)^n R` | 8 · n |
| `right_block` | `L B> (11111010)^n R` | `L (10101111)^n B> R` | 8 · n |
| `right_E` | `L E> (011)^n R` | `L (110)^n E> R` | 3 · n |
| `right_A` | `L A> (101)^n R` | `L (011)^n A> R` | 3 · n |
| `right_F` | `L F> (110)^n R` | `L (101)^n F> R` | 3 · n |
| `right_end` | `L 0 1 0 1 1 F> 1 0^inf` | `L C> 0 0 1 1 1 1 1 0 1 0^inf` | 11 |
| `left_end` | `0^inf C> 0 1 R` | `0^inf 0 1 0 B> R` | 4 |

## A halt needs the regular stretch to run out, in Lean (25 December 2026)

`lean/WallProof.lean` (`native_decide`): `halts_needs_short_end`, if the machine halts from blank tape, then at some time after step
300,000 the head has at most 20 written cells to its right and the situation is not one of 44 listed turns. In each of these turns
16 cells of the regular stretch (period 8) lie at most 4 cells to the left of the head (`turns_regular`, kernel). So the statement that a halt needs the irregular zone to come to the right end, computed on the bit model until now, is a theorem about the tape.
The machine stays open: nothing here says that the stretch cannot run out.

The certificate is two automata of 129 and 157 states, one reading each half of the tape from its far end; their closed set has 36,884
situations, 107 of them exits. In the run all 44 turns occur, and no other situation that close to the end occurs from step
1,710 to step 3·10^9 (`tools/c/short_end.cpp`, a direct count). Both Lean files are written by
`python3 tools/py/dfapair_exit.py 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA R 8 8 5 8 4 3e5 2e6 holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean`.

## Status

Open. Lean, kernel only: the halting configurations, no halt in 10,000 steps (`lean/Blank.lean`), the sweep rules (`lean/Rules.lean`), the bit model and the halts-iff with its orbit (`lean/BitModel.lean`). Lean with `native_decide`: no halt in 10^7 steps. C: no halt in 10^10 steps. Observed: odd runs and single 0s in the left zone, the periodic block on the right.

**For later.** Prove the odd-runs invariant: a closed tape language whose automata track the parity of the current run of 1s, a window near the head, and the phase of the periodic block from the right end. Windows of up to 11 cells with run-length parity alone fail, because they lose the block's phase at the right end.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.496; right: sqrt,
exponent 0.496). After 1,000,000,000 steps: 58,449 cells visited (10,724 left of the
start, 32,176 right), 43,788 ones.

- left, step 970,421,129: `D>0 1 0 1^7 0 1 0 1 0 1^13 0 1^7 0 1^3 0 1^7 0 1^13 0 1 0 1 0 1^7 0 1^3 0 1 0 1 0 1 0 1^3 0 1^7 0 1 0 1^5 0 1 0 1 0 1^5 0 1^3 0 1 0 1 0 1^5 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1^5 0 1^3 0 1 0 1 0 1^3 0 1 0 1^5 0 1 0 1 0 1^5 0 1^3 0 1 0 1 0 1 0 1^11 0 1 0 1 0 1^9 0 1^5 0 1^5 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1^3`
- left, step 986,046,186: `D>0 1^3 0 1 0 1 0 1^3 0 1^3 0 1^11 0 1^3 0 1 0 1^7 0 1 0 1^7 0 1 0 1 0 1 0 1 0 1^3 0 1^5 0 1^3 0 1^5 0 1^3 0 1 0 1 0 1 0 1 0 1^5 0 1^19 0 1^5 0 1^5 0 1 0 1^9 0 1^3 0 1^9 0 1 0 1^7 0 1 0 1 0 1 0 1^7 0 1^3 0 1^5 0 1^5 0 1 0 1^5 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1^5 0 1 0 1^3 0 1^3 `
- right, step 970,499,349: `0 1^3 0 1^5 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1^5 0 1 0 1^3 0 1^5 0 1 0 1 0 1 0 1 0 1 0 1 0 1^7 0 1^5 0 1 0 1^9 0 1^3 0 1^5 0 1^3 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1 0 1 0 1^3 0 1 0 1 0 1^3 0 1^3 0 1^3 0 1 0 1^3 0 1 0 1^3 0 1^3 0 1 0 1^3 0 1^3 0 1^3 0 1 0 1^5 0 1 0 1 0 1 0 1 0 1^7 `
- right, step 986,124,474: `0 1 0 1^7 0 1 0 1 0 1^3 0 1^9 0 1 0 1^5 0 1 0 1 0 1^5 0 1 0 1 0 1^11 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1^3 0 1 0 1^9 0 1 0 1^3 0 1^17 0 1 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1 0 1 0 1^5 0 1 0 1 0 1^9 0 1 0 1 0 1^3 0 1 0 1 0 1 0 1^3 0 1^3 0 1 0 1 0 1 0 1^3 0 1 0 1^11 0 1 0 1^3 0 1 0`

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 24, history 1 up to width 24, history 2 up to width 24, history 3 up to width 24, LRU history up to width 8 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 20.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..10; n = 11 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: A with 1 under the head, 0 right, 0 two right; B with 1 under the head, 0 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/explainer.html`](../../pages/holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/explainer.html)
- [`pages/holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/proof-status.html`](../../pages/holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean/check.sh
python3 holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/py/rules.py | diff - holdouts/1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/lean/Rules.lean
```

## Do the runs of ones have a limit? (25 December 2026): no limit from short pieces

The longest inner run of ones in the real tape is 19, 29, 39, 53 and 53 in the decades ending at step 10^6 to 10^10. A left part `(1110)^m (10)^m` beside the wall turns into one long run of ones: 62, 120 and 240 for halves of 60, 120 and 240 cells. So no list of forbidden short pieces can limit the runs unless it forbids such rows.
Computed with `tools/c/run_growth.cpp`; details in [WALL_SCREEN.md](../WALL_SCREEN.md).
