# 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA

bbchallenge id 68492. One of the six-state holdouts whose halting from blank tape is open. Its tape of 10s and 110s holds three counters moved by a linear loop, in phases growing about 3.9-fold.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 1RC | 0LD |
| C | 0LB | 0RE |
| D | 1LB | 1LC |
| E | 1RD | 1RF |
| F | 1RD | 1RA |

## Status

Open, and very probably it never halts: no halt until the tape is about 10^13,165 cells long, and what a halt seems to need does
not occur once the counts are large (section "How likely is a halt?"; measured, not proved). Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10^20000 steps with compiled code (`lean/LongRun.lean`), in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. C (`tools/c/tmrun.c`): no halt in 1,000,000,000 steps.

## What it does

- **Main loop.** With a = `10`, b = `110`: at left-end events `B>0 0 a^x 0 a b^y a^z 0 a b^c 1` goes to
  (x+6, y+1, z-2, c); 451 of 453 consecutive pairs in 10^9 steps (the others are phase changes). Steps per cycle grow
  by 180 per cycle. **Proved in Lean** (27 December 2026, `lean/MainLoop.lean`, below) for every x = 6i+10 with
  y = i+1 (the loops of the run all start at (10, 1) and keep this relation), every z and every tape beyond.
- **Phases.** Loops start at (10,1,80,18) step 256,267; (10,1,319,71) step 8,230,627; (10,1,1232,274) step
  501,539,030. Between loops a less regular transition phase (with long 1-blocks) builds the next loop, ~3.9x larger.
- **Halting.** A1 only; A <- F1 <- E1 <- C1, all moving right, so a halt needs C on four 1s in a row. Words 10/110 never
  have three 1s in a row; in 10^9 steps C reads a 1 166,617,942 times
  and the 1s to its right number at most 2.

## Four 1s in a row at C (24 December)

Item 12 of the 24 December brainstorm: show that C never arrives on four 1s. Not proved. What is established, and
where the attempt stops (tools in `c/fourones/`; everything below is computation, nothing is in Lean):

**The halting pattern, exactly.** With C on a 1 whose right neighbour is a 1, the machine reads the following cells
two at a time: `01` moves C two cells right (`C>1 1 0 1` becomes `0 1 C>1 1`, 4 steps), `00` turns it back
(`C>1 1 0 0` becomes `C>0 1 0 1`), `10` is a bump (`C>1 1 1 0` becomes `0 1 1 1 B>`), and `11` halts. So the machine
halts exactly when C stands at the start of `1 1 (01)^n 1 1`, that is of `110 (10)^(n-1) 1 110` for n >= 1: a word
`110`, then words `10`, then **three 1s that start where a word should start**. With C on a 1 followed by `0 1` it
moves one cell right into the same situation. A leftward pass that enters a block of 1s from its right end always
leaves C with at most two 1s to its right, so a block of 1s on the left of the head is harmless.

**Where three 1s occur.** In the first 2·10^10 steps (`episodes.cpp`) three 1s in a row lie right of the head only
during six short episodes, each of the same 67 steps and each at the left end (the head starts 8 cells from it; steps 256,002,
3,184,162, 8,230,362, 501,538,765, 7,724,783,063 and 8,435,832,112; four of them just before a loop starts). In
those 2·10^10 steps C reads a 1 3,332,988,188 times and never has more than two 1s to its right. The episode starts from the left-end tape `0 a^2 b a ...`
(a = `10`, b = `110`): the usual left-end rewrite `0 a^x` to `a^2 b a^(x-1)` to `0 a b^3 a^(x-3)` runs out of a's
and leaves `0 a b^2 1 b`, with a misplaced `1 b`; C meets it one cell out of step (after a bump on the `b` before
it), reads `10` and not `11`, and the next pass removes it. Outside these episodes the 1s right of the head come in runs of at most two.

**No halt from random tapes of the same form.** `random_segments.cpp` starts B at the left end of
`0 0 a^x [0 a b^y a^z]{n} 0 a b^c 1` with every exponent random in 0..29: 10,000 tapes with n = 1 and 10,000 with
n = 2, 10^6 steps each, and 300 tapes with n = 1 for 2·10^7 steps: no halt. Every small tape of that form
(`small_segments.cpp`) also runs without a halt: n = 1 with x <= 10 and y, z, c <= 8 (8,019 tapes, 10^6 steps each),
n = 2 with x <= 6 and the rest <= 4 (21,875 tapes, 3·10^5 steps each), n = 0 with x <= 30 and c <= 12 (403 tapes,
10^6 steps each). The form matters: of the 10,548 tapes `0 w 1` with w any string of at most nine words a, b
and single 0s (`word_tapes.cpp`), 4,234 halt within 10^5 steps, most of them within 25 steps where a 0 is followed
by b instead of a (`0 0 b`, `a 0 b`). This suggested that the tape form itself is safe. **That is false**: with five or more blocks some tapes
of this form halt ("Tapes of the standard form can halt" below).

**A candidate closed family of left-end tapes.** Call a left-end tape the tape right of the head when B reads a 0
left of every 1. `grammar.py` holds a grammar G = HEAD SEG* END fitted to these tapes, with
SEG = `0 a b^* (a^2 b^+)^* a^*`, END = `0 a b^* 1` or `1`, and eight HEAD forms: `a^*`, `a^2 b^+ (a^2 b^+)^* a^*`,
the three under-run forms `0 a^2 b^+ a^*`, `a 0 a^2 b^+ a^*`, `a^2 b a b^* a^*`, and the three episode forms
`0 a b^2 1 b^+ a^*`, `a 0 a b^2 1 b^+ a^*`, `a^2 b^3 1 b^+ a^*`. Measured (`left_shapes.cpp`, `left_shapes_from.cpp`):

- all 3,179 left-end tapes of the real run after step 100, to 10^9 steps, are in G (87 shapes);
- all 1,159,194 left-end tapes of 8,000 runs from random segment tapes (5·10^5 steps each) are in G (9,961 shapes);
- 16,358 random members of G itself (exponents 0 to 5, up to three segments), run 2·10^5 steps each: no halt, and
  of the 103,674 shapes they reach 1,687 are outside G, so G is not closed (more on this below).

G is tight where it matters: with a segment that is any string of a's and b's after `0 a` (`grammar.py loose`),
722 of 21,579 random tapes halt within 2·10^5 steps; 700 of them have a single a between two b's, or a 0 followed
by two or more a's and then b.

**G is closed only together with relations between the exponents.** `one_step.py` runs members of a family to
their next left-end tape (`one_step.cpp`) and checks that it is in the family again:

- G: of 20,363 random members none halts, but 392 (1.9%) have their next left-end tape outside G, and 75 are outside
  at the 30th. Two kinds dominate: a short head such as `a^3` before a segment with pieces `a^2 b^+` (the result starts
  `0 a^2 b^+ a^2 b^+`), and a tail with a single a before the final 1 (the result has lost the final 1).
- Real runs avoid both by exact counts. In 854,335 left-end tapes of 3,000 runs from random segment tapes
  (`one_step.py counts`), a head `a^x` before a segment has x = 1 (276,583 times), 2 (1,183), 4 (4), 5 (1), 6 (29)
  or more (42,054), never 3; and the a's before a final 1 that does not close `0 a b^* 1` number 0 (24,543 times),
  2 (181) or 3 (2), never 1.
- Tightening G by these counts (`tight`) does not close it: 784 of 42,613 members leave (a tail `0 a a^2 1` becomes
  `0 a b a 1`, a single a again), and 42 of the 854,335 real tapes are outside.
- Widening G instead (`wide`: pieces `a^k b^+` for k up to 6 after every head form, tails with or without the final
  1) brings the halting patterns back: 2,808 of 28,681 members halt within 30 left-end tapes, the shortest being
  `0 a^2 b a^3 b`.

So no family of this kind (head form, segments, tail, all exponents free) is both closed and free of halting
members. Which members stay inside depends on the exact exponents, that is on the arithmetic of the transition
phases, and the plan to prove a fixed list of head cases for all exponents does not work as stated.

**A closure over shapes with free exponents does not close.** `shape_closure.cpp` searches for a finite set of
abstract configurations closed under one step: exact cells, blocks "T or more copies of a word", and optionally a
symbol R for "any further segments, then the tail". A closed set would be a proof. From the configuration at step
256,267 (start of the first loop):

| setting | result |
|---|---|
| T = 4, no R | reaches a halt after 59,874 configurations (too coarse: 4 copies of a word are both a constant and a counter) |
| T = 6, no R | no halt in 10^7 configurations (3·10^7 in a longer run), not closed |
| T = 8, no R | no halt in 10^7 configurations, not closed |
| T = 6, R with any segments | reaches a halt after 4,893,621 configurations |
| T = 6, R with y >= 1, c >= 1 | no halt in 10^7 configurations (4·10^7 in a longer run), not closed |
| T = 6, R with z >= 6 | no halt in 10^7 configurations, not closed |

The halt with a free R comes from the fold: the tail `0 a b^3 1`, with the head next to it, is folded into R and
read back as `0 a b` followed by more segments. It does not show that a tape of the form above halts. Why nothing
closes, as far as the longest configurations of each search show: without R the set
multiplies over the exact small exponents of two or three segments; with R the abstract head can run through any
number of far segments whose a-block is empty (a bump at the end of `b^y` crosses the separator, as in the real
merge when z reaches 0), leaving an unbounded row of pieces `1 1 1 0 (01)+` on its left; and when far segments must
have a long a-block, segments with a short one are created near the head and pile up unfolded.

**A closure over block languages on both sides does not close either.** `block_closure.cpp` computes the least set
of configurations (state, exact window of 2K+1 cells, left side, right side) closed under one step, where a side
is known by its last NB blocks of equal words (lengths capped at T) and nothing else. The state space is finite, so
the search always ends. From the configuration at step 1,000:

| K, NB, T | result |
|---|---|
| 2, 3, 2 | reaches a halt (27,960 configurations) |
| 1, 4, 3 | reaches a halt (40,132) |
| 2, 4, 3 | reaches a halt (2,787,750) |
| 2, 4, 4 | reaches a halt (7,540,305) |
| 1, 5, 3 | reaches a halt (14,206,059) |
| 2, 5, 3 | reaches a halt (26,660,261) |
| 3, 5, 3 | no halt in 2·10^7 configurations, not finished |
| 1, 6, 3 and 3, 6, 4 | no halt in 3·10^7 and 2·10^7 configurations, not finished |

The two sides are independent in this set, and a few capped blocks do not carry the count relations above.

**What a proof still needs.** The exact rule of the transition phases (the entry under "Later"): the three under-run
head forms and the 67-step episode are what a wrong count produces, and only the counts decide that the dangerous
neighbours (`b a b`, `0 a^2 b` away from the left end, `a^2 b^3 1 b` followed by `a^3 b`) are never reached. The
halting pattern, the eight head forms and the count facts above are the checks such a rule has to pass.

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/fourones
g++ -O2 -o episodes episodes.cpp && ./episodes 20000000000    # about 20 minutes
g++ -O2 -o random_segments random_segments.cpp && ./random_segments 10000 1000000 30 1 11 0
g++ -O2 -o small_segments small_segments.cpp && ./small_segments 10 8 1000000 1 && CM=4 ./small_segments 6 4 300000 2
g++ -O2 -o word_tapes word_tapes.cpp && ./word_tapes 9 100000
g++ -O2 -o left_shapes left_shapes.cpp && ./left_shapes 1 1000000000 1 1 1 1 > blank.txt && ./left_shapes 8000 500000 12 3 21 > random.txt
g++ -O2 -o left_shapes_from left_shapes_from.cpp && python3 grammar.py members 2 20000 5 | ./left_shapes_from 200000 > members.txt
python3 grammar.py check blank.txt random.txt members.txt
python3 grammar.py loose 3 30000 4 | ./left_shapes_from 200000 | grep -c HALT
g++ -O2 -o one_step one_step.cpp
python3 one_step.py test G 40000 && python3 one_step.py test G 40000 1 30 && python3 one_step.py test tight 60000
python3 one_step.py test wide 40000 1 30
python3 one_step.py counts 3000                  # about 2 minutes
g++ -O2 -o block_closure block_closure.cpp && ./block_closure 2 4 3 1000    # K NB T SEEDSTEP [MAXCFG]
g++ -O2 -o shape_closure shape_closure.cpp
./shape_closure 4 400000 256267 0 0 0 0 1        # T = 4, no R: abstract halt
./shape_closure 6 10000000 256267 0 0 0 0 0 0    # T = 6, free R: abstract halt
./shape_closure 6 10000000 256267 0 1 0 1 0 0    # T = 6, y >= 1, c >= 1: budget (needs about 4 GB)
```

## The pass, decoded (24 December)

Every step from one left-end tape to the next is the same process, a **pass**, and it has a closed form. Write a
left-end tape as a head `a^x`, segments `0 a b^y a^z` and the tail `0 a b^c 1` (a = `10`, b = `110`).

**Three kinds of rounds.** `c/pass/phase.cpp` prints the tape at every turn that ends a long leftward run. Inside one
pass the turns are of three kinds (k is the length of a block of 1s that the head leaves at the left end):

| round | before | after |
|---|---|---|
| eat | `1^k [B 0] a^r 0 a b^Y` | `1^(k+1) [B 0] a^(r-2) 0 a b^(Y+1)` |
| close, r = 2 | `1^k [B 0] a^2 0 a b^Y` | `1^(k-4) [C 1] a 0 a b^(Y+2)` |
| convert, r = 1, Y even | `1^k [B 0] a 0 a b^Y a^z` | `1^(k-5) [C 1] a^(3Y/2+4) 0 a b a^(z-2)` |
| convert, r = 1, Y odd | `1^k [B 0] a 0 a b^Y a^z 0 a b^y2` | `1^(k-5) [C 1] a^((3Y+7)/2+z) 0 a b^(y2+1)` |
| unwind | `1^k [C 1] a^X 0 a b^Y` | `1^(k-3) [C 1] a^X 0 a b^(Y+1)` |

The eat rounds turn the head's a's into b's of the first segment, two a's for one b. If x is even the pass closes
without touching anything else. If x is odd one sweep converts the whole block `b^Y` back into a's, three for two
b's, and the parity of Y decides what happens at its far end: for even Y the segment keeps its a's (two fewer) and
starts a new b-block; for odd Y the segment is absorbed, a's included, and the next block gets one more b. The
unwind rounds then use up the 1s three at a time, each adding a b; the last 0, 1 or 2 ones decide whether the new
tape starts `a^(X-1)`, `a^X` or `0 a^X`. A head `a^2 b^m a^x` enters the same process as `a^(3m/2+x+2)` for even m,
and as `a^((3m+5)/2)` in front of a new segment `0 a a^(x-2)` for odd m. `phase_rules.py` fits these rules from
1,829,789 round transitions of 1,500 random runs (4,282 pairs of forms): every pair is an exact linear rule, some
after a split by one exponent modulo 2, 3 or 4.

**Closed form** (`c/pass/pass_model.py`). For a head `a^x` in front of a segment (y, z):

- x even: with n = (x-2)/2 and k = n-4 = 3q+r, the segment becomes (y+n+q+3, z) behind the head `a`, `0 a` or
  nothing (then the tape starts `0 a b...`) for r = 1, 2, 0.
- x odd, x >= 5: with n = (x-1)/2, Y = y+n and k = n-5 = 3q+r: for even Y the new head is `a^X` with
  X = 3Y/2+4 and the segment becomes (q+2, z-2); for odd Y the new head has X = (3Y+7)/2+z and the next block
  gets q+2 more b's. The head is `a^(X-1)`, `a^X` or `0 a^X` for r = 0, 1, 2.
- x = 1 gives `a^2 b^(y+1) a^z`, x = 3 gives `0 a^2 b^(y+2) a^z` (the under-run form of the previous section).

The same formulas hold for negative k with floor division, and with the tail in place of the segment
(X = floor((3Y+9)/2), new tail b-count q+1). Checked against direct simulation: exact on all 39,172 of 40,000 random
tapes where the model applies, and on 9,674 of the 9,793 steps between left-end tapes of the real run to 2·10^10
steps. Not covered: 91 steps from the under-run and episode head forms, and 28 steps where Y is even and the
segment has fewer than two a's, so that the conversion sweep runs on into the next block.

**The loops are the neutral direction of one linear map.** Six steps from `0 a^x 0 a b^y a^z` are five short passes
(x = 0, 1, the head `a^2 b`, x = 0, 1 again) and one long pass from `a^2 b^4 a^(x-3)`, which acts as `a^(x+5)`.
For even x and even Y that is, up to rounding, x' = 3x/4 + 3y/2 + 7 and y' = x/6 + 1, z' = z - 2. The matrix
((3/4, 3/2), (1/6, 0)) has eigenvalues 1 and -1/4: the direction (6, 1) is kept and everything else shrinks by
four per round, which is why the run sits on a line. On the line x = 6j+4, y = j the six steps give exactly
(x+6, y+1, z-2), the known main loop (232 of 232 cases, model and direct run). With the tail as first block the
line is x = 6j, c = j-2 and seven steps give (x+6, c+1) (37 of 37). Nothing in a loop changes parity or the
residue of k modulo 3, so a loop only ends when z runs out.

**What the transition phases are.** A loop ends in the case the model does not cover: Y even and z < 2. The round
table shows what happens there: the conversion sweep leaves `b^Y` converted, enters the next block and starts a
second eat-convert-unwind process on it, with its own block of four 1s, while the outer block of 1s waits
(`1^(k-4) b a^(3Y/2+2) 1^4 [B 0] a^(3 y2/2) ...`). So a transition is a nested pass on the following segment, and its
outcome depends on the parities of the b-counts it meets, one after another. The halting question of the previous
section lives in the same place: the under-run forms come from x = 3, that is from the exact value of X after a
pass.

**The transitions of the real run.** Of the 28 real steps the model does not cover, 3 are the nested case above
and 25 start from the short head `a^2 b` with no a's behind it: 19 times directly in front of the tail,
`a^2 b 0 a b^c 1` (the tape two steps after `0 a 0 a b^c 1`), 6 times in front of another block. For the 19 the
outcome goes by c modulo 4
(`short_head.py`, exact for all c < 3000 in the first three rows):

| c mod 4 | next left-end tape |
|---|---|
| 3 | `0 a b^(c+3) 1` |
| 0 | `0 a^2 b 0 a b^(c+1) 1` (under-run form) |
| 1 | `0 a^2 b a^(3+ceil(9j/2)) 0 a b^j 1` with j = (c-1)/4 (under-run form) |
| 2 | by c mod 16: 10 gives `a^2 0 a b^(c+3) 1`, 14 gives `0 a 0 a 0 a b^(c+2) 1`; 2 and 6 split further |

So for half of all c this step leads into the under-run forms, whose six steps end in the 67-step episode with
three 1s (6 of the 19 real cases, the six episodes of the run); and for c = 2 modulo 4 the outcome depends on ever
higher binary digits of c, because each nested pass hands a converted count to the next. That digit-by-digit dependence is the Collatz-like
part of this machine.

**The episode with three 1s cannot halt, whatever follows.** `unknown_cells.py` runs the machine on a known prefix
with every cell beyond it unknown, and stops when the head first reads an unknown cell; what it prints holds for
every tape with that prefix. From the under-run form, B on the 0 in front of `0 a^2 b`: the head reads no cell
beyond these eight for 107 steps and does not halt. In these steps it passes all five further left-end tapes of the
chain (after 4, 12, 59, 63 and 71 steps: `a 0 a^2 b`, `a^2 b a b`, `0 a b^2 1 b`, `a 0 a b^2 1 b`, `a^2 b^3 1 b`)
and then dissolves the lone 1: at step 107 the tape left of the head is `a 0 a^6 1 1 1` and B stands on the first
cell behind the prefix. So the three 1s of the episode, `110 1 110` in the tape, are never met by C in step, for
any continuation of the tape; this covers every under-run form `0 a^2 b^j a^x ...` and with it both residues 0 and
1 of the table above. What comes after step 107 is ordinary round machinery at the nested level: with a's behind
the prefix the next configurations are `1^3 b a^14 1 [F]`, `1^6 b a^20 1 [F]`, `1^21 b a^50 1 [F]` for 3, 5, 15 a's,
with j = 2, 3, 4 b's they are `a 0 a^n` with n = 8, 9, 11, then two or three 1s and the head. A halt can then only come from what the rounds
meet further right, and outside the family they do halt: `0 a^2 b a b` halts after 264 steps (a single a between
two b's, the first dangerous neighbour of the previous section). By the halting pattern, a round halts exactly when
C slides from the block of 1s across a's that start after a 0 and end at a lone 1 in front of a b. In a left-end
tape of the family a run of a's ends at a 0 or at a b, where C turns back or bumps; whether the sweeps inside a
nested pass can leave a lone 1 in front of a b at the wrong moment is the part that is still open.

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass
g++ -O2 -o one_step ../fourones/one_step.cpp && g++ -O2 -o phase phase.cpp
python3 pass_model.py random 40000 5 && python3 pass_model.py loops
python3 pass_model.py real 2e10                 # about 1 minute
python3 phase_rules.py 1500 300000 300 '^T 1\^k (B0|C1) (a|aN) 0 a bN 1'    # about 3 minutes
python3 short_head.py 3000                      # about 6 minutes
python3 unknown_cells.py 0aab 0aabaaa 0aabaaaaa 0aabbb 0aabab
```

## Where a halt has to start (24 December)

**Three 1s right of the head are created in exactly one way.** A halt needs C on a 1 with three more 1s to its
right. Only D writes a 1 while moving left (B and C write 0 when they move left), and a right move never puts a new
run right of the head. So the first step at which a run of three 1s lies strictly right of the head is always:
E or F reads 0 and moves right, D reads 0 in front of `1 1`, writes 1 and moves left, and B now stands on a 1 with
`1 1 1` behind it. (If D read 1 there, three 1s were right of the head already.) E and F get there from C on the
first cell of a word, so in words: **C reaches a word `10` or `110` that is followed by a 0 and then by `110`.**
In pair mode (the halting pattern above) this is C sliding across a's to a separator 0 behind which a `110` stands
where the family has `10 110`.

**From there the left side alone decides.** `birth_cases.py` starts from `[B on 1] 1 1 1` with every other cell
unknown and branches on each cell the head reads until the three 1s are gone or the machine halts. Up to 22 known
cells, 3,250 neighbourhoods are safe, 80 halt (the shortest know 14 cells left of the head, for example
`0 0 1 0 0 0 0 0 1 0 0 0 0 1 [1] 1 1 1`, which halts after 111 steps) and 55,908 need more cells; no decided
neighbourhood reads a cell right of the three 1s. So a halt of this machine is exactly: a birth as above, with
one of the halting left sides.

**Every birth seen has the same left side, and it is safe.** `births.cpp` records each birth with its surroundings.
In 7,205 random members of the family G (2·10^5 steps each) there are 7,073 births, and in 2,000 random segment
tapes with short a-blocks (3·10^5 steps) 1,564; all 8,637 have the same 14 cells up to the head: blank, then
`1 0 0 1 0 1 0 1` with B on the last 1. This is the episode at the left end. With those cells known and everything
right of the three 1s unknown, the three 1s are gone after 67 steps without a halt (last lines of
`birth_cases.py`). At the 1,391,744 round events of 1,500 of these runs, no 0 right of the head is directly
followed by `110`.

**What is left to prove.** That a birth can only happen in the under-run chain at the left end: that C, sliding
across a's inside a pass, never reaches a separator 0 that is followed by `110`. The round rules of the previous
section keep `0 a` at the start of every block they write; a proof needs this for all rounds, the nested ones
included.

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass
python3 birth_cases.py 22                       # about 1 minute
g++ -O2 -o births births.cpp && python3 member_tapes.py 12000 11 | ./births 200000
```

## Which left-end tapes are safe for one pass (24 December)

Call a birth *unsafe* if it is not the one in the episode at the left end. `c/pass/one_pass.cpp` runs a left-end
tape to the next one and stops at an unsafe birth. This splits the open statement in two: (A) a class X of left-end
tapes from which one pass has no unsafe birth, and (B) the left-end tapes of the run stay in X.

**Correction (25 December): (A) is false for this class**, because standard tapes belong to it and some of them have an unsafe
birth (see "Tapes of the standard form can halt" below); the random samples here were too small to meet one.

**(A) seemed to hold for a class given by local conditions.** Of 60,000 random strings of runs of a, b and 0
(`word_class.py free 60000 1`), 13,391 have an unsafe birth within one pass. Every one of them has a b that is not
introduced the way the family does it. The class X of `word_class.py` forbids `0 0`, a b at the start or after 0,
`b a b`, `b a^k b` with k >= 3 (so `b a^2 b` is allowed), `0 a^2 b`, `0 a^k b` with k >= 4, and a 1 before the
end, each with the exceptions at the head that the episode chain of the real run needs (`0 a^2 b`, `a 0 a^2 b`,
`a^2 b a b`, `a? 0 a b^2 1 b`, `a^2 b^3 1 b`). None of the 7,054 random strings in X has an unsafe birth, and none
of 80,746 further passes from structured random members of X and their images (`word_class.py 60000 6 5`).

**(B) is where exact counts come back, but so far only as small numbers and parities.** X is not closed: 406 of
those 80,746 passes leave it, all through a block `0 a^3 b`. Such a block is written by the nested pass when one
a follows the b's (`a^9 0 a b^2 a 0 a b^3 a^5 ...` becomes `0 a^13 0 a^3 b^3 a^5 ...`), and it is harmless when the
head in front of it is the one the pass leaves, harmful after `a^2 b a`. Checks that the forms of the real run stay
safe for all counts tried, each run for 3 to 5 million steps with `one_pass`: `a^2 b 0 a b^c 1` for c < 1500 and
`a^x 0 a b^c 1` for x < 60, c < 40 (3,900 tapes); the nested case `a^x 0 a b^y a 0 a b^y2 a^z2 0 a b^2 1` for odd x
from 5 to 39, y < 12, y2 = 1..4, z2 in {0, 1, 2, 5} (3,456 tapes). No unsafe birth in any of them. The left-end
tapes of the real run to 2·10^10 steps are in X except for the episode chain at the head and one tail
`b^160 a^2 b^71 1`.

**Widening X at the block `0 a^3 b` does not close it.** In 490,293 left-end tapes of 6,000 orbits of standard
tapes the block `0 a^3 b` occurs 326 times, always behind one of the head forms `a^k`, `0 a^k`, `a 0 a^k`,
`a^2 b a^k`, `a? 0 a b^3 a^k`, `a^2 b^m a^k` (m >= 4) with k >= 6, and no `0 a^k b` with k >= 4 or `b a^k b` with k >= 3
occurs outside the first runs. But the fronts X forbids are not dangerous either: `0 a^k 0 a^3 b^2 0 a b^2 1`,
`0 a b^3 a^k 0 a^3 b^2 ...` for every k < 14, and `a^2 b^3 1 b a^k 0 a^3 b^2 ...` for k = 2..13, have no unsafe birth in 2·10^7
steps, although some pass through `b a^4 b` at the head. So X is too strict at the head, and each exception
admitted there (any front: 131,611 passes, no unsafe birth, 255 escapes, mostly through `0 a^5 b` and `b a^4 b`; head forms
with a run of four a's or more: 263,409 passes, no unsafe birth, 3,071 escapes) opens new escapes. The forbidden
words are only dangerous where a pass sweeps over them, and the head region has its own, larger language.

**A learned class.** `learn_class.py` cuts a tape into runs, keeps a run's length up to 6 (a) or 4 (b) and beyond
that only its parity, marks the first 8 runs with their position and the final 1, and takes as the class every tape
all of whose windows of k runs occur in the orbits of random standard tapes. Each round samples members, runs one
pass and adds the windows of the images. With k = 5 (`learn_class.py 6 4 5 2 9 20000 8 101`, 14,035 windows from
14,925 orbits) none of 97,655 sampled members has an unsafe birth or halts in nine rounds, but the class does not
level off: it gains 450 to 620 windows in every round and has 18,723 after the ninth, and about a tenth of the
members still leave it. (Without the mark on the final 1, k = 3 and k = 5 give halting members: a chain head read
in the middle of a tape.) So a class with bounded counts and parities is not refuted, and sampling does not close
it. The next section treats all counts at once instead.

**The standard form is not a base for an induction.** From 2,505 random tapes `a^x (0 a b^y a^z)* 0 a b^c 1`
(281,549 left-end tapes, no halt) the run is back in this form after 1 pass in 83,419 excursions, but excursions
of up to 121 passes occur (pieces `b a^2 b` that persist).

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass
g++ -O2 -o one_pass one_pass.cpp && g++ -O2 -o one_step ../fourones/one_step.cpp
python3 word_class.py free 60000 1 && python3 word_class.py 60000 6 5
python3 learn_class.py 6 4 5 2 9 20000 8 101  # about 25 minutes
```

## One pass for all counts at once (24 December)

`c/pass/sympass.py` runs one pass on a tape whose run lengths are variables, and splits into cases where the course
depends on them (Z3 decides). It makes exact steps and two kinds of jumps, each justified by induction: over a whole
block `w^e`, and over a loop of rounds whose exponents change by constants. `R` at the end of a pattern stands for
any cells at all; a path that reads one of them ends as OPEN. So a pattern whose cases all end as NEXT is safe for
one pass for every value of its counts: no halt, and no birth of three 1s away from the left end. This is a computer
check that rests on the program and on Z3, not a formal proof. In `check` mode random values of the counts (0 to 40)
are compared with `one_pass`; nothing disagreed in any pattern below.

| pattern (counts are free and >= 0) | cases | result |
|---|---|---|
| `a^x 0 a b^y a^z 0 a R`, x even | 15 | safe |
| `a^x 0 a b^y a^z 0 a R`, x odd, z >= 1 | 258 | safe |
| `a^x 0 a b^y 0 a R`, x odd, y + (x-1)/2 odd | 32 | safe |
| `a^x 0 a b^y 0 a R`, x odd, y + (x-1)/2 even | 13 | 2 safe, 11 open (see below) |
| `a^x 0 a b^c 1` | 79 | safe |
| `0 a^2 b^m a^x 0 a R`, `a 0 a^2 b^m a^x 0 a R`, `0 a b^2 1 b^m a^x 0 a R`, `a 0 a b^2 1 b^m a^x 0 a R`, m >= 1 | 1 each | safe |
| `a^2 b a b^m a^x 0 a R` | 3 | safe |
| `a^2 b^m a^x 0 a b^y a^z 0 a R`, `a^2 b^3 1 b^m a^x 0 a b^y a^z 0 a R`, m, z >= 1 | | not finished in 50 s |
| control: `a^x 0 a^2 b^y 0 a b 1` | 143 | 4 cases with an unsafe birth, as in the simulator |

**One case is left for the standard head: the merge.** With x odd, no a behind the b's (z = 0) and y + (x-1)/2 even,
the sweep runs on across the separator into the next block. With the tail behind it, `a^x 0 a b^y 0 a b^c 1`, the
number of inner rounds has no bound: each inner round leaves a new block of 1s and of `01`s on the left and goes on
with about 3/4 of the count, for as long as the parities allow. So the case tree is infinite, and this is where the
dependence on c modulo 4, 16, ... comes from.

**The merge into the tail is safe.** `c/pass/cut_closure.py` cuts a pass into short pieces: a piece ends after its
second inner loop, or when a counted block on the left is used up. The configuration at the cut becomes a shape, in
which the counts are free again (below 4 they stay exact) and their relations are forgotten. Every new shape is run
the same way. For `a^x 0 a b^y 0 a b^c 1`, all x, y, c >= 0, the list ends: 1,473 shapes, about 100 seconds on 4
cores, and no piece halts or creates three 1s away from the left end. Every pass is a chain of such pieces, so this
pattern is safe for one pass, whatever the counts. It rests on the program and on Z3 like the table. A plain simulator
that shares no code with it started from random members of all the shapes: each reached the end of the pass safely
(7,850 members). As a control, the pattern with a known unsafe birth is flagged.

**A merge into one ordinary block is safe too (25 December).** For `a^x 0 a b^y 0 a b^w a^z 0 a b^c 1`, all counts >=
0, the list also ends, with finer shapes: 69,581 of them (the number varies a little with the order of the work), and
no piece halts or creates three 1s away from the left end. Counts below 6 had to stay exact (`-e 6`). With the limit 4
the program reported 90 dangers. One of them, followed back, needs exactly five copies of `01` where the piece before
always leaves four; "exactly 4" had become "4 or more". Away from the head, only the three-cell words may be blurred,
from two copies on (`-f 2`); blurring `10` and `01` there as well gives false dangers again. The run took about 2.5
hours on 4 cores (`tools/longrun`, job `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA-cut-closure-w3`, which keeps the
finished pieces). Checks: every cut of the 65,958 finished pieces leads to a finished shape; 313,420 random members of
the shapes, a part of them with counts above 100, all end the pass safely in a plain simulator; so do 1,200,000 random
tapes of the form itself, with counts up to 1,000.

**What is left for one pass** is a merge with two or more ordinary blocks behind it. For two to six blocks 27,584,000
random tapes were all safe (counts below 24 to 200, `z` up to 6), but for five or more blocks the statement is false.

## Tapes of the standard form can halt (25 December)

**The smallest one found** is `a^5 0 a 0 a b^5 0 a b 0 a b^2 a 0 a 0 a b^6 1` (74 cells, five blocks and the tail).
Started at its left end in state B, its first pass has an unsafe birth at step 1,425, and the machine halts after
2,399 steps, six left-end events later. `a^11 0 a b^3 0 a b^5 a^2 0 a b^5 0 a b^5 0 a b^2 a 0 a 0 a b^3 0 a b a^3 0 a
b^5 1` halts within its first pass, after 3,797 steps. Three programs agree on the births (`one_pass.cpp`,
`standard_tapes.cpp` and a plain Python loop), the last two on the halts.

**So no proof can rest on the form alone.** The grammar G and the class X above contain these tapes, so both have
halting members. A proof has to use which counts, or how many blocks, the run reaches. The run from blank tape is not
touched so far: its left-end tapes in the first 10^9 steps have at most two ordinary blocks in front of the tail.

**How it happens.** A merge that runs across a block `b^y` with y odd leaves a layer `1^4 0 0 a^(3(y-1)/2)` on the
left, so `b^5` leaves exactly six a's. A block that is converted leaves a layer `1^j a^P` with about 3j/2 a's or more,
but each time the head comes back it can take an a off, so P can become small ("a thin layer"). In 300,000 free tapes
with the layers `1^j a^P`, `1^4 0 0 a^(3m)`, `1^j a^P` (bottom to top) under a normal start, all 1,180 dangers had m =
2 in the middle and a thin layer with j = 2, 5 or 8 and P <= 4 on top. Thin layers with j = 2 above six a's do occur
in real passes, and there the births are found.

**How rare it is.** One pass from 40,634,000 random tapes with 2 to 11 blocks, `b^5` made more frequent: 34 unsafe
births. In the family `a^x 0 a b^y 0 a b^5 0 a b 0 a b^2 a 0 a 0 a b^c 1` with x odd from 5 to 23, y < 20, c < 40, 300
of 8,000 tapes have one in the first pass, and 201 halt within 300,000 steps. Without a's behind the b's (z = 0),
14,108,604 tapes with three to ten blocks and all combinations of small counts have none, but that is a matter of the
counts: `a^5 0 a b^2 0 a b^5 0 a b 0 a b 0 a b^5 0 a b^18 0 a b^2 1` has one and halts after 26,377 steps.

**What this leaves.** One could still hope that (A') one pass is safe with at most two ordinary blocks in front of the
tail (shown above for none and one) and (B') the run never has more. The next section shows that (B') is false.

## The run does build a third block (25 December)

**Blocks far out.** `c/pass/fast_run.py` runs the machine exactly with counts of any size and skips loops of rounds
and the main loops. From blank tape it reaches a tape length of about 10^649 cells in 500 seconds (409,440 passes and
1,330 skipped loops). The left-end tapes have at most two ordinary blocks until the tape is about 10^63 cells long.
There, at pass 39,600 of this count, the tape is `0 a b^3 a^7 0 a b a^N 0 a b^N a^N 0 a b^N 1` (N: large, different
numbers): **three ordinary blocks**. It happens in ten separate places up to 10^649, and never four.

**The step that adds a block.** For odd j, z >= 4 and any REST that is a row of standard segments and a tail, `0 a 0 a
b^(4j+1) a^z REST` becomes `0 a^10 0 a b a^((9j+1)/2) 0 a b^(j+1) a^(z-4) REST` after 9 passes, through the under-run
forms and the 67-step episode. It was exact in 400 of 400 tapes with counts of up to 25 digits, and is now proved in Lean for z >= 5 (`lean/AddBlock.lean`). REST
is not touched, so the step works in front of any number of blocks. All ten places start from such a tape. Blocks
disappear when an odd b-count is absorbed. Both depend on residues of large counts, and nothing seen here bounds their
number.

**No halt and no unsafe birth so far.** The run has no halt up to 10^649 cells, and three runs from random counts of
30 digits have none up to about 10^640 either; all three also reach three blocks, not four. The run from blank tape
was also watched for births up to 10^319 cells: 781, all of them the safe episode at the left end. The dangerous tapes
above need five blocks with small counts such as `b^5` next to each other, while the counts in these three-block tapes
are mostly huge, so this is no sign of a halt. But it rules out a proof by "never more than two blocks".

**How far to trust it.** The rule for skipping loops is not proved. The program agrees with a plain simulator on 1,200
random tapes, and on the run from blank tape up to 2·10^10 steps: 1,154 of its first 1,155 left-end tapes, four
skipped loops included, occur in the plain list in the same order (the other one is the third, a tape of 6 cells,
which the plain program does not list).

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass    # needs pip install z3-solver
g++ -O2 -o one_pass one_pass.cpp
python3 sympass.py check "a:x 0 a b:y a:z 0 a R" "x%2==1" "z>=1" 40     # about 10 seconds
python3 sections.py sweep; python3 sections.py return                   # about a minute
python3 cut_closure.py "a:x 0 a b:y 0 a b:c 1" -n 3                       # the merge into the tail, about two minutes on 4 cores
python3 cut_closure.py "a:x 0 a b:y 0 a b:w a:z 0 a b:c 1" -s 500 -e 6 -f 2 -t 20000 -c pieces.pkl     # one ordinary block: hours
g++ -O2 -o standard_tapes standard_tapes.cpp
echo 'x5 0 5 1 2a1 0 c6' | ./standard_tapes run 1000000                     # the smallest halting tape found
./standard_tapes search 1 100 14                                         # random tapes, one pass each: a few unsafe births
g++ -O2 -o one_step ../fourones/one_step.cpp && python3 fast_run.py plain   # the accelerated run against the plain one
python3 fast_run.py run 60; python3 fast_run.py rule 400                 # the third block (pass 39,600); the step that adds a block
```

## How likely is a halt? (27 December 2026)

`c/pass/fastrun.cpp` is the accelerated run of `fast_run.py` in C++, about 20 times as many passes per second. A count is a
shared large number plus a small offset, so a step costs the same for every size. It gives the same tapes as the plain simulator of `fast_run.py` on 2,000
random standard tapes (`check_fastrun.py`), and builds its third ordinary block at the same pass 39,600. The rule for skipping loops
is still not proved.

**The run from blank tape: no halt until the largest count has 43,733 binary digits**, a tape of about 10^13,165 cells
(8,356,608 passes, 520 s; `fast_run.py` had reached 10^649). All 32,066 births of three 1s are the safe episode at the left
end. The tapes never have more than three ordinary blocks; 7,818 of them have three.

**There is a second way out: a loop that grows for ever.** With no ordinary block the machine can lock into the tail loop of "The pass, decoded",
(x, c) -> (x+6, c+1) in seven passes. No count shrinks there, so nothing ends it: such a tape never halts. Tapes
`0 a^x 0 a b^c 1` with random x, c of exactly D digits, 10,000 each:

| D | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| end in this loop | 547 | 342 | 255 | 100 | 26 |

(within 60, 100, 200, 300 and 400 passes). The run from blank tape has had a tape without ordinary blocks 1,865,767 times and was not caught. The
share falls quickly with the size, because every round on the way into the loop needs the right parities.

**No random tape halted**: 0 of 163,000 tapes with 5 or 12 ordinary blocks and counts of 2, 3, 5 or 40 digits, over 14 million
passes, and none had an unsafe birth. The known halting tapes ("Tapes of the standard form can halt") have four or five
neighbouring blocks with small counts, such as `b^5`, `b`, `b^2 a`. So the program counts rows of neighbouring blocks `0 a b^y a^z` in which y and z
are all below 28:

| tapes | passes | one such block | two in a row | three in a row |
|---|---|---|---|---|
| 5 blocks, 2 digits | 3,583,819 | 267,326 | 5,143 | 113 |
| 5 blocks, 3 digits | 3,598,198 | 110,487 | 0 | 0 |
| 5 blocks, 5 digits | 2,399,971 | 73,405 | 0 | 0 |
| 12 blocks, 40 digits | 4,500,000 | 64,147 | 0 | 0 |
| the run from blank tape, to 2^6950 | 1,320,192 | 17,986 | 0 | 0 |

From three digits on, a small block always has large neighbours: the passes make small counts one at a time (`b^3 a^N`, `b a^N`,
`b^N a^z` while z runs down), and a second one next to it would need a large count to hit a small value exactly. The run from
blank tape also has at most three blocks. So a halt would need several coincidences whose chance falls like a power of the
size, and the size is now 10^13,165. Unless a halt can come about in a way not seen so far, it will not come.

**What a proof would need:** see the next section. The first guess, "from a tape in which no two neighbouring blocks are both small, a pass
leads to such a tape again", is false.

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass
g++ -O2 -march=native -o fastrun fastrun.cpp -lgmp
python3 check_fastrun.py                       # against the plain simulator, a few seconds
./fastrun run 520                              # from blank tape
./fastrun random 10000 3 4 0 200               # tapes without ordinary blocks: how many loop for ever
./fastrun random 60000 1 3 5 60                # five ordinary blocks, counts of 3 digits
```

## How a large block becomes small (27 December 2026)

A halt seems to need several small blocks side by side. Can they come together? Written here as `0 a b^y a^z`, a = `10`, b = `110`.

**Two small blocks that start apart can meet.** `shrink_rule.py meet`: the tape has the small blocks `b^5` and `b^2` with counts of 15 and 97
million between them. Two passes later they are neighbours, `... a^166968087 0 a b^2 a^2 0 a b^2`: everything between them has moved into the a's in
front. In 32,000 random tapes with large blocks and separated small ones about 1 in 1,000 does this within 40 passes. So "no two small
neighbours" is not kept from pass to pass, and a proof has to use more.

**The total is not lost.** A merge adds neighbouring blocks up in groups: each group, counted as 1.5 y + (a's in front of it), goes on whole, apart from a small constant. What
shrinks is only the share of the b's: a block can turn from `b^w` into `a^(9w/8) 0 a b^(w/4)`, and the a's are then used up by the main loop.

**The shrink rule** (measured here; the single pass behind it is proved, see the end of this section). Take a tape of the main loop, `a^(6j+4) 0 a b^j a^z` with z = 0 or 1, and behind it `0 a b^w a^v 0 a b^u ...` with v >= 8, where
j is much larger than w and w much larger than the rest. When `b^w` changes, one of three things happens:

| | what becomes of `b^w` | blocks behind it |
|---|---|---|
| w = 5 mod 8 | `a^g 0 a b^((w+3)/4) a^(v-4)`, g = (9w+11)/8 or (9w+27)/8 | all stay |
| any w | about a quarter of the b's (between 0.18 and 0.26 of w) | at least one is swallowed |
| any w | it is swallowed by the block before it | |

In 160,000 random tapes `b^w` shrank 11,123 times, 3,746 times by the first line, always with w = 5 mod 8, and 7,377 times by the second line, never
with w = 5 mod 8. No exception. (With v < 8 there are some.)

In the first line the new count (w+3)/4 is even, so the next shrink of that block is of the second kind. **A block therefore
swallows a block behind it at least at every second shrink**, as long as the gaps are 8 or more. A block of size w with M blocks behind it can shrink at most
about 2M+1 times, by about 4^(2M+1), before it is the last block of the tape. For it to become small while something is still left behind
it, w must be below about 4^(2M). The run from blank tape has never had more than three ordinary blocks, and its counts are now
about 4^21,866.

This explains why two small neighbours were never seen with large counts. It is not a proof that they never come:

- the rule as a whole, over many passes, is measured on random counts; proved is what one pass does to the block;
- gaps below 8 are not covered, and neither is a tape in which small blocks already stand near each other, as in `meet`;
- the last block can shrink without limit, and nothing here bounds the number of blocks. If each new block goes with a front that is a
  fixed factor larger, the number of blocks can grow like the logarithm of the size, the same order as the bound.

**Where the rule comes from** (`lean/Merge.lean`, kernel only, for all sizes and any tape behind). Only one kind of pass enters the block behind the
first segment: x odd (x = 2n+1), no a's left in the first segment, and y+n even. It runs the usual rounds a second time, inside itself, on that block, and the
count w decides how the inner rounds end. With x = 2m+15 and y+m+7 = 2Y+4 (this Y only fixes the size of the front) and a gap `a^v`:

| theorem | w | after the pass, behind the new front |
|---|---|---|
| `shrink_keep` | 8e+5, v >= 5 | `a^(9e+9) 0 a b^(2e+2) a^(v-4)`, everything behind it stays |
| `shrink_swallow` | 8e+9, v >= 5, next block `b^(u+2)` | `a^(9e+v+11) 0 a b^(u+2e+5)`: the next block is joined to it |
| `grow_keep` | 4d+7, v >= 2 | the block has become part of the front, whose count is 4d+9 larger; `a^(v-2)` and everything behind it stay |
| `merge_even` | 2c+2, any v | only the start of the inner pass: the block and its gap have become one run of a's in front of the next block |

So `shrink_keep` is the only way for a block to become small in such a pass and keep its gap. It leaves an even count, and `merge_even` says that the
next merge of an even block removes the gap behind it. Not proved: how the inner pass ends for even w, gaps below 5, and the
step from one pass to many. The three complete theorems were also compared with a direct simulation on 217 random tapes.

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass
python3 shrink_rule.py meet          # two separated small blocks become neighbours
python3 shrink_rule.py 2000          # the rule on random tapes, 20 seconds; "RUNS SEED", seeds 2 to 5 with 40,000 runs for the table
```

## How many blocks can there be? (27 December 2026)

The run from blank tape has never had more than three ordinary blocks. The first of them is the front, so there are at most two behind it, and one of
these is short-lived. Why so few?

**Extra blocks are even, and even blocks go at once.** `lean/AddBlock.lean` proves the step that adds a block, for all sizes and any tape R behind
(before, it was only tested): `0 a 0 a b^(8e+5) a^(z+5) R` leads to `0 a^10 0 a b a^(9e+5) 0 a b^(2e+2) a^(z+1) R`. It is `shrink_keep` behind a short
head. The new count 2e+2 is even, and by `merge_even` the next merge of an even block removes the gap behind it. So with large counts an extra block
appears, waits for one main loop and is swallowed. From random tapes `a^x 0 a b^y a^z 0 a b^c 1` with counts of 1, 2, 4 and 8 digits, an extra block appeared
109 times in 652,117 left-end tapes. In all 4,910 tapes that had one it was the only one, and its count was even (`shrink_rule.py extra`). A quick C++
version (not kept) looked at the main loops only: of 151 extra blocks followed to the end of the loop, all 151 were gone at the next one.

**But the form of the tape gives no bound of three.** `0 0 a^3 0 a b^16 a^2 0 a b^5 1` has nothing behind the front, and after 105 passes it has four ordinary blocks,
`0 a b^3 a^7 0 a b a^77 0 a b^18 a^5 0 a b^2 a^4 0 a b 1` (`shrink_rule.py four`; the head `0 a b^3 a^7` counts as one of them). Here a block with
an odd count, `b^5`, stands behind the front, so it is kept as `b^2` at the next merge while another one is added. Every such case we looked at needs a count that hits a small
value exactly, for example a front with z = 0 when the head is `a^2 b`. For the run from blank tape, whose counts have thousands of digits,
that is not to be expected, but nothing here excludes it.

So a proof cannot forget the counts and keep only the form of the tape and the parity of the extra block. It would have to show that such exact hits do not add up.

```sh
cd holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/c/pass
python3 shrink_rule.py four
for d in 1 2 4 8; do python3 shrink_rule.py extra 170 $d 1 & done; wait     # 3 minutes on 4 cores
```

## The main loop in Lean (27 December 2026)

`lean/MainLoop.lean` (kernel; axioms propext, Quot.sound) proves `main_loop`: from the left-end event
`0^inf B> 0 0 a^(6i+10) 0 a b^(i+1) a^(z+2) 0 a W` the machine reaches `0^inf B> 0 0 a^(6i+16) 0 a b^(i+2) a^z 0 a W`,
for all i, z and every tape W; `main_loops`: m turns at once (z+2m to z). One turn takes about 3x^2 steps and has
these parts, each a lemma:

- `s0`: from the event to the first trip (10x+194 steps for a^(x+8));
- `trip`, `trips`: going right the head turns the two words `a` next to it into a word `b` beyond them and walks back,
  leaving one more 1 at the left end; x/2 trips, by induction;
- `s2`: a short link (31 steps);
- `bwalk`: going right the head rewrites ten words `b` into fifteen words `a` (a shift rule on a 30-cell word, which
  is why the earlier attempt with words of up to 3 cells failed);
- `link1` ... `link9`: the rest of the b-block, by its residue r mod 10 (r is odd here: the block has 4i+7 words),
  and one word `a` of the z-block is used up;
- `uiter`, `uiters`: the second phase, three 1s at the left end become one word `b` per sweep, by induction;
- `fin`: the end, back at the next event, where `1 a^z` is `b a^(z-1)`.

`cycle` glues them for any b-block `3i+y+6 = 10q+r` with r odd, `main_loop` checks that y = i+1 gives (x+6, y+1, z-2).
Not proved: the transition phases between loops (z < 2), and anything about the halting pattern.

## The pass in Lean (27 December 2026)

Three more Lean files (kernel; axioms propext, Quot.sound) prove the rounds of "The pass, decoded" for any tape
around them, and the closed form of one pass built from them.

- `lean/Pass.lean`: `tripsL`, `uitersL`, the trips and the second-phase sweeps of the main loop with any tape `L` to
  the left of the block of 1s (what a nested pass needs).
- `lean/Rounds.lean`: with `EAT k r Y` = `L 1^k B> 0 a^r 0 a b^Y R` and `UNW k X Y` = `L 1^k C> 1 a^X 0 a b^Y R`,
  for all `L`, `R`: `eats` (j eat rounds), `close_round` (r = 2), `convE_round` and `convO_round` (r = 1, the b-block
  even or odd: `b^(2Y+4)` in front of `a^(z+3)` becomes `a^(3Y+10)`, and `b^(2Y+5) a^(z+3) 0 a b^(w+2)` becomes
  `a^(3Y+z+14) 0 a b^(w+3)`), and `unwinds` (three 1s become one b per round).
- `lean/AddBlock.lean`: `add_block`, the step that adds a block, see "How many blocks can there be?".
- `lean/Merge.lean`: what a pass does to the block behind the front, see "How a large block becomes small".
- `lean/PassForm.lean`: the pass from a left-end tape `0^inf B> 0 a^x 0 a b^y R`. `pass_even` (x = 2n+2, n >= 6),
  `pass_oddE` and `pass_oddO` (x = 2n+1, n >= 7, Y = y+n even or odd) give the next left-end tape with the counts
  of `c/pass/pass_model.py`: with k = n-4 (even) or n-5 (odd) = 3q+r, the b-count y+n+q+3 for even x, the new head
  `a^(3Y/2+4)` and segment (q+2, z-2) for even Y, the head `a^((3Y+7)/2+z)` and q+2 more b's in the next block for
  odd Y, and the head shortened, kept or preceded by a 0 for r = 0, 1, 2 (`LEA`, `LEB`, `unw_endA`, `unw_endB`).

Not covered in Lean: the short heads (x < 14), the heads `a^2 b^m a^x`, the tail as first block, and the nested
passes of the transitions.

## No halt in 10^20000 steps, in Lean (27 December 2026)

`lean/Long.lean` (kernel; in `check.sh`) turns the proved rules into a run for counts of any size, on the run-length tapes of `tools/lean/TM/RLE.lean`. A move is one of

- **jumps:** all turns of a main loop (`main_loops`), all eat rounds (`eats`), all unwind rounds (`unwinds`, `unwsX1`), at any depth of nesting;
- **five sweeps** over a whole run of equal words, for example D over `b^(2n)`, which becomes `a^(3n)`;
- one ordinary step.

Between moves the cells near the head are folded into runs again; every such rewriting is proved to keep the tape. The jumps count as 0 steps, so the bound comes from the
sweeps alone, and the true number of steps is larger. `lean/LongRun.lean` evaluates the run with compiled code (`native_decide`): from blank tape **no halt in the first 10^20000 steps**, in 10 minutes.
This goes past the end of the C++ run (`c/pass/fastrun.cpp`), whose skipping rule is not proved. It starts at blank tape and does not use the chain of the next section.

```sh
holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/lean/check_far.sh
```

## The run through loop 4 in Lean (27 December 2026)

`lean/RunLoops.lean` proves `through_loop4` (kernel; axioms propext, Quot.sound): from blank tape the machine reaches
the left-end event where loop 4 starts, `0^inf B> 0 0 a^10 0 a b a^3842 0 a b^854 1` (step 8,435,832,377), and then
the end of loop 4, `0^inf B> 0 0 a^11536 0 a b^1922 0 a b^854 1`, 1,921 turns later. So it does not halt in that
time, which is well past 10^10 steps. On the way it passes the start of loop 3 at step 501,539,030
(`through_loop3`: the end of loop 3, 616 turns later). This covers everything before loop 1 and the three irregular
transitions between loops.

The proof is a chain of 1,361 links, generated by `py/run_chain.py` from a trace of the run (`c/run_trace.cpp`: every
turn that ends a leftward run of at least 6 cells, 984,755 turns up to loop 4):

- 3 stretches of the main loop (`main_loops`: 39, 159 and 616 turns);
- runs of identical rounds: eat rounds (`eats`) and unwind rounds (`unwinds`, `unwsX1`), with whatever tape is to
  the left and right, including the nested passes of the transitions;
- single sweeps, each proved by `bbtools.symtm` on the concrete tape with its counts as numbers (a block of words 110
  is offered in pairs when the sweep converts it).

Transition 3 needs only 199 links, against about 500 for each of the first two: the long stretches of repeated rounds
cost one link each, whatever their length.

Each link ends on a tape written one way and the next link starts on the same tape written another way. They are
glued by comparing cells: `lean/RunLib.lean` writes tapes as lists of runs (`den`) and proves that two lists with the
same cells, up to trailing zeros, give the same tape (`den_congr`), which `decide +kernel` then checks by evaluation.
The 14 chain files are not committed: `lean/check_run.sh` regenerates them (about 7 minutes) and checks everything
(about 45 minutes without the build cache).

## Later

- Model the nested pass (Y even, z < 2) and the six under-run and episode head forms, so that `pass_model.py` covers
  every step; then the run is an exact map on (x, segments, c) and the counts that keep the halting pattern away can
  be stated as properties of that map.
- Prove the round rules for all exponents (each is one sweep with a fixed pattern), ideally in Lean.

## First look

Growth class **fixed/power** (left: power, exponent 0.274; right: fixed,
exponent 0.26). After 1,000,000,000 steps: 6,110 cells visited (4,198 left of the
start, 261 right), 3,396 ones.

- left, step 981,963,529: `C>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- left, step 999,322,348: `C>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `

## Pages

- [`pages/holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/explainer.html`](../../pages/holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/explainer.html)
- [`pages/holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/proof-status.html`](../../pages/holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/lean/check.sh
. /etc/profile.d/lean.sh && holdouts/1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/lean/check_run.sh    # the run through loop 4, ~50 min
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 6, runs from blank tape without a halt to 2.34·10^14 machine steps (exact; tape:
422,058 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(9,800,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA 6 1000000000000000 run.ck 300`.
