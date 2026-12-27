# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 130321. One of the six-state holdouts whose halting from blank tape is open (group G11).

Family **G11-X** (nested transfers between counters, `1RB---_0LC0RB`): this machine is the reference machine of the family.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | --- |
| B | 0LC | 0RB |
| C | 1RA | 1LD |
| D | 0RD | 1LE |
| E | 1LF | 0LA |
| F | 1LB | 0LE |


## Decided upstream (12 December 2026): never halts

[busycoq pull request 155](https://github.com/ccz181078/busycoq/pull/155) (FireflySentinel; upstream on 12 December 2026 as BB6 00d1ef0 `verify/Long56.v`, theorem `TM4.nonhalt`; rebuilt here: Coq 8.20.1, 36 s, closed under the global context) proves `nonhalt : ~ halts tm c0`.
Compiled here on 12 December 2026 (Coq 8.20.1, BB6 b1156ea, 15 s, closed under the global context, coqchk OK). The proof studies 'visits': the head enters a half-tape at its first cell and leaves one cell beyond it, having replaced the half-tape by another. Seven local rules reduce visits to longer half-tapes to visits to shorter ones. Written with the 4-cell letters D = 1100, o = 0110 and i = 0010, a visit acts as a binary increment on words over o and i, and a visit to D x is D followed by two visits to x. Each epoch of the run then becomes an explicit map on words, driven by an integer counter; the proof checks by computation that the first words keep the counter in a safe range, and proves an invariant on words (a fixed prefix and suffix with a linear balance condition) that the map preserves and that implies safety for all later epochs. All four machines FireflySentinel submitted on 11 December (pull requests 152 to 155) use this same method.


DeepMind's cryptids also proves it in Lean (pull request 105, merged 12 December 2026 as main d2b8e4c: `BusyBeaver/BB6/NonHalt/M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE.lean`, theorem `is_not_halt`), a second, independent formal proof. Compiled here on 24 December 2026 with Lean 4.35.0-rc4 at their main b4d84c3: `is_not_halt` rests only on `propext`, `Classical.choice` and `Quot.sound`, and the transition table is this machine's.

## What it does

Read the tape as words: `a` = `1000`, `b` = `1100`, `c` = `1110`, `d` = `10`, `e` = `110`, `f` = `100`, `g` = `11110`,
`i` = `11000`. `a`/`b` are the digits 0/1 of counters counting down, `b`/`c` the digits 0/1 of counters counting up.

- **The engine.** Most of the time the tape is `L · i e x i d · R`: `L` (digits `a`/`b`, highest on the left, `x` its
  lowest digit) and `R` (digits `b`/`c`, lowest on the left). Each visit of the head to the engine takes 1 from `L` and
  adds 1 to `R` (reference machine, from step 9,937,953: `L` = …bbb·b, bbb·a, bba·b, bba·a, … while `R` = bbb, cbb, bcb,
  ccb, …). `R` continues past separators (`e c g b e g`, `e c g`) that the carries cross: three pieces, 3 + 10 + 7 digits.
- **Epochs.** The head reaches the right end with a burst of 45–61 new cells at steps 50,631; 4,943,138; 66,904,148;
  591,307,944; 2,120,776,816; 7,329,720,424 (widths 127, 183, 244, 297, 366, 427; 516 at 10^11 steps). Each epoch
  then visits the left end, the right end and the left end once more. At each epoch start the middle of the tape holds
  one more counter (`i`; `ieai bbb eaibei`; `ibebabaabieiebbibei bbbb eibei`; …) before the fixed tail
  `bbbbbbbbbb e b i bbbbbbb ee i^k`, k = 5, 6, 7, …: nested loops, one level deeper per epoch.
- **Where it can halt.** Only in A reading 1 (A entered from C0 = 1RA and E1 = 0LA). No transition is
  rare (each at least 2.6·10^7 uses in 10^9 steps).

The twin `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` has the same tape as this machine at every one of the 34 end-of-tape records of the first 1.5·10^9
steps (it is about 5% faster).

## The epoch recursion, decoded (5 December 2026)

The whole run is a short recursive program, the same for both twins; every rule of it is a Lean theorem
(`lean/Visits.lean`, kernel only, for both machines).

**The program.** Read the tape from the head leftward (the machine's tape mirrored), starting at the cell where a
top-level visit starts. A *visit* `V(S)` is the run from the head on the first cell of `S` in state F (E in the twin)
until it first steps right of that cell; it always ends in state B. From step 48 (52 in the twin) the run is

    S_4 = 0011100,   S_(k+1) = 0 · V(S_k)          (theorem round_top; the right end is always 0111)

and V is given by seven window rules (theorems `r1` ... `r7`):

    R1 V(01 S)      = 00 S                     R5 V(00110 S)   = 01100 V(S)
    R2 V(000 S)     = 011 S                    R6 V(0011100 S) = 0110110 V(S)
    R3 V(0010 S)    = 0110 V(S)                R7 V(1101100 S) = 1100 V(110 V(S))
    R4 V(1100 S)    = 1100 V(V(S))

R1 and R3 make `0110` and `0010` the digits 0 and 1 of a binary counter, lowest digit first: a visit adds one.
R4 makes `1100` a *doubler*: n visits of `1100 S` are 2n visits of `S`. R5, R6 and R7 are the places where the words
are not aligned on four cells: they pass a visit on and shift the alignment of what follows by one or three cells.
R7 corrects the seventh rule of the earlier list (`V(11011000110 S) = 11001100011 S` is the special case
`S = 0110 S'`); the general rule needs two nested visits, the second on `110` followed by the result of the first.
A visit meets a window outside the seven rules only if it starts on `10`, `111`, `1101` (not followed by `100`),
`001111` or `0011101`; the machine halts on several of these (`111` at once), and none occurs in the run below.

`py/vx.py` runs this program with the visits batched (n visits of a digit or a doubler cost one step of the program),
with the machine's step count. Against direct simulation (`c/topdump.c`, `c/runto.c`) it gives the same tape and the
same step at all 32 top visits up to 1.1·10^9 steps and the same configuration at round 44 (step 11,580,552,882;
10,971,051,402 in the twin). It reaches round 124 (1.2·10^352 steps) in 9 s and round 148 (about 10^1099 steps) in
95 s, with no window outside the rules. (The earlier visit engine `zvis` went further, to top visit 208.)

**Both twins run the same program.** The seven rules, the round law and `S_4` are the same words for both machines
(only the step costs differ: 3 5 12 23 12 22 33 per rule and 10 per round here, 3 5 10 23 14 20 33 and 12 in the
twin). So the two runs have the same tape at every round for as long as the rules apply, and the twin's step count
over this one's tends to 18/19 (0.9473684210526315 at round 80, to all 16 digits shown).

**The level map.** Each round adds one cell at the front, and the words `00110` at the front are transparent:
by R5, `0 · V(00110 X) = 00110 · 0 · V(X)`, so with `Φ(X) = 0 · V(X)`, `Φ(00110 X) = 00110 Φ(X)`. Strip them and
write `X_k` for what is left. Then the run is periodic with period four rounds (an *epoch*) at the front:

| round | X starts with | rule at the front | what happens |
|---|---|---|---|
| 4e | `0011100 (1100)^8 …` | R6 | one visit goes down the doublers; one more `00110` splits off at the front, X becomes `110 V(…)`; a long round |
| 4e+1 | `110 (1100)^8 …` | R7 | the `110` runs down the doublers, `V(110 D^k S) = D^k V(110 V^(2^k-1)(S))` (D = `1100`); a long round |
| 4e+2 | `0 (1100)^9 …` | R1 | a short round (193 steps) |
| 4e+3 | `000 100 (1100)^8 …` | R2 | a short round; after it the front is `0011100 (1100)^8 …` again |

So `Φ^4(X_e) = 00110 · X_(e+1)` is the epoch-to-epoch map, and the prefix count is the epoch number minus one (the
"fixed tail i^k" of the reading above, one level more per epoch). Behind this front the tape is a counter of digits
and doublers. Every visit that arrives at a cell in an epoch is a carry: a doubler doubles the number that passes,
a digit halves it. Writing h(x) for log2 of the number of visits that cell x receives in an epoch, h goes up by one
at each doubler and down by one at each digit; it is the "level" of the cell. From epoch 9 on (checked to epoch 29), the front sends the
same packet of visits into the tape every epoch (the counts entering the cells after the front are identical from
epoch to epoch), so the front part of the tape is the same at the start of every later epoch, the part that is the
same grows (`py/epochs.py`), and only the part behind it changes:

| epoch | step (this machine) | tape cells | `00110` words | max h | front unchanged since the last epoch |
|---|---|---|---|---|---|
| 8 | 125,746,738 | 248 | 7 | 20 | 94 cells |
| 12 | 6.28·10^11 | 524 | 11 | 32 | 230 |
| 16 | 1.63·10^23 | 1,192 | 15 | 70 | 354 |
| 20 | 5.91·10^52 | 2,876 | 19 | 168 | 1,086 |
| 24 | 3.22·10^98 | 6,216 | 23 | 320 | 2,514 |
| 28 | 9.69·10^203 | 13,100 | 27 | 670 | 4,750 |
| 31 | 1.18·10^352 | 23,347 | 30 | 1,161 | 7,702 |

The tape grows by a factor of about 1.22 per epoch (about 5% per round), the highest level is about 5% of the tape
length, and an epoch takes about 2^(max h) steps, so the step count is doubly exponential in the number of epochs.
These are the "nested loops one level deeper each epoch": a level is a doubler more than digits on the way down.

**Where a halt would have to come from.** Only from a visit that starts on one of the windows outside the rules.
The front of the tape is fixed, so such a window would have to appear in the part behind the frozen front, where
the misaligned words of R5–R7 travel down the counter. Settling the question means finding a set of tapes, closed
under the program, that avoids those windows.

## The transfer engine, third round

An engine visit (event) is the head in state A on the 0 of `d` = `10` in `L' i e x i d R` (cell −129 in the
transfer phase). Words: `a` = `1000`, `b` = `1100`, `c` = `1110`, `i` = `11000`, `e` = `110`, `g` = `11110`, and
two more digit words of the left counter, `z` = `0000` and `v` = `0100`.

- **The rule** (`lean/Events.lean`, 12 theorems, kernel, every size; `py/events.py`):
  - left: x = b → a; or x = a → b with a borrow over m digits `a` (they become `b`), stopped by the first other
    digit, which drops one step: b → a, z → b, v → z. So the left digits are v, z, b, a = 3, 2, 1, 0 in a binary
    counter that may hold digits 2 and 3 (fresh digits come as v); borrowing from an a gives a b, as in binary.
  - right: +1, lowest digit first, b = 0 and c = 1, with the carry crossing the separators S1 = `e c g b e g` and
    S2 = `e c g c` unchanged: `c^k b` → `b^k c`, `c^j S1 c^k b` → `b^j S1 b^k c`, `c^j S1 c^h S2 c^k b` → `b^j S1 b^h S2 b^k c`.
  - steps: x = b: 14k + 50; x = a: 14k + 12m + 100 (+2 for z); across S1 +152; across S1 and S2 +266 + 14h.
- **Coverage** (`python3 py/events.py --coverage 1000000000`): from step 9,932,925 to 126,682,235 the engine is
  visited 1,023,987 times, all at cell −129, and all but 21 visits are instances of the theorems (b_r 511,993,
  ab_r 383,991, ab_s1 127,843, ab_s2 117, az_s1 18, av_r 2, av_s1 2). A borrow that reaches the left end reads the
  blank cells as `z` digits: `a^4` at the end becomes `b^5`, the left counter restarts one digit longer.
- **The right counter shrinks.** It has 19 digits (3 + 10 + 6). The 21 uncovered visits are its overflows, at visit
  499,692 (so it started at 24,596) and then after 2^18, 2^17, …, 16, 8, 8, 4, 2, 1 more visits: each overflow runs
  the carry to the right end (the first is the epoch at step 66,904,148) and leaves the counter a digit shorter, and
  the phase ends at visit 1,023,987 (step 126,682,235), when no digit is left.
- **The next level.** After the phase the engine is one level deeper. At step 3·10^8 the tape reads
  `L1 i b e L2 i e i e x y d R` with L1 = `baababaaababa`, L2 = `aaaabb`: at each visit (every 50–310 steps) the
  two-digit counter `x y` counts down (bb, ab, ba, aa), L2 drops by one every fourth visit, and the right counter, now
  with a one-digit piece in front (`b`/`c` `e g` …), counts up. So an epoch is a transfer in which the left counter
  is itself fed by a slower counter, one more level per epoch. These rules are not yet proved.

## One visit function, shared by four machines (14 November 2026)

A *visit* of F at cell q is the run from the head arriving at q in state F until it first reaches q-1. On
the mirrored tape (read right to left) it is a function V of the half tape from q on, and in the run from blank tape it only ever uses seven window
rules (found by `zvis`, which derives them by local simulation and checks the tape against direct simulation):

    V(0 1 S)     = 0 0 S                  V(0 0 0 S)       = 0 1 1 S
    V(0 0 1 0 S) = 0 1 1 0 V(S)           V(0 0 1 1 0 S)   = 0 1 1 0 0 V(S)       V(0 0 1 1 1 0 0 S) = 0 1 1 0 1 1 0 V(S)
    V(1 1 0 0 S) = 1 1 0 0 V(V(S))        V(1 1 0 1 1 0 0 0 1 1 0 S) = 1 1 0 0 1 1 0 0 0 1 1 S

The same seven rules, for the same windows, come out for 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE, 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE and 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA
(mirrored for the two machines starting `1RB---_0LC0RB`). The two pairs differ only in what happens between visits at
the end of the tape. `1100` is a *doubler* (a visit that crosses it becomes two), as `1010` is for
[1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF](../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md); the tape is runs of `1100` separated by `0110` and a few other words, with a prefix that
settles and an irregular tail.

**Words (second pass).** Cut into 4-cell words, the mirrored tape is almost only `1100`, `0110` and `0010`.
On these the seven rules are the same counter as for [1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF](../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md): `V(0110 W) = 0010 W`,
`V(0010 W) = 0110 V(W)`, `V(1100 W) = 1100 V(V(W))`: digits 0 and 1 and a doubler. The other rules are the
misaligned cases, the defects of that machine. A run-compressed tape would not help the simulation: only a fifth of the
cells are in runs of four or more equal words (the longest run is 15 words); the digits are irregular.

Run: `zvis m:1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE F1B - run 0 1200` reaches top visit 208 in 20 minutes with no halt; the tape is then 1,453,185 cells
long and the visit counts reach 70,542 bits. The tape grows by about 5% per top visit, so this engine cannot go much
further; a tape kept as runs would be needed. Not decoded: the rule for one top visit, and which windows would halt.

## The counter behind the frozen front (6 December 2026)

From round 24 on, the tape of the recursive program at round 4e is `(00110)^(e-1) F0 X_e`, where the 90-cell front
`F0 = 0011100 (1100)^8 0110 01 (0110)^11 0` never changes and `X_e` is a word of the tokens `a = 0110`, `b = 0010`
(digits) and `D = 1100` (doublers). During an epoch the front touches `X` in only a few ways (`py/epochmap.py --iface E`):

- In round 4e it makes 1024, 512, ..., 2, 1 visits at the first cell of `X` (2047 in all), then 2 and 124928 visits
  at its second cell.
- In round 4e+1 it makes 65536, 32768, ..., 2048 visits at the second cell.
- Between those calls it reads only the first cell of `X`, which is always 0. Rounds 4e+2 and 4e+3 do not touch `X`.

So the counter follows its own **epoch map**: `X_(e+1) = V^253954( tail( V^2047(X_e) ) )`, where `tail` drops the
first cell. `python3 py/epochmap.py 7 29` checks the map against the recursive program for epochs 7 to 29. The
counter is 15,539 cells long at epoch 29. The program is the same for the twin
`1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`, so the map is too.

**One-junction lemma** (checked by a finite closure, `MODE=110 KMAX=2 python3 py/junctions.py`, and the same for `000`, `001`, `011`). Take a tape `N j Y`, where
`N` and `Y` are token words and the junction `j` is one of `000`, `001`, `011`, `110`. Every visit maps such a tape to
another tape of the same kind, and none of them meets a halt window. The open part is quantitative. `tail` creates a
new junction every epoch, and the abstractions tried so far cannot show that the old junction has been flushed to the
end of `X` before the next one is made. Tapes with two junctions can reach a window.

## The epoch in Lean: non-halting reduced to one counter lemma (7 December 2026)

Kernel only, no `native_decide`, for both twins (`lean/Epoch.lean`, `lean/EpochRun.lean`, `lean/Counter.lean`).

- **Batched symbolic evaluator.** `ev` runs `n` visits on a tape `w . T k`, where `w` is a concrete word in front of
  the `k`-th tape of a sequence `T`. It batches the rules: a doubler turns `n` visits into `2n`, a digit turns them
  into `n/2`. `ev_sound` proves it correct whenever the tapes `T k` form a chain of visits.
- **Epoch lemma** (`epoch`). Let `F = 0011100 (1100)^8 0110 01 (0110)^11 0`. For every tape `B`, four rounds take
  `(00110)^m F B` to `(00110)^(m+1) F B'`. Here `B'` comes from `B` by 2047 visits, then one visit of `110 . B_2047`
  that leaves `1100 . Z`, then 253952 visits of `Z` (`Epoch B B'`). The proof runs `ev` on `F` with a symbolic
  counter, in the kernel (`front_run`). The front never reads the counter except through those visits. This is the
  epoch map of the section above, proved for every counter.
- **Base** (`base`, `base12`). The same evaluator, with no symbolic part, runs the rounds from top visit 4 to top
  visit 28 and to top visit 48 (epoch 12). At top visit 48 the tape is `(00110)^11 F B12`.
- **Reduction** (`not_halts_of_inv`, `not_halts_of_counter_lemma`). Take a property of the counter that holds at
  some reached epoch and is kept by `Epoch` (the epoch's visits exist and the result has the property). Then the
  machine never halts. The property used is `InvStar`, found by the window-avoidance work on this machine. The
  counter is `P f I`, where `P` is a fixed 40-token prefix. Every prefix of `P f` has excess (digits minus doublers)
  at most 1, and `P f` has excess 0. `I` is `iooiiiiiiiiiioiii` or `oooiiiiiiiiiioiii`. Finally `S(P f) <= 9`, where `S` sums `2^e` over the
  tokens and `e` is the excess before the token. A carry reaches excess `e` about once per `2^e` visits, so `S`
  bounds the widget's walk. `S` is 8.262 at epoch 12 and 8.245 from epoch 14 on. `B12` has this shape.
  `CounterLemma` (InvStar is kept) is the whole open part. A weaker property, "excess 17 with every proper prefix at
  most 16", is not kept. For `P o^19 i^5 D o o`, the junction made by the epoch's `110` visit needs 262,154 visits
  to flush, more than the 253,952 available.
- **The counter lemma as a computation** (`lean/Pure.lean`, `lean/CounterEv.lean`). `inc n w` is what `n` visits do
  to a pure counter `w`, proved (`inc_sound`); visits never change which tokens are doublers (`inc_shape`).
  `evEpoch` runs the counter's epoch with the evaluator (2047 visits, the `110` visit, 253952 visits). `evEpoch_sound`
  turns a successful run into `Epoch`, and on the real counter it takes epoch 12 to epoch 13 (`evEpoch_B12`, kernel).
  `counterLemma_of_ev` reduces `CounterLemma` to `CounterLemmaEv`. That statement says: for every fraction part `f`
  and both integer parts, `evEpoch` succeeds and returns a word of the same shape. It concerns one terminating
  function only.
- **Toward the counter lemma.** `phase1` (`lean/Pure.lean`) proves the first part of the epoch for every counter
  `Pre f I` of the shape. The 2047 visits turn the first token of `Pre` into `i` and leave `f` unchanged, because the
  count reaching `f` is a multiple of `2^9`, so halving never meets an odd count. They pass exactly 2046 visits to `I`.
  `lean/Widget.lean` has the visit rules for a widget in front of a token. The open part is the widget's walk through
  `f` (the wave) and the visits after it.
- **The widget walk** (`lean/Walk.lean`). Here the tape is a pure word on the new grid, then possibly a widget and
  an old-grid pure word. `vis`, `wstep` and `uvis` compute `m` visits on such a tape at token level. They pass
  through the pure part like a counter and apply the widget rules at the widget. `walk_sound` proves all three
  against the machine. On the real run they take epoch 12 to epoch 13 (`walk_B12`, kernel). With the window-avoidance
  analysis (value accounting: a widget needs at most 3 carries per token, and a carry reaches excess `e` about once
  per `2^e` visits), the open counter lemma has two parts. First, `vis` flushes the widget for every counter of the
  shape (measured: at most `4 S + 4200` visits, against 253,952). Second, the result has the shape again, with
  `S <= 9`. That second part is only measured: `S` returns to about 8.25 in every test.
- **No one-epoch invariant found yet.** `InvStar` is not closed in one epoch. For example, `f = D^20 o^28` puts a
  doubler in the top for one epoch, and the next epoch brings the real shape back. Every other one-epoch candidate
  tried also leaks. So `EpochRun.lean` also proves `not_halts_of_inv'`, where the property only has to come back after
  some number of epochs. `Counter.lean` states two-epoch candidates. `CounterLemmaK` uses `InvStar`. `CounterLemma2`
  uses `InvC 2000`: the counter is pure, starts with `Pre`, has excess 17 with every prefix at most 17, and `S` without
  the top 17 tokens is at most 2000. Without the prefix bound it fails: a doubler in the top lets the excess reach 18
  and the widget then needs 794,890 visits. With the bound, in adversarial searches the worst `S` after two epochs is
  78, and the slowest widget crossing found takes 206,090 visits out of 253,952. `CounterLemmaK` is open;
  `CounterLemma2` is false (next section).

## The epoch's widget walk, solved for its doubler pattern (8 December 2026)

Tokens `D` = `1100`, `o` = `0110`, `i` = `0010`. In an epoch the counter `W` gets 2047 visits (giving `X`, which starts
with `i`), then the `110` visit leaves the widget `011` in front of the rest of `X`, and 253,952 visits walk the
widget over it (`lean/Walk.lean`). `py/conv.py` copies that walk at token level.

- **The conversion automaton** (`lean/Conv.lean`, kernel only, both twins). Run `m := 0` over `X`. A doubler sets
  `m := 2m + 1`. A digit with bit `b` sets `m := (b + m) / 2`. It becomes a doubler of the new counter if `b + m` is
  even, and stays a digit if `b + m` is odd. After `X`, the pending `m` is written as digits, and with `m = 0` from
  there on each `o` becomes a doubler and each `i` stays a digit (`patE`). `walk_pattern`: whenever the walk ends in
  a pure counter, its doubler pattern is `patE 0 X` followed by digits. `epoch_pattern` packages this with the
  epoch's three parts: the result is `Epoch W W'`.
  Why it holds: the widget consumes the old tokens one by one, either in state `001` (it writes a digit) or in a
  `110` sweep (it writes a doubler). It is in state `001` before token `j + 1` exactly when token `j` was a digit
  whose bit, at that moment, is 1. The only writes into the part not yet consumed are single carries right after
  each doubler (`001 D S` and `U(D S)` both visit `S` once). So that part is always `inc m (X.drop j)`.
- **Length and value of the epoch** (`python3 py/conv.py check`, measured on 300 counters, not proved). The new
  index where each widget step happens follows from the same automaton. Let `C` be the sum of 2^(new excess) over
  the widget steps, and `Post` the same sum over the post-carries of `U(o S) = D V(U S)`. The walk ends within
  `C + Cap + 1` visits, where `Cap` is the sum of 2^excess over the new digits. The new value is
  `Val(W') = 122880 - C + Post + 2^e` when `W'` has excess 17. Here `Val` sums `bit * 2^(excess before)` over the
  digits, and `e` is the excess where blank tape was first written. On the real run `C` is about 7 (almost all
  of it inside `Pre`), so the value stays at 122873 plus small deep sums.
- **`CounterLemma2` is false** (`lean/Counterex.lean`, kernel). `wbad = Pre o^10 o^9 i^6 D o` satisfies
  `invC 2000`. The computed epoch takes it to a tape that is not a pure counter (`epoch_wbad`, `not_invC_B1`). The
  token-level walk and `py/vx.py` show it is still impure after epochs 2 and 3, and pure again after epoch 4, with
  no halt. The reason is the automaton: with a doubler in the top, the new counter can climb to excess 16-17 twice,
  and each widget step there costs about 2^16 visits. With the bound "every prefix at most 17", a top can cost up
  to about 2^19 visits. On the real run, every epoch from 12 to 29 ends its walk after 8 visits. The new excess after
  `Pre` never exceeds -8, because many digits of the active zone turn into doublers.

## Why the deep middle resists an invariant (8 December 2026)

`python3 py/conv.py deep 33` measures the real run. A proof that every epoch's walk finishes in time needs one
thing in the end: the counter keeps a long, deep middle. That depends on parities of numbers with hundreds of
digits, which is the kind of question the Cryptids and Antihydra pose.

- **The top is fine once the value is fixed.** The counter's value is 122873 + d, with d = 0.0068659064953046...
  from epoch 19 on, in binary 0.00000001110000011111011011... Phase 1 adds 2047. The final digits of the counter
  then hold 124920 + d, and its bits from weight -8 to 16 are fixed and contain 12 zeros. Each zero is a digit
  that becomes a doubler, and that lowers the new excess of everything after it by 2. So with one more conversion
  anywhere below, the top 25 tokens get new excess at most -8, and the walk crosses them cheaply. The value stays
  fixed as long as the sums `C` and `Post` outside `Pre` are tiny, which holds whenever the middle is deep.
- **The depth comes from the middle, not from the top.** Let `L` be the length of the counter's final run of
  digits. Let `z_R` be the conversions inside that run, and `c_H` the conversions between `Pre` and the run. Then
  the next run has length exactly `L' = 2(c_H + z_R) + 4` in every epoch from 12 to 33. This follows from the total
  excess staying 17. The run's bits are the binary digits of the value, and those are 57% ones, so `z_R` is only
  about 0.42 L. With `c_H = 0` the run would shrink by about 0.84 each epoch, until the middle is no longer deep
  and the value is no longer fixed. The real run grows by about 1.2 per epoch only because `c_H` is about 0.17 to
  0.22 L.
- **`c_H` has no visible structure.** A conversion in the middle happens where `b + m` is even. Here `m` is the
  carry count of the automaton, which at the start of the final run has hundreds of digits (about 2^2700 at
  epoch 30). The counter converges to a fixed infinite word: the first 3,912 of 8,449 tokens at epoch 33 already
  equal epoch 34's. From token 200 on that word uses only `D` and `o` (one third `o`). Its factor counts, 52, 435
  and 1,705 for lengths 6, 10 and 14, grow like 2^(0.8 n), so it is not a morphic word with an easy description.
- **What a proof would need.** A lower bound of about L/10 on `c_H` in every epoch, that is, on how often a carry
  of hundreds of digits is even at given positions. No invariant built only from the value's digits can replace it:
  with the middle adversarial (`c_H = 0`), the depth bound shrinks by a constant factor each epoch. Heuristically,
  a halt needs these parities to fail for about L tokens in a row, with L at least 1,800 and growing by 20% per
  epoch, so the halting odds are negligible. A proof is not in sight.

## Status

Open. Lean, kernel only: the seven visit rules, the round law and the start of the run (`lean/Visits.lean`); the halting configurations and 10^4 steps (`lean/Blank.lean`), the sweeps of the run
and one transfer step (`event_b`) (`lean/Rules.lean`). Every engine visit of the transfer phase, for every size, 12 theorems (`lean/Events.lean`). `native_decide`: 10^7 steps. C: no halt in 10^11 steps.
Also kernel: the epoch lemma, the run to top visit 28, and non-halting from one counter lemma (`lean/Epoch.lean`,
`lean/EpochRun.lean`, `lean/Counter.lean`, section above). The counter lemma is open.

## Next steps

The epoch is now a recursive program, and behind the frozen front it is a counter with its own epoch map (above).
Next: show that the epoch map never offers a visit one of the windows `10`, `111`, `1101` (not followed by `100`),
`001111`, `0011101`. The way in is to prove that each epoch's junction reaches the end of the counter before `tail` makes
the next one; the one-junction lemma then covers everything else.
The exact target is a property of the counter kept by the epoch (`not_halts_of_inv'` in `lean/EpochRun.lean`).
Bounds on `S` and on the top's excess are not enough (`Counterex.lean`). The conversion automaton (`lean/Conv.lean`)
gives the new doubler pattern exactly. The remaining gap is the deep middle: a proof needs a lower bound on the
conversions there in every epoch, and those are parities of huge carry counts (section above), so this machine is
probably Cryptid-like.

## Scripts

`py/vx.py` runs the recursive program of the epoch section (`python3 py/vx.py 1 124`; `--check FILE` compares with
the top visits of a direct run written by `c/topdump.c`, as `./topdump MACHINE 1100000000 F > tops.txt`;
`c/runto.c` prints the configuration at a given step). `py/epochs.py N` prints the epoch table for both twins.
`py/epochmap.py` checks the counter's epoch map (`--iface E` prints the front's calls into the counter).
`py/junctions.py` is the junction calculus (one-junction lemma).
`py/conv.py` is the token-level widget walk and the conversion automaton (`check`: pattern and value formula on
random counters; `bad`: the `InvC 2000` counterexample; `real E`: the real run's epochs; `deep E`: the final run's
length recursion, the limit word and the value's binary digits).
`py/visits_lean.py MACHINE NAMESPACE OUT` writes `lean/Visits.lean`.
`py/events.py` writes `lean/Events.lean` (`--coverage STEPS [SHOW]`: every engine visit of the run against the rules, with `c/xdump.c`).
`py/rules.py` writes `lean/Rules.lean`; `py/g11rules.py` (shared by the batch) generates the rule files. The C tools
of the batch are in `c/` here (`gcc -O2 -o X X.c`): `raw.c` (the tape at every end-of-tape record), `snap.c` and
`every.c` (snapshots), `hist.c`/`hist2.c` (where the head turns), `chg.c` (change counts per cell), `ymax.c`, `usage.c`,
`trlog.c`, `lockstep.c`, `longrun.c`.


## First look

Growth class **exp/exp** (left: exp, exponent 0.084; right: exp,
exponent 0.047). After 1,000,000,000 steps: 302 cells visited (264 left of the
start, 32 right), 185 ones.

- left, step 614,357,513: `D>0 1 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^4 0 1^2 0^2 1^2 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^3 0 1^4 0 1^2 0 1^4 0 1^2 0 1^3 0 1^3 0 1^4 0 1^3 0 1^2 0 1^4 0 1^3 0 1^3 0 1^2 0^2 1^2 0^2 1^2 0 1^4 0 1^3 0 1^2 0 1^4 0 1^2 0^2 1^3 0 1^2 0^2 1^3 0 1^3 0 `
- right, step 591,307,947: `1 0^3 1 0^3 1 0^3 1^2 0^2 1^2 0^2 1 0^3 1 0^3 1 0^3 1 0^3 1 0^3 1^2 0^2 1^2 0^2 1 0^3 1 0^3 1^2 0^3 1^2 0^2 1^2 0 1^2 0^2 1 0^3 1^2 0^2 1 0^3 1 0^3 1^2 0^2 1^2 0^3 1^2 0 1^2 0^3 1^2 0 1^2 0^2 1^2 0^2 1^2 0^3 1^2 0^2 1^2 0 1^2 0^3 1^2 0^2 1^2 0^2 1^2 0^2 1^2 0^2 1^2 0 1^2 0^3 1^2 0^2 1^2 0 1^2 0^3 1^`

## Pages

- [`pages/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/explainer.html`](../../pages/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/explainer.html)
- [`pages/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/proof-status.html`](../../pages/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`](../1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/README.md): 8,947,615 configurations, the last at step 10,000,000 here and step 9,474,108 there

<!-- end of related machines -->
