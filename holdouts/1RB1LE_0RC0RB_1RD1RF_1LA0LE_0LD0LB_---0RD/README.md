# 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD

bbchallenge id 65208. One of the six-state holdouts whose halting from blank tape is open. Its run looks chaotic on a tape that grows roughly logarithmically.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LE |
| B | 0RC | 0RB |
| C | 1RD | 1RF |
| D | 1LA | 0LE |
| E | 0LD | 0LB |
| F | --- | 0RD |

## Status

Open. Proved in Lean (kernel): the halting configurations and the first 10,000 steps (`lean/Blank.lean`, 10^7 with
`native_decide`); the run-length frame map of `bbtools.listframe` for the first 10^6 frames (`lean/Frames.lean`,
`native_decide`, with `no_halt_of_total`: if the frame map is defined forever, the machine never halts); and the
law of the counter at the right end for every size (`lean/Odometer.lean`, below). Lean also follows 121 rounds of the
run, with no halt in the first 10^8,980 steps (`lean/HalvesFar.lean`, `native_decide`). C: no halt in 30,000,000,000 steps.

## What it does

The right part of the tape is a chain of counters, each counting the overflows of the one before it; the crossing
profile, the number of times the head moves from each cell to the next one (`c/cross.c`, 10^9 steps, cells -174 to
398), shows them as stretches of constant ratio:

| cells at 10^9 steps | crossings | part |
|---|---|---|
| 355 to 398 | ×1/3 every 4 cells going right (172,414 at 355 … 57,470 at 359 … 1 at 398) | the **odometer**, base 3, 4-cell digits (proved) |
| 319 to 354 | ×2 every 6 cells going right (13,xxx at 331-336, 26,xxx at 337-342, 51,7xx at 343-348, 103,4xx at 349-354) | a binary counter with 6-cell digits (observed) |
| 302 to 318 | ×1/3 every 4 cells going right (370,307 at 302 … 13,730 at 314) | another base-3 stretch (observed) |
| -174 to 302 | up to about 10 million, several bumps | the left end and the first part of the word (next section) |

**The odometer (proved).** Read the cells right of its low end four at a time: `0111` = 0, `0000` = 1, `0110` = 2
(lowest digit nearest the head). A visit in state B adds one in base 3: trailing 2s become 0s, the first other digit
goes up by one, and the visit always comes back out in state D. Blank tape reads as `0000 0000 …`, an endless row of
digits 1, so a carry always stops and the odometer never overflows; it just gains a digit 2 at its top when a carry
reaches the blank tape. `lean/Odometer.lean` proves this for every number of digits (`o_carry`, `o_inc0`, `o_inc1`,
`o_inc_blank`) from three token rows (`lean/VisitR.lean`). In the run, the cells right of 359 are entered only in
state B, and all 51,723 of those visits up to step 10^9 are these three rows, from step 367,121,349 on
(`c/vislaws.c`). Each such visit comes from the binary stretch to its left, so the odometer counts the carries
that leave that stretch.

**Where it could halt.** Only F0 halts; F is entered only from C reading 1 (`1RF`), 5,555,291 times in the first
10^8 steps, always onto a 1 (then `0RD`). Halting needs C to read 1 with a 0 to its right; that is a local pattern that
the run avoids millions of times, but no CTL window up to 8 cells proves it.

## One round is one map on a word (27 December 2026)

**The left end works by itself.** At step 2,064,048 the tape is `L w`: a fixed left end L of 73 cells and a word w, blank
beyond. From there on the machine goes through rounds of two kinds in turn. In one kind the head enters w once in state D and then
seven times in state B; in the other it enters in states D, B four times and then eight times in state B. After a
round the left end is one of the same two 73-cell pieces, and `011011` has been added in front of w. `py/left.py` runs the
left end alone, 3,512 and 3,642 steps, so this holds **for every w**, as long as D comes back as A and B comes back as D.
So as long as the entries come back that way, the run is two fixed maps applied to w in turn, and a halt can only happen
inside w. No entry has come back in another state so far.

At most round starts w consists of whole pieces of four kinds, `011011` (G) and the digits `0111`, `0000`, `0110`. A plain entry in state B doubles
in number at each G and divides by 3 at each digit, as in the odometer. The entries in state D put the word out of
step, so a round is not a plain sum.

**The rounds as a program.** `c/rounds.cpp` applies very many entries at once. It agrees with plain steps on 3,000 random
words, 23 halts included (`py/left.py check 3000`). From step 3,154,988 it went through 136 rounds without a halt. The word then has
2,206,773 cells and one place in it was crossed more than 2^73665 times, so this is more than 10^22175 steps. The first seven
rounds also agree with the plain run, up to step 142,095,828; `py/left.py run` repeats this up to step 10,257,532 (trusted).

**121 rounds in Lean.** `lean/Halves.lean` proves the two rounds of the left end for every w (`round_sound`, kernel). What the
entries do to w is followed as a *dialogue*: the list of visits at a place of the tape, each with the state in which the head
enters and the state in which it comes back. At every border between blocks of nine cells this list is short once repeated
words are counted: about 4 runs of words of at most 8 visits, with counts up to 10^8,980. `tools/lean/TM/Dialogue.lean` proves, for any
machine, that such lists may be checked block by block (`Seg.pow`: a word that leaves the block as it was may be repeated;
`chain_sound`: through a whole tape). `tools/lean/TM/DialogueFind.lean` finds the lists. It guesses the answers from behind and
puts wrong guesses right, and nothing about it has to be proved. `lean/HalvesFar.lean` (`still_running`, `native_decide`,
`lean/check_far.sh`, about 10 minutes) then does 121 rounds from step 3,154,988, the last one on a word of 823,269 cells. The
lengths of the words agree with `c/rounds.cpp` at every eighth round up to round 112.

**A halt looks unlikely.** Random words can halt. Take the word of a round, replace every digit by a random one and keep the G
where they are; then one round of the first kind halts this often:

| round | 19 | 21 | 23 | 25 | 27 | 29 | 31 | 33 to 41 |
|---|---|---|---|---|---|---|---|---|
| digits after the last G | 13 | 13 | 17 | 15 | 13 | 19 | 16 | 22 to 40 |
| words tried | 4,432 | 3,628 | 3,024 | 3,200 | 2,194 | 2,500 | 2,300 | 4,500 |
| halts | 11 | 37 | 0 | 2 | 7 | 0 | 0 | 0 |

So halts stop as the last block of digits gets long. In the run this block has 14,043 digits at round 133. This is an estimate from
random digits, not a proof. (The eleven two-word sweepers, such as `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`, behave alike:
there a stop needs one of a few digit strings in the whole last block, which is proved. Here such a statement is not proved.)

**Why the visits do not run out inside the word (observed).** Plain visits double at a G and are divided by 3 at a digit. With the
entries in state D the count changes in a second way: three digits turn into two G, which take the same 12 cells. In seven words
followed for up to 260 rounds the number of digits only ever fell, by multiples of 3. Each such change multiplies the later visits
by 4 · 27 = 108. `py/gain.py 1600 1` sends rounds through 1,600 random words and compares the visits that leave the word with the
plain count: at worst they are smaller by a factor 2^8.3, whatever the length, and a block of 192 digits always gained at least
2^150. In the run the visits that go past the old end of the word grow steadily: from round 19 to round 99 at least 2^20 in each round,
and about 2^4000 in round 99.
A halt in a round where many visits are left has not been seen; it is expected only where they run out.

**An exact law behind it (observed).** With many visits, the entries into any later part of the word are runs of only five kinds, B,
(B D), (B D D), (F D) and C, where D is repeated while the answer is E and C while the answer is B. Compare the first of these runs with
the plain count: in the samples the ratio took only three values, 1 for (B D), 1/3 for (B D D) and 6 for C, at every place of
the word. The later runs took a few more values, times 108 for each group of three digits changed so far.

**Why this is not yet a proof.** It would be enough that a long block of digits must change somewhere, whatever its digits are. The tests
speak against that. Blocks of random digits that gain less than one factor 108 (`py/gain.py block 3000 30`):

| digits in the block | 15 | 20 | 25 | 30 | 35 |
|---|---|---|---|---|---|
| blocks tried | 2,500 | 2,500 | 3,000 | 3,000 | 2,500 |
| gain less than 108 | 722 | 281 | 78 | 8 | 7 |

The share falls by roughly a fifth with each digit, so with random digits the 14,043 digits at round 133 would fail with a chance far
below 10^-1000. But bad blocks exist at every length tried, so a proof has to say something about the digits that the run
really makes. That is the same gap as for the eleven two-word sweepers.

## External: DeepMind mixed-radix bi-stack model (Dec 2026)

google-deepmind/cryptids `artifacts/bb6_mixed_radix_bistack` (merged as Cryptids #96, Lean 4 with Mathlib, not
rebuilt here) proves the machine equivalent to a two-stack bit system: a direction (state B = right, state D = left)
and two binary stacks read outward from the head, rewritten by 13 prefix rules; it halts exactly when, moving right,
the right stack starts with `010`. Grouped into words, the stacks are a coupled base-2 / base-3 machine:

- right stack: base-3 digits `0111` = 0, `0000` = 1, `0110` = 2 (the odometer above, same encoding) interleaved with
  doubling gates `011011` (the 6-cell binary stretch above);
- left stack: binary digits `010110` = 0, `000110` = 1 and divide-by-3 gates `0110`;
- a leftward sweep evaluates M -> 2^m M + v and M -> floor(M / 3^k) and carries M to the right; a rightward carry
  doubles across gates and adds into base-3 blocks; a carry into blank tape writes the shifted balanced-ternary
  expansion of the carry (`drain_mersenne_into_blank` for 2^n - 1). `halting_dbl_cone` proves one family of
  configurations halts. The note claims no decision and no equivalence to Erdos problem 406.

Check here (`/tmp`-only Python, 3*10^8 raw steps): the 13 rules reproduce the tape and state of the machine at every
rule boundary for the first 3*10^5 steps. Over 3*10^8 steps, 99.9997% of rule applications are the 8 rules used by
the seven word-level gates; the other rules fire rarely (`<10` 105 times, `<0111` with 0 on the right 117 times,
`<0111` with 1 on the right and `<111` never), at the empty left end and in an unaligned region near the left end
of the left stack (the part not decoded above). A proof of non-halting would need an invariant on these words plus
that region showing the right stack never starts with `010` in rightward mode.

## How far it was run

- Direct C simulation (`c/longrun.c`): 30,000,000,000 steps, no halt; at the end cells -186 to 512 (699 cells), 302 ones.
- The frame map (`py/frames.py`, `bbtools.listframe`) is checked for 10^6 frames in Lean.
- `c/rounds.cpp`: 136 rounds from step 3,154,988, more than 10^22175 steps, no halt (trusted).
- `lean/HalvesFar.lean`: 121 rounds, no halt in the first 10^8,980 steps (Lean, native).

## Open questions

- Whether some round halts. Random digits suggest that none does.
- A proof of the exact law above, from the table of a round in its five kinds of runs.
- Why the digits that the run makes are never bad ones.

## Scripts

- `py/left.py`: the two rounds of the left end for every word; `check N` compares `c/rounds.cpp` with plain steps.
- `c/rounds.cpp`: the rounds, many entries at once.
- `py/gain.py`: how many visits leave a random word, against the plain count.
- `c/cross.c`, `c/longrun.c`, `c/d1ev.c`, `c/vislaws.c` (as in 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---).
- `lean/VisitR.lean` was written by `py/gen_visit2.py MACHINE H65208 R py/odometer_rows.jsonl Machine "the first
  1,000,000,000 steps"`, the rows by `c/vislaws MACHINE 1000000000 R 359 4 > py/odometer_rows.jsonl`;
  `lean/Odometer.lean` by hand.
- `py/frames.py`: the frame map (`lean/Pieces.lean`, `lean/Cases.lean`, `lean/Frames.lean`).

## Earlier notes

- `bbtools.macro` with blocks of 3 / 6 cells needs one macro step per about 3 / 6-7 steps over 10^7 steps;
  `bbtools.cycles` (k = 4) finds no linear cycle in 10^7 steps; CTL windows up to 8 cells do not close (group scan).

## First look

Growth class **fixed/power** (left: fixed, exponent 0.054; right: power,
exponent 0.16). After 1,000,000,000 steps: 576 cells visited (174 left of the
start, 393 right), 281 ones.

- right, step 547,646,528: `1 0^2 1^3 0^2 1^2 0^5 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0^2 1^2 0^2 1^2 0^4 1^2 0^4 1^2 0 1 0^2 1^2 0 1 0^2 1^3 0^2 1^2 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0 1 0^2 1^2 0^4 1^2 0^2 1^2 0 1 0^2 1^2 0 `
- right, step 909,086,150: `1 0^2 1^3 0^2 1^2 0^5 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0^2 1^2 0^2 1^2 0^4 1^2 0^4 1^2 0 1 0^2 1^2 0 1 0^4 1^2 0^2 1 0^2 1^2 0^4 1^2 0 1 0^2 1^2 0^4 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0 1 0^2 1^2 0^4 1^2 0^4 1^2 0^2 1^2 0^4 1^2 0^4 `

## Pages

- [`pages/holdouts/1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/explainer.html`](../../pages/holdouts/1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/explainer.html)
- [`pages/holdouts/1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/proof-status.html`](../../pages/holdouts/1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/lean/check.sh
holdouts/1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/lean/check_far.sh    # 121 rounds, about 10 minutes
```
