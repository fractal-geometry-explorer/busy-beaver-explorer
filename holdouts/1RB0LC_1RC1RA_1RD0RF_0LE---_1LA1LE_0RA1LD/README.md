# 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD

bbchallenge id 126068. A bouncer at the left end grows two blocks at fixed rates ((011) by 1 and (01) by 3 per two left visits) for an ever longer epoch; then a long pass empties them into an irregular region on the right, which grows from epoch to epoch.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 1RA |
| C | 1RD | 0RF |
| D | 0LE | --- |
| E | 1LA | 1LE |
| F | 0RA | 1LD |

## What it does

The run is a sequence of **epochs**. At the head's visits to the left end (state C) the tape starts

    step 403,575,993:  C>0 (011)^1131 (101)^3 (01)^221 (101)^3 0 …
    step 414,251,793:  C>0 (011)^1331 (101)^3 (01)^821 (101)^3 0 …       (400 visits later)
    …
    step 857,064,593:  C>0 (011)^4531 (101)^3 (01)^10421 (101)^3 0 …

Within an epoch every 400 visits add 200 to the `(011)` block and 600 to the `(01)` block, and the rest of the
tape, an **irregular region** of short blocks and walls on the right, does not change (1,581 compressed words).
An epoch ends with a long pass that empties the two blocks into the irregular region; then a new epoch starts
with small blocks and a larger region (5,017 words after the epoch that ends between 8.6·10⁸ and 1.7·10⁹ steps). Epochs grow
longer: they end between 1.1 and 1.6·10⁸, between 3.1 and 4.0·10⁸ and between 8.6·10⁸ and 1.7·10⁹ steps, and none ends
between 1.7·10⁹ and 2·10⁹.

So the left side, where the blocks grow, grows like √t, and the right side, which grows only at epoch ends, grows
like t^0.31.

## What is proved

- Lean, kernel only (`lean/Blank.lean`, generated): the halting configurations (`step_none_iff`) and no halt in the first 10,000 steps; with `native_decide`, none in the first 10<sup>7</sup>.
- Lean, kernel only (`lean/Pulse.lean`): one pulse over any list of words takes three 1s from the run after them and leaves the words as they were (`pulse`); a pulse that meets `0001` halts (`pulse_halt`). See The pulse in Lean.
- Lean, kernel only (`lean/Rules.lean`, written by `py/rules.py`): the shift rules: A crosses `(100)^n` leftward (into `(110)^n`) and `(01)^n` rightward (into `(11)^n`) (`shift_l_A_100`, `shift_r_A_01`).
- C (`tools/c/triage.c`, trusted): no halt in the first 10<sup>9</sup> steps.

Everything else above is measured on runs (heuristic), not proved.

## Open

Whether it halts. Observed: it halts exactly if a pulse ever meets an inner `000` (see Pulses and defects). The
fuses are understood; the `00` pulses, which end the epochs and build the irregular region, are not.

## For later

More than a day. Next: (1) prove the one-visit rule inside an epoch (a, b) → (a, b) + (1/2, 3/2) per visit
(two visits per cycle) with `symtm.prove`; (2) find the condition that ends an epoch (a and b at the end:
(1867, 5602), (4531, 10421)); (3) follow one dump in detail and see whether the irregular region is a list of
counts processed by a fixed rule.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/lean/check.sh
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/py/rules.py          # rewrites lean/Rules.lean
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/py/observe.py 1e7 B 6  # the tape at the last moments each end grew
```

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 14, history 1 up to width 13, history 2 up to width 12, history 3 up to width 12, LRU history up to width 5 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: B with 0 under the head, 0 right, 1 two right.

## Pages

- [`pages/holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/explainer.html`](../../pages/holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/explainer.html)
- [`pages/holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/proof-status.html`](../../pages/holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/proof-status.html)

## Start B of a PR 93 neighbour table (22 November 2026)

This machine is the table of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE started in state B, mirrored (see Related machines). With E and F of that machine
exchanged and its halting detour replaced by one step, the table is `1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1RF_0RA---`, which is DeepMind's busycoq PR 93 table T4
with one transition (E1) changed. Of PR 93's 18 basic macro rules, 14 still hold; the four that pass through E1 change:
this table turns right at the E1 step and runs on into the tape beyond the rule, where PR 93's rules return to the left. So PR 93's engine does not carry over to this table, from any start. Details, and Lean proofs of
the changed rules, are in [1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE/README.md#pr-93s-engine-on-this-table-22-november-2026).

Run for a halt from this start: the accelerated simulator `rsim.py`, validated against direct simulation at 5 points up to 3·10^9 steps,
went 6,232,238,054 steps from blank tape in 20 minutes without a halt (199 jumps).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD 1200
```

## Lead 20 rechecked, longer runs and the fuse (22 November 2026)

- **PR 93's engine, rechecked.** In the renamed table G = `1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1RF_0RA---` (section above), PR 93's
  collision rule `CfgL (001101 l) r → CfgJ l (1111 r)` was simulated again from scratch with 30 random cells on each
  side: for T4 it ends in its rule form (`CfgL l (111111 r)`, 10 steps) in 40 of 40 cases; for G the head runs more
  than 7 cells into `r` in 29 of 40, and in the other 11 it comes back to `l` in B with a different tape, never the
  rule form. This agrees with PR #410, so the engine
  does not carry over and this lead is closed. An engine for this machine has to be built from its own passes (below).
- **Direct run.** `tools/c/tmrun.c` runs 10^12 steps from blank tape without a halt; the tape then holds 1,071,316
  ones (about an hour).
- **Accelerated run.** The C++ port `rsim_fast` (in the folder of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF) runs
  19,424,261,661,128 steps (1.9·10^13) in one hour without a halt (7,491 tape-level jumps, validated, not proved).
- **The passes of an epoch (observed).** `c/passes.c` prints, for each return of the head to the left end, how far
  right it got. Inside an epoch the returns alternate between a short pass, which turns at the end of the
  `(011)^a` block, and a long pass, which crosses the `(01)^b` block and the irregular region and turns at the
  left end of a run of 1s near the right end of the tape. Each long pass shortens that run by 3 cells, so the run
  is a **fuse**: for example `1^29` at step 179,100 is used up 3 at a time until step 209,010, and the next long
  pass runs to the right end of the tape. That is the end of the epoch; the same alternation is seen in the epoch
  at 4·10^8 steps (short passes turning about 3,180 cells from the left end, long ones about 9,290, on a run of 1s).
  So the length of an epoch is set by the fuse the previous dump left behind.
- **Long stretches away from the left end.** The stretches of more than 10^6 steps in which the head reaches the
  right end of the tape before coming back end at steps 1.2·10^7, 3.2·10^7, 4.7·10^7, 5.8·10^7, 8.5·10^7,
  1.6·10^8, 4.0·10^8, 1.45·10^9, 4.03·10^9 and then in clusters near 1.1–1.5·10^10, 1.7·10^10, 3.0·10^10 and
  3.7·10^10; the longest take 5.8·10^8, 1.4·10^9, 1.3·10^9 and 9.6·10^9 steps. None between 3.73·10^10 and
  3·10^11 steps (`passes 0 300000000000 ends`, the same run, no halt in 3·10^11 steps).

```sh
gcc -O2 -o passes holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/c/passes.c
./passes 179000 210000 | cut -c1-140          # short and long passes, the fuse 1^29 eaten 3 cells at a time
./passes 0 300000000000 ends                  # the long stretches that reach the right end (about 20 minutes)
```

## Pulses and defects: what an epoch end is (22 November 2026)

Observed and tested on random tapes, not proved. `py/pulses.py` and `c/defects.c` reproduce everything here.

- **Transparent words.** Look at the tape at a return of the head to the left end in the form
  `C>0 (011)^a 001101 …`. After `001101` it is mostly made of *words*: a run of one or two 1s followed by a single 0.
  Runs of one or two 1s with single 0s between them are transparent: a round trip of the head (two returns to the
  left end) leaves any such stretch exactly as it was. Replacing the 307 cells of words at step 182,483 by 30 random
  lists of words `10`/`110` of other lengths changes nothing else: in every case the round trip only adds 1 to a,
  three words at the left, and takes 3 from the run of 1s after the words.
- **Defects and pulses.** Where the tape is not made of words there is a *defect*: a run of k ≥ 3 ones, or a run of
  two or more 0s. A round trip goes right in state A (rules `A> 01 → 11 A>` and `A> 011 → 100 A>`, which hold for
  every tape on the left), meets the first defect and comes back. So each round trip sends one **pulse** to the
  first defect and only that defect changes. Tested with 20 random word lists around each defect:

  | first defect | after one pulse |
  |---|---|
  | `1^k`, k ≥ 6 | `1^(k−3)` (this is the fuse of the section above) |
  | `1^4`, `1^5` | dissolves into a word (`1`, `11`) |
  | `1^3` | becomes `00` |
  | `000` with tape after it | **the machine halts** (20 of 20, and with other tapes after it) |
  | `00` | a zigzag around the `00`; the result depends on the words themselves, not only on how many there are, and it often rewrites the left part (a starts again from 1 or 2) |

  So a fuse `1^k` lasts ⌊k/3⌋ pulses and then leaves nothing (k ≡ 1, 2 mod 3) or a `00` (k ≡ 0 mod 3).
- **Epoch ends are `00` pulses.** On the run from blank tape, of the 9,714 round trips that start in the form above
  in the first 3·10^10 steps, all but 1,766 follow the table's first three rows. Of the 1,766, 1,755 start with a
  `00` as first defect and 7 with no defect at all (the pulse goes to the end of the tape); the other 4 are a `1^3`
  just before the end of the tape and round trips that passed through other forms on the way. No round trip ever
  meets a `000`.
- **So:** the machine halts if and only if (observed, not proved) a pulse ever meets an inner `000`. The fuses are
  pure arithmetic; what decides everything is the `00` pulse, a local bouncer of its own that reads the actual words
  near the `00`. That is why the length of the next fuse is not a function of a, b and the block counts: two tapes
  with the same counts and different words give different fuses (`python3 py/pulses.py 'w15 z2 w8 k7 w5' 2 3`).

Next: describe the `00` zigzag as rules over words (it looks like the left-end bouncer again, one level down), and
prove the transparent round trip and the fuse rule in Lean.

```sh
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/py/pulses.py 'w15 k9 w8 k7 w5' 1 20   # 1^9 -> 1^6
python3 holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/py/pulses.py 'w15 z3 w8 k7 w5' 1 20   # 000: halt
gcc -O2 -o defects holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/c/defects.c && ./defects 30000000000 0   # 2.5 min
```

## The pulse in Lean (22 November 2026)

`lean/Pulse.lean` (kernel only: `rfl`, `simp`, `omega`) proves the pulse for every list of words and every tape
around it. Here a word is `01` or `011`, read in the direction of the right sweep:

- `right_words`: in state A the head crosses any list of words to the right, `A> 01 → 11 A>`, `A> 011 → 100 A>`.
- `turn`: `A> 0111 → A> 1110` in 10 steps: three 1s of the run are picked up as a packet `111`.
- `left_words`: the packet crosses the images back to the left and restores every word,
  `11 A>111 → A>111 01` and `100 A>111 → A>111 011`.
- `pulse`: together, `L | A> ws 0111 R → L | A> 111 ws 0 R` in 10·(|ws|+1) steps, for every list ws and all L, R.
  With `R = 1^k 0 …` this is the fuse rule: the run `1^(k+3)` becomes `1^k`, and the words come back unchanged.
- `pulse_halt`: if the words are followed by `0001` instead, the sweep halts the machine (D on a 1).

So two rows of the pulse table are now theorems: a run of three or more 1s after a stretch of words loses three
(`1^3` becomes `00`, the k = 0 case), and an inner `000` followed by a 1 halts. What the packet does at the left end
(where it becomes one more `011` and three more words) and the `00` pulse are not yet in Lean.

**The `00` pulse, as far as it is understood.** The sweep in state A reaching `0 0` writes over it, makes a short
zigzag over the next words, and comes back left over the images in one of three modes, named by the head's state as
it enters each image. `lean/Return.lean` (kernel only, written by `py/ret_rules.py`) proves 21 rules, one for each mode,
image and six-cell carry to its right that occurs on random returns, each for every tape around:

| mode | image `11` (word `01`) | image `100` (word `011`) |
|---|---|---|
| C | becomes `01`; the carry's `011` becomes `101`; stays C | becomes `011`, carry unchanged; stays C |
| E | stays `11`, so the 1s join the run on the right; stays E | becomes `110`, second carry cell cleared; to A |
| A | stays `11`, first carry cell cleared (a run of two); stays A | the head goes right past the carry: a new excursion (open) |

So in mode E a stretch of `01` words becomes one run of 1s: one way a `00` pulse writes a new fuse. All 21 rules
occur on the run from blank tape: in its first 2·10^9 steps the starting pattern of each is met between 96 and
8.3·10^7 times (`c/return_count.c`).

**Mode A at a `011` word starts a new pulse** (`lean/Excursion.lean`, kernel only). The head is then in state A on
the last cell of the image `100`, a 0, and that 0 with the carry after it is a list of words: `011 011` for the carry
`110110`, `011 01 01` for `110101`, and `011 01` followed by `00` for `110100`. So the excursion is an ordinary pulse
over these words to the next defect. If that is a run of three or more 1s, the packet `111` comes back, turns
`10 111` into `11 011` and the head goes on left in mode E (`after_w01`, `after_w011`); `excursion_110110` proves the
whole excursion for the carry `110110` (35 steps). If it is a `00`, a nested `00` pulse starts.

So the return after a `00` pulse is recursive: E merges `01` words into a run of 1s; at the next `011` word the head
switches to A, which turns `01` words into runs of two; at the next `011` word A sends a pulse back right, which
meets the nearest defect (for instance the run E has just made), takes three 1s from it and returns in mode E. A halt
still needs a pulse to meet `0001`; what is open is whether this recursion can ever leave one.

## Looking for a halt far out (23 November 2026)

- **No `000` away from the head.** `c/zeros.c` runs the machine directly and, every 10^7 steps up to 3·10^11, looks
  for a run of three or more 0s inside the visited tape and more than 8 cells from the head: none in 30,000 samples
  (all the `000`s seen sit next to the head, while it writes). So the invariant to prove would be "the tape never
  holds `000` away from the head"; with it, `pulse_halt` can never fire. No proof: the deciders above (n-gram CPS to
  width 14, closed tape languages from small automata) find no local invariant of that kind.
- **Where the time goes.** In the first 3·10^10 steps, 96% of the steps are spent in round trips whose first defect
  is a `00`, mostly in one trip of 1.4·10^10 steps (from 8.7·10^8 to 1.5·10^10). During it the head does not come
  back to the left end: the `00` pulse rewrites the `(011)^a` block as `(100)^n`, and the border between that region
  and the words works as a new left end, with its own round trips, pulses and fuses (at 1.2·10^10 steps, round trips
  of about 432,000 steps that each burn 3 cells of a run near the right end). Fuse jumps at the outer left end (fold
  the round trips that only burn a fuse into one step) are exact on the run but save only about 20%.
- **A simulator whose only shortcuts are Lean theorems.** `c/psim.c` is the direct simulation with two shortcuts:
  in state A at a stretch of at least 24 cells of words it applies `right_words` (01 → 11, 011 → 100, 2 and 5 steps),
  and in state A on a packet `111` with images to its left it applies `left_words` (8 and 5 steps). Both are proved
  in `lean/Pulse.lean` for every tape around, so every jump is exact. Its tape at all 6,148 returns to the left end in
  the form `C>0 (011)^a 001101 …` in the first 3·10^9 steps is identical to the direct run's (same steps, same hash;
  `psim 3e9 log 24` against `psim 3e9 log 0`). 99% of the steps are taken by the two shortcuts, and it is about 10
  times faster than direct simulation: 3·10^11 steps in 99 s. Result: **no halt in 75,967,097,042,634 steps (7.6·10^13)** (7.7 hours with a 6-hour budget, which is checked only at returns to the left end; the tape
  is then 8,320,745 cells long). Rests on the C program and the two theorems.
- **The generic accelerated simulator** `rsim_fast` (in the folder of 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF)
  reaches 21,361,111,018,490 steps (2.1·10^13) without a halt in 5.5 hours (jumps validated, not proved), then
  stops at its memory limit; it reached 1.9·10^13 in its first hour, so for this machine it has stopped gaining.
- **The checked accelerated simulator** of `tools/lean/TM/RSim.lean` (every move proved, jumps checked by a symbolic
  period) runs here too: `lean/RSimBound.lean` proves no halt in the first 10^8 steps (`rsim_1e8`, `native_decide`,
  `lean/check_rsim.sh`, about 20 minutes). A run to 10^10 with compiled code loaded did not finish in two hours, so no longer bound.

**Words as blocks (23 November 2026).** Folding repeated round trips at any turning point does not help: tried with
the tape compressed into blocks with linearly changing counts, it is exact but catches few trips, because the
nested round trips burn short fuses (about four trips each, at 1.2·10^10 steps) and then meet another defect. What
does help is to stop paying for the words: `c/wsim.cpp` keeps the tape as a zipper of cells and *blocks* of words
(`01` / `011`, one byte each). A block is crossed in one move by `right_words` or `left_words` (the same two
theorems as `psim.c`, so every move is still exact); where the head meets a block in any other way, one word is
peeled off the near end into cells, and adjacent blocks in the same form are merged. Fewer than 0.5% of the steps
are then taken one at a time.

- Its tape matches `psim.c` at all 160,976 returns to the left end in the form `C>0 (011)^a 001101 …` in the first
  10^12 steps (same steps, same hash), and it runs 3·10^11 steps in 7 s (`psim.c`: 99 s).
- **No halt in 399,758,169,806,655,314 steps (4.0·10^17)**, the last progress line before it was stopped for memory
  after 3.9 hours (tape 610,949,829 cells, 14 GB). At this size the run is close to a plain bouncer: most of the
  time goes into long crossings, and the tape length grows like the square root of the steps.

Next: the `(100)` code of the left block during the long trips is not yet described as rules, and memory (one
deque per block) limits the run; two bits per word would reach about 10^18.

```sh
gcc -O2 -o psim holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/c/psim.c -lm
./psim 3e9 a.log 24 && ./psim 3e9 b.log 0 && cmp a.log b.log   # shortcuts against direct run, 6,148 returns
./psim 1e18 - 24 21600                                         # the long run
g++ -O2 -std=c++17 -o wsim holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/c/wsim.cpp
./wsim 1e12 c.log 1e9 8 && ./psim 1e12 d.log 24 && cmp c.log d.log   # 160,976 returns (about 30 min)
./wsim 9e18 - 21600 8                                          # the 4e17 run (needs more than 14 GB)
gcc -O2 -o zeros holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/c/zeros.c && ./zeros 300000000000 10000019   # 20 min
```

## Is the halt a finite-automaton property? (27 December 2026)

The run is never seen near a halt, so one hopes for a closed set of tapes, described by a finite automaton, that holds
the run and excludes the halt. This was tried from the other side: learn the automaton from tapes that do and do not halt.
Nothing here is proved; every number is a count of simulated tapes.

- **At the left end no small automaton is exact.** `c/leftend.cpp` learns the automaton for tapes `C> y` (blank to the
  left, any `y`) and tests it on 8,000 fresh random tapes per round; each wrong answer adds the suffix that repairs it.
  For three random seeds the number of states goes

  | seed | states of the automaton, round by round |
  |---|---|
  | 4 | 21, 31, 45, 78, 200, more than 3,000 |
  | 5 | 15, 28, 52, 78, 228, 332, 349, 401, more than 3,000 |
  | 6 | 19, 35, 45, 70, 177, 275, more than 3,000 |

  The errors get rarer and do not stop. The step limit does not explain them: the 349 states of seed 5 miss 4 halts and
  the 275 states of seed 6 miss 3, all of them within the 20,000 steps used for learning.
- **A narrow test looks much better than it is.** On tapes `C>0 (011)^a 001101 …` built from the words `01` and `011`,
  single extra `0`s and runs of 1s, an automaton of 51 states was right on 1,999 of 2,000 long random tapes and missed no
  halt. On shorter tapes with more extra `0`s, 5 of 1,239 tapes that it called safe halted. Only a few of the run's
  own returns to the left end in state C have this form.
- **With the head anywhere** (experiments whose programs are not kept here) the same learning, with junk pieces pruned by the windows seen in runs, gave closed automata
  of 88 to 555 states for the part left of the head. None passes the check for a closed set without a halt. Repairing
  them from the failed checks led to more than 1,200 or 1,500 states in all but one variant; that one was stopped by its
  time limit at 734.

**What this does not show.** The same learner was run on `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF`, which is proved not
to halt by a finite automaton. It passes 3,000 states there too, for all six states. (From the other end it closes there,
but only because every test tape halts.) So this growth is no sign that a finite-automaton proof is out of reach: a proof
needs only *some* closed set around the real run, not the exact set of tapes that never halt. What is shown is that the
exact set is not found this way, and that a small automaton that looks right on narrow tests can be wrong. The learner,
too, run from the other end of the tape on this machine, passes 3,000 states for each of the six states.

```sh
g++ -O2 -pthread -o leftend holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/c/leftend.cpp
for seed in 4 5 6; do ./leftend C 20000 6 60 3000 25 $seed; done     # about 3 min each
```

## Ten rules cover the whole run (27 December 2026)

This table, mirrored, is that of [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE/README.md) started in state B. In that folder Lean proves, for
every tape, that ten short rules cover the whole run and that it halts exactly when the head coming back to the left
meets `1000`; tests give one pattern of blocks that a halt seems to need, and a proof that it never forms might settle
all three machines.

## A fast simulator proved in Lean, for three machines (27 December 2026)

- `lean/Blocks.lean` (kernel only) keeps the tape as cells and blocks of words, as `c/wsim.cpp` does, and proves every move for every tape
  (`next_sound`). A block is a balanced tree, so splitting and joining blocks is quick; it has one shortcut that the C++ program lacks: images
  `11` and a 1 change places, so the packet also crosses them when it stands one cell off (`shifted`).
- `lean/BlocksLong.lean`: **no halt within 10^15 steps** (before: 10^9), by compiled evaluation (`native_decide`), 17 minutes.
- `lean/Starts.lean`: `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC` and `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE` are this table from states B and E, so the same simulator serves them.
  `lean/StartBLong.lean`: no halt within 10^15 steps for the first (45 minutes), which is beyond every run in C. `lean/StartELong.lean`: no halt within
  2.5·10^13 steps for the second. From about 3·10^13 steps that run spends a very long time inside the tape, where the shortcuts save little; a run of 40 minutes did not reach 10^14.
- This says nothing about later steps. `c/wsim.cpp` went further here (4·10^17 steps), but its result rests on the C++ program.

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/lean/check_long.sh
```

**Two tests of how safe the run is** (scratch programs, not kept; 27 December 2026).

- Scrambled middles do not halt. The run's tape after 10^7 steps was taken, the order of its words `01` and `011` shuffled at random (100 tapes) or
  each word replaced by a random one (91 tapes), and the run continued to 3·10^9 steps: no halt.
- A list of allowed neighbours is not enough. At rest the tape is a row of alternating pieces (see the folder of
  `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`). All rows of 2 to 5 neighbouring pieces that occur in the three runs were listed, with lengths kept
  exactly up to 4, 8 or 12 and modulo 4 or 8 above. Random tapes made from such a list were run, and the new rows they made were added to it. With 2 or 3 neighbours (lengths exact up to 12), 4 neighbours (up to 4 or 8) and
  5 neighbours (up to 4), tapes appeared that halt. With 4 and 5 neighbours and lengths up to 12 none did among 4,047 and 3,387
  tapes, but the list was still growing fast. So a proof by a small list of this kind is unlikely.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror
- [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC`](../1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B

<!-- end of related machines -->
