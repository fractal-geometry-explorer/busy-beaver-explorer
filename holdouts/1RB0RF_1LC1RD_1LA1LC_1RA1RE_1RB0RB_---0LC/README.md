# 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC

A zigzag rewriter: the head rewrites the tape between two encodings in many short back-and-forth moves, so it rarely reaches the ends; the left end grows in bursts whose sizes, from the second on, are multiples of 1,065 cells. Halting is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RF |
| B | 1LC | 1RD |
| C | 1LA | 1LC |
| D | 1RA | 1RE |
| E | 1RB | 0RB |
| F | --- | 0LC |

## What it does

**The two encodings.** At a left turn: blocks of ones and blocks of zeros, `0 1^13 0^5 1^4 0^5 1^4 0^5 1^4 0^2 1^12 0^4
1^16 0^2 …`. At a right turn: blocks of ones of length mostly 3k+2 separated by single 0s, `1^9 0 1^2 0 1^8 0 1^2 0
1^2 0 1^5 0 1^5 0 1^11 …`. Turns are rare: the head zigzags (the trajectory has many local extrema in the middle of
the tape), so in the first 3·10^6 steps there are only 9 left turns. The repeated crossings it makes are the shift
rules of `lean/Rules.lean`:

| rule | from | to | what it does |
|---|---|---|---|
| `c_ones` | `L (1)^n C> 1 R` | `L C> 1 (1)^n R` | Leftward: C runs over ones. |
| `b_111` | `L B> (111)^n R` | `L (110)^n B> R` | Rightward: B turns each 111 into 110. |
| `b_word` | `L B> (111100)^n R` | `L (110111)^n B> R` | Rightward: B turns each 111100 into 110111. |

**Bursts (observed).** The left end grows in bursts (`c/bursts.c`: `bursts M 1000000000 L`): by 3,410
cells at 1.3·10^6 steps, then by 1,065 (5.5·10^6), 1,065 (1.5·10^7), 1,065 (3.0·10^7), 5,325 (4.5·10^7), 5,325
(2.3·10^8), 8,520 (3.5·10^8), 2,130 (5.9·10^8): from the second on, multiples of 1,065 = 3·5·71. The tape at the left
turn after a burst begins with the same 699 cells (later 1,613) as before it, though the left end moved by thousands of
cells: a burst rebuilds the leftmost structure at the new end. Its twin in the group, 1RB0RC_1LC0RB_1LD0LD_1RA1LE_---0LF_1LB1LF,
uses the same kind of tape (blocks of ones in two encodings) but sweeps cleanly; the two are not the same machine up to
renaming.

**Halting.** The only halting transition F0 is reached from `A>1 0`. In 10^9 steps A reads a 1 138,854,484 times,
always with a 1 on its right (`c/prehalt.c`).

## The exact sweep map (5 December 2026)

The "two codes" are not a translation done by single sweeps. They are a **recursion**, and in the bulk of the tape
it is now decoded exactly and proved in Lean.

**The list.** Read the tape left of the head as blocks `1^(3k+2) 0`, a list of numbers k_1 … k_n, followed by a
tail `1^(3j+1)`. That is the right-end code. A **round trip** starts with the head in D on a gap of at least three 0s
just right of the tail. The head fills three cells, runs left, does its work, and comes back in D three cells further
right, after a tail of a single 1.

**The map.** With the list written left to right (the last element is nearest the head):

    W(Q, x, 0 | j) = Q, x+2, 0^j                                              21 + 6j steps
    W(Q, x, m | j) = S_(m-1), 1, 0^j    (m ≥ 1)                               inner steps + 21 + 9m + 6j
                     where S_0 = W(Q | x+1) and S_(i+1) = W(S_i | 0)

So a round trip looks at the last element. If it is 0, it adds 2 to the element before it and stops. If it is m ≥ 1, it
erases it, recurses on the list two elements shorter with tail x+1, and then makes m−1 more full round trips on the
result. This is a nested carry, and its depth is not bounded.

**The left-end code is the call stack.** While a round trip descends, every pending call (x, m) sits on the tape as
its tail `1^(3(x+1)+1)` followed by its unfilled gap `0^(3m+2)`. That is exactly the left-end code
`1^(3a+1) 0^(3b+2)` with (a, b) = (x+1, m). When a descent reaches the left end, the whole tape is in that code. The
"rightward sweep" that turns it back into blocks is the stack unwinding: each frame makes its m−1 refills, and each
refill is itself a round trip that may carry far left again (these are the zigzags).

**What is proved** (`lean/Sweep.lean`, kernel only, no `native_decide`). `round_trip`: whenever the relation `Wrel S j S' n`
(the map above) holds, the machine goes from the first tape to the second in exactly n steps, for every tape left
and right of the part the recursion touches. The proof is by induction on the recursion. Its pieces are the descent
(`descent`, 15 + 9m + 3j steps), the finishing pass over the old tail (`finalize`), and the round trips themselves.
No halting configuration occurs in a covered round trip. 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD is this table with its states renamed, started in another state. The same theorem is proved for
1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC and 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD in their folders.

**What is checked by machine** (`../1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py`, trusted). `test` compares W with direct simulation on 2,000
random lists. The list, the tail and the step count agree in all 1,184 round trips that stay in the bulk, and
the other 816 reach the left end in both. `validate` runs an exact simulator that replaces every bulk round trip by the
map and steps the machine only where the recursion reaches the left end. After 2·10^6 steps its tape, head and state
equal a plain simulation for all three machines.

**Where the question now sits.** The map can never halt, so a halt can only come from a round trip that reaches the
left end of the tape. There the leftmost block has length 3e, and the base cases change the alignment of the cells
by one or two (a round trip can use four or five cells instead of three). Those cases are decoded along the cycle below, not in general. They are
rare: in the first 10^8 steps of 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC, 98.7% of the steps are covered by the map
(36,664 round trips jumped, 1.34·10^6 plain steps).

## The cycle at the left end (25 December 2026)

A halt needs a round trip that reaches the left end. In the runs of this machine, of 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD (left end) and of
1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA (right end, mirror image) that end does the same thing over and over: 436 visits, 1,065 new
cells, then the same 499 cells next to the end again.

**Two rules.** In the bulk the machine is a stack machine (`push_ok`, `pop_ok` in `lean/Cycle.lean`; a restatement of the
sweep map). Its data are a list S of blocks (nearest the head first), a tail t, a gap r, and a stack of frames (j, r), each
written `1^(3j+4) 0^(3r+2)` on the tape:

    push:  m, x, S | t | r+1          ->  S | x+1 | m          with the frame (t, r) put on the stack
    pop:   S | t | 0, frame (j, r)    ->  0^j, t+1, S | 0 | r

**The cycle is proved** (`cycle`, kernel). From the end word (first block `1^9`, empty list, tail 1, gap 6, then the 36 frames
`endWord`, then a frame (0, r)) the machine runs 381,453 steps without a halt and without looking further right, for every
tape further right. It leaves a fixed list of 265 numbers (`settled`) at the left end. The first 235 of the 499 cells already
fix the 435 further visits. `never_halts_of_returns`: if every departure from `settled` comes back to the end word, the machine never halts.

**But the return is not automatic** (`escape`, kernel). A tape is given that starts with the end word and whose next arrival at
the left end has another word (it differs from the fifth frame on). So no proof can use the cycle alone; it must also use what the
run writes further right. Random frames right of `settled` (`c/escape.cpp`) left the cycle in 6 of 5.9 million samples; samples whose
list grew past 420 elements or that used over 400 frames were dropped (74% of all), so the rate is a rough one. All 6 went on for
3·10^6 steps without a halt. The four that were followed further came back to the cycle within 960 visits.

**The real runs** (`c/endcycle.c`, 10^11 steps each, no halt). The end word first appears at step 1,135,278 here,
at 4,442,730 for 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD and at 2,152,784 for 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA. Since then the cycle has never broken (260, 312 and
365 returns with all 499 cells). Three further returns had only 421 or 446 of the 499 cells; that is above 235, so the visits stayed the same. Random
frames give such short returns at a similar rate (0.4%), so on this point the runs look like the random model.

**Random starts fall into the cycle** (`c/lockin.c`). Of 47,179 random bulk tapes (10 to 100 list elements) 46,668 reached the cycle
within 1 to 3·10^7 steps, none halted, the rest were stopped by the step or tape limit. Halts are possible from such tapes, though:
with 5 list elements 1,600 of 368,204 samples halted, for example block `1^12` with the list 0, 0, 0, 0, 1 after 11,015 steps.

**What this means.** The machine stays open. If the tape further right behaves like random frames, the cycle breaks about once in 10^6 returns,
and the machine then very likely falls back into it; the chance of a halt in between was too small to measure. This is a heuristic, not a proof.

## Falling back into the cycle does not rule out a halt (25 December 2026)

Does a run that leaves the cycle always come back without a halt? No general form of that is true, and in the cases that matter the
answer is open.

**A tape of the cycle's form halts** (`form_can_halt` in `lean/CycleHalt.lean`, kernel). Take what the cycle starts from (first block
`1^9`, empty list, tail 1, regular frames), but with gap 1 instead of 6 and the frames (0,1), (1,0), (0,1), (0,0), (1,0), (0,1). The
machine halts after 231,116 steps, whatever stands further right. The same holds for the other two machines (`form_can_halt_B`,
`form_can_halt_C`). So the first block and the regular shape of the frames are not enough for a proof.

**It halts after falling back** (`py/endcycle.py halt`). At its last 567 steps to a new leftmost cell the run shows at least 200 of the
cells the cycle shows there (766 at the last one). Then comes the long trip to the right, and it halts there, 1,093 cells from the left
end, at a `1` between blanks that the earlier part of the run had left on the right. So the cycle protects only its own visits. A run is safe
again only after one whole long trip over what the excursion left behind.

**Ways out of the cycle itself: no halt found** (`c/fallback.cpp`, a sample). A run comes down to the left end with 80 or 90 numbers of
`settled` left and random data. Of 434 million such samples 93,863 showed another word than the end word (5.5 million grew too long and were
dropped). 82,888 of them came back to the cycle and made one whole long trip, 10,975 were stopped at 3·10^6 steps or the tape limit, and
none halted. In a further 16,746 ways out, checked for this, none had a lone `1` between blanks on the right at any visit to the
left end, and again none halted. Whether the machine can really reach the start of each sample, with 175 or 185 numbers of `settled`
already used up, was not checked. The gap at these arrivals was 6 except in
55 samples, where it was 2, so the halting tape above is not known to be reachable from the cycle.

**In the real run the right side is regular** (`c/rightside.c`). In the first 2·10^10 steps the end word comes back 134 times. From the
third time on (step 5,280,358) everything right of it, up to the end of the tape, consists of regular frames only.

**What this means.** So the machine never halts if no tape made of the end word and regular frames halts. No such tape is known: some of
them leave the cycle (`escape`), but none of the samples halted. If one exists and the frames in the real run behave like random ones, one
expects the machine to halt after a very long time.

## Three cells at a time: the whole machine (26 December 2026)

The sweep map, the stack rules and the 16 rules of the left end are all pieces of one much shorter description, which holds for
**every** gap and both ends (`lean/Three.lean`, kernel). Between moves the head is in state D. Left of it stand l ones, a blank, a run of k ones, a blank and
so on; past the last run the tape is blank, which counts as runs of length 0. The next three cells decide:

| next cells | the machine | steps |
|---|---|---|
| `000`, `100` | eats the last two runs: `0 1^k 0 1^l` and the three cells become `1 1`, then the head, `0^k 1^(l+3)` | 3k + l + 8 |
| `011` | eats the last run: `0 1^l` and the three cells become `1 1`, then the head, `0^(l+2)` | 3l + 9 |
| `110` | eats the last run: the same, with `0^(l+1) 1` | 3l + 9 |
| `001`, `101` | turns the three cells into `111` and goes on right | 3 |
| `111` | turns them into `101` and goes on right | 3 |
| `010` | **halts** | |

`halts_iff` (kernel): the machine halts from blank tape if and only if this map, started at step 21, some time finds `010`.
`halts_iff_C` and `halts_iff_D` say the same for its table started in state C and D, which are 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA (mirrored)
and 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD. 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC has its own version with `100` and `101` changed.

**The lengths mod 3 are fixed.** `orbit_shape` (kernel): all along the run, the leftmost run is 0 mod 3, every other run left of the last one is
2 mod 3, and the last run is 1 mod 3 (or 2 mod 3 when it is itself the leftmost). So the move `110` leaves a gap l + 1 that is 2 mod 3, or 0 mod 3 at the
left end, and never 1 mod 3. That move makes nearly all single 1s, and a halt needs a single 1 behind a gap of 1. Whether that is enough is the subject of the next section.

**In the real runs** (`c/three.cpp`, trusted, compared move by move with the plain machine) single 1s are common and always harmless:

| started in | machine steps | moves `110` | single 1 met right after the last run (no gap) | single 1 met behind a gap of 1 (halt) |
|---|---|---|---|---|
| A (this machine) | 9.4·10^11 | 744,166 | 400,073 | 0 |
| C | 9.4·10^11 | 409,161 | 219,955 | 0 |
| D | 1.0·10^12 | 658,427 | 353,902 | 0 |

In shorter runs (25 seconds each) every single 1 came from the move `110`, and it was met behind a gap of 2 or of 0, never 1.

## What has to happen before a halt (27 December 2026)

**One of two rare moves** (`halt_needs_risky` in `lean/Three.lean`, kernel). If the machine halts from blank tape, then before that it makes

- the move `110` with a blank after the three cells and **more than one 1** directly left of the head, or
- the move `011` on a run of **exactly three** ones.

Every other move keeps the right side free of single 1s, except for one kind: `110` with exactly one 1 left of the head makes a single 1 behind two
blanks, and the next move removes it.

**The real runs never make them** (`c/risky.cpp`, trusted). In 3.1·10^11 steps from state A, 2.9·10^11 from C and 2.8·10^11 from D both counts are 0, against
312,063, 339,335 and 425,249 single 1s of the harmless kind. These counts are weak evidence: nearly all of them are the same
413 moves made again on every return (next section).

**But they are not excluded, and they can lead to a halt** (`py/lone.py`, all small cases). If `110` is made with 7 ones left of the head and at most three runs
beyond them, the head meets the single 1 behind a gap of 1, and so halts, in more than half of the 585 cases tried. So being near the left end
protects nothing. A proof has to show that the run never makes a risky move, or never makes one with few runs left; that depends on the
irregular part of the tape. An invariant on the lengths mod 3 alone cannot do it.

**The right side has a regular far part** (observed). When the left end is reached, the outer 56 to 58% of the frames on the right repeat one block again and again
(seen at 1.4·10^10, 2.9·10^10 and 8.0·10^10 steps). The inner part looks irregular and grows in proportion.

## The rare moves are one list, repeated (28 December 2026)

Only the moves `110` and `011` can prepare a halt. `c/repeats.cpp` (trusted) counts them for each long trip. After an irregular start every
return to the left end is the same: 413 times `110` and 294 times `011`. They leave exactly one frame on the right that is not regular (regular
is `1^(3j+4) 0^(3r+2)`), and one more `011`, made with at least 219 runs left of the head, removes it. From then on every frame on the right is regular.

| started in | moves run | same from move | returns, all with exactly these counts |
|---|---|---|---|
| A (this machine) | 5·10^9 | 624,123 | 248 |
| C | 5·10^9 | 64,641 | 267 |
| D | 5·10^9 | 530,994, with one break (below); without a break from 37,595,384 | 20, then 182 |

**A leftover can set off rare moves far from the left end.** The run from D keeps two frames that are not regular from its irregular start, far out on the right. After
20 regular returns the head reached them, between moves 10,249,021 and 14,004,658 (about steps 9·10^7 to 1.3·10^8), and made 171 moves `110` and 170 moves `011` there, always with
at least 4,271 runs left of the head. Then all frames were regular. So "a halt needs a trip to the left end" holds only once no such leftover stands on the right. In all three runs
that is now so after each return, and then a halt first needs a return that differs from the 413-move pass.

The repeated pass is the cycle at the left end, seen in the short map. So the hundreds of thousands of harmless single 1s in the table above are not that many independent
chances to halt. They are a few irregular passes at the start and one pass that is repeated a few hundred times.

**The frames further right do not repeat.** At a return, the frames nearest the head are all different when read eight at a time, and each return adds about 90
new words of eight frames, without slowing down (22,298 such words after 250 returns from A). The frames themselves take about 80 values. So the run hands
fresh irregular frames to every pass, and no finite description of the tape at the returns was found.

**Why the right side alone cannot give a proof** (`c/free_left.cpp`, a sample). Keep the right side exact, but let the list left of the head be anything
`orbit_shape` allows. From regular frames the risky move `110` then turns up about once in 24,000 to 290,000 moves `110`, depending on how the
unknown runs are drawn. The shortest play found has 134 moves, and in every play found the head had been at the left end at least twice before. So an
invariant has to tie the left list to the frames on the right.

## The left end as rules (26 December 2026)

The left end is now decoded in general. Write [e; S; t; g] for the tape `1^(3e) 0`, then `1^(3k+2) 0` for each k in the
list S, then `1^(3t+1)`, with the head in state D on the first of g blanks. A frame (n, g) is `1^n 0^g`; a new frame is put
right of the head's gap. In every run looked at, the first block has e = 1, 3, 5, 7, …: 3, 9, 15, 21, … ones. The bulk rules
work while S has two numbers. With fewer, one of these 16 rules applies (`lean/LeftEnd.lean`, kernel, for all e, t, k, any tape
further right and a gap g ≥ 12; the section above covers every gap; new cells on the left come from blank tape):

| e | S | t | becomes | new frame |
|---|---|---|---|---|
| 1 | empty | t | [1; 0^(t+2); 0; g-3] | |
| 3 | empty | t | [1; 0,0,0; 0; 6] | (3t+2, g-3) |
| ≥ 5 | empty | t | [3; 0,0; 0; 3e-11] | (3t+4, g-3) |
| any | 0 | t ≥ 2 | [e+2; 0^t; 0; g-3] | |
| 1 | 0 | 0 | [1; 0,0,0; 0; 6] | (2, g-6) |
| ≥ 3 | 0 | 0 | [3; 0,0; 0; 3e-5] | (4, g-6) |
| any | 0 | 1 | [3; 0,0; 0; 3e+1] | (4, g-9) |
| 1 | 1 | 0 | [1; 0,0; 1; 2] | (7, g-5) |
| 1 | 1 | 1 | [1; 0,0,0; 1; 5] | (4, g-5) |
| 1 | 1 | 2 | [1; 0,0,0,0; 2; 2] | (4, g-5) |
| 1 | 1 | ≥ 3 | [1; 0,0,0,0,1,0^(t-3); 1; 2] | (4, g-5) |
| 1 | 2 | t | [1; 0,0,0; 1; 3] | (3t+2, g-3) |
| 1 | k ≥ 3 | t | [1; 0,0,0,0; 0; 3k-5] | (3t+4, g-3) |
| 3 | 1 | t | [3; 0,0; 0; 4] | (3t+6, g-3) |
| ≥ 5 | 1 | t | [1; 0^(e-2); 1; 9] | (3t+2, g-3) |
| ≥ 3 | k ≥ 2 | t | [1; 0^(e-1); 2; 3k-2] | (3t+4, g-3) |

By test (`c/leftend.cpp check`, trusted) they already hold from g = 10 on, for e ≤ 21, k ≤ 12, t ≤ 12. Smaller gaps, where the
head meets the next frame, follow from the rules read three cells at a time.

**What a halt needs.** Exactly this: the head in D on a gap of **one** blank, followed by a single 1 and a blank (`halt_route`
in `lean/Route.lean`, `lone_one` in `lean/LeftEnd.lean`, kernel). Ordinary frames have 3j+4 ones, so a lone 1 has to be made
first, and then the gap before it has to end up at one blank.

**How often that happens** (`c/leftend.cpp lone`, random tapes, a sample). In 1.4·10^9 visits outside the stack rules a lone 1 stood
near the head about 3,800 times. 762 times it was the next thing right of the gap: the gap was 2 blanks in 750 cases, 0 in 12, and
never 1. A lone 1 is mostly made with a gap of 8 or 11 before it, and the stack rules take 3 at a time, which leads to 2;
a halt needs a second disturbance of that one gap. The known halting tape needs a start gap the runs have not shown.
These counts only see a 1 that is still there when the head is back at a turn; the section above counts all of them.

## For later

Find a tape that starts with the end word, goes on with regular frames and halts, or show that no excursion from the cycle leaves a lone `1` on the right. Best start now: the map of `lean/Three.lean`; show that the run never makes one of the two risky moves (`Risky`). Older plan (done): decode the left end in general, the base cases of the recursion, where the leftmost block `1^(3e)` is consumed and rebuilt and
the cell alignment of the round trip shifts by one or two. A halt can only come from there. Useful starting points:
`py/sweepmap.py run` (in 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC) steps the machine only in those places, and the
base calls seen in the first 10^7 steps have e ∈ {1, 3, 5, …, 11} and at most one block between the leftmost block
and the call. Then prove the base cases in Lean the way `lean/Sweep.lean` proves the bulk.

## Files

| path | what it is |
|---|---|
| `lean/Rules.lean` | the sweep rules, generated by `py/rules.py` (kernel-checked) |
| `py/rules.py` | writes `lean/Rules.lean` with `tools/py/bbtools/symtm.py` |
| `py/observe.py` | the observations above: turn tapes, block lists, shifted comparisons, head path, pre-halt counts |
| `c/bursts.c` | bursts of growth of one end of the tape |
| `c/prehalt.c` | entries into the halting state over 10^9 steps |
| `lean/Cycle.lean` | the two stack rules, the cycle at the left end, a tape that leaves it (kernel) |
| `lean/CycleTwins.lean` | the same for the two machines with this table (kernel) |
| `lean/CycleHalt.lean` | a tape of the cycle's form that halts, for the three machines (kernel) |
| `py/endcycle.py` | checks the numbers of `lean/Cycle.lean` and `lean/CycleHalt.lean` by direct simulation |
| `c/endcycle.c` | counts the returns of the cycle in a long run |
| `c/escape.cpp`, `c/lockin.c` | random tapes: how often the cycle breaks, how often a run falls into it |
| `c/rightside.c` | the real run: is the tape right of the end word regular |
| `lean/Three.lean` | the whole machine as a map on the next three cells, `halts_iff`, `orbit_shape`, `halt_needs_risky` (kernel), written by `py/three.py` and `py/three_tail.lean` |
| `c/three.cpp` | the same map as a fast program, checked against the plain machine |
| `c/risky.cpp` | counts the two moves that can prepare a halt |
| `c/repeats.cpp` | the rare moves of each trip to the left end, and how many different words of frames stand right of the head |
| `c/free_left.cpp` | random plays of the map with the left list forgotten |
| `py/lone.py` | what becomes of a single 1 when few runs are left of the head |
| `lean/LeftEnd.lean` | the 16 rules of the left end for gaps of at least 12, and the halt (kernel), generated by `py/leftend.py` |
| `c/leftend.cpp` | fast exact simulator with the stack rules; checks of the 16 rules; how often a lone 1 appears |
| `c/fallback.cpp` | where runs go that leave the cycle, with halts |

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`; `lean/Rules.lean`: the sweep rules, kernel only; `lean/Sweep.lean`: the exact sweep map in the bulk (`round_trip`), kernel only.
C (`tools/c/triage.c`): no halt in 1,000,000,000 steps. The bulk of every sweep never halts. `lean/Cycle.lean`: the cycle at the left end never halts, but it can be left; whether the run leaves it is open.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.406; right: sqrt,
exponent 0.559). After 1,000,000,000 steps: 65,159 cells visited (26,548 left of the
start, 22,689 right), 47,299 ones.

- left, step 847,495,279: `A>0 1 0^9 1^7 0^17 1^13 0^2 1^4 0^11 1^4 0^5 1^4 0^5 1^7 0^11 1^19 0^8 1^4 0^5 1^4 0^2 1^4 0^5 1^16 0^8 1^16 0^11 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^5 1^7 0^5 1^7 0^2 1^7 0^2 1^10 0^2 1^4 0^2 1^16 0^2 1^10 0^11 1^4 0^8 1^10 0^2 1^13 0^2 1^4 0^2 1^7 0^2 1^7 0^17 1^7 0^2 1^7 0^17 1^19 0^8 1^4 0^2 1`
- left, step 937,230,700: `A>0 1 0^9 1^7 0^17 1^13 0^2 1^4 0^11 1^4 0^5 1^4 0^5 1^7 0^11 1^19 0^8 1^4 0^5 1^4 0^2 1^4 0^5 1^16 0^8 1^16 0^11 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^2 1^4 0^5 1^7 0^5 1^7 0^2 1^7 0^2 1^10 0^2 1^4 0^2 1^16 0^2 1^10 0^11 1^4 0^8 1^10 0^2 1^13 0^2 1^4 0^2 1^7 0^2 1^7 0^17 1^7 0^2 1^7 0^17 1^19 0^8 1^4 0^2 1`
- right, step 808,222,587: `1^9 0 1^2 0 1^8 0 1^2 0 1^2 0 1^5 0 1^5 0 1^11 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^2 0 1^14 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^11 0 1^5 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^8 0 1^5 0 1^2 0 1^5 0 1^14 0 1^2 0 1^8 0 1^8 0 1^8 0 1^2 0 1^5 0 1^17 0 1^11 0 1^2 0 1^2 0 1^2 0 1^5 0 1^5 0 1^2 `
- right, step 823,887,051: `1^9 0 1^2 0 1^8 0 1^2 0 1^2 0 1^5 0 1^5 0 1^11 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^2 0 1^14 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^11 0 1^5 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^14 0 1^8 0 1^5 0 1^2 0 1^5 0 1^14 0 1^2 0 1^8 0 1^8 0 1^8 0 1^2 0 1^5 0 1^17 0 1^11 0 1^2 0 1^2 0 1^2 0 1^5 0 1^5 0 1^2 `

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 20, history 1 up to width 20, history 2 up to width 13, history 3 up to width 12, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 20, p = 3 up to width 20, p = 4 up to width 20, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: D with 0 under the head, 1 right, 0 two right.

## Pages

- [`pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/explainer.html`](../../pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/explainer.html)
- [`pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/proof-status.html`](../../pages/holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/check.sh
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/py/endcycle.py check && python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/py/endcycle.py halt
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py test 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC
python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/sweepmap.py validate 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC 2e6
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`](../1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD`](../1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F; it is this table started in state D

<!-- end of related machines -->
