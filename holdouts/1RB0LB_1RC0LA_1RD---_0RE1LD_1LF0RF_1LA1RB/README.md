# 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB

bbchallenge id 3389. One of the six-state holdouts whose halting from blank tape is open. Group G01.
**Family:** Glider collider: a bouncer whose background carries gliders, with a counter at the slow end.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 1RC | 0LA |
| C | 1RD | --- |
| D | 0RE | 1LD |
| E | 1LF | 0RF |
| F | 1LA | 1RB |

## What it does

The question is open. The head shuttles out from the left end over a periodic background, rewriting the word `1^8 00` as `(011)^3 0` on the way right and back on the way left (shift rules proved in Lean). It turns back at the first defect of the background or passes it, depending on the defect's current shape, so the defects work like the digits of a counter, and the far right end is reached only when all of them let the head through. The defects also move, as gliders between a glider gun at the left end and a slowly growing structure at the right end. No map between macro configurations is known yet, so neither halting nor non-halting is in reach.

### A word rewritten on every sweep

Apart from a few defects the tape is one word repeated. When the head has just come back to the left end, the word is `1111111100` (eight 1s, two 0s). Sweeping right, the head turns each copy into `0110110110`, i.e. `(011)^3 0`, 3 steps a cell; sweeping left, it turns them back, 3.8 steps a cell. So the tape flips between two phases, and a sweep costs time proportional to its length.

| sweep | word crossed | word left behind | steps per word |
|---|---|---|---|
| right, state E | `1^5 00 1^3` | `1100110110` | 30 |
| left, state A | `(011)^3 0` | `1^4 00 1^4` | 38 |

Each return of the head to the left end adds two cells there (a word every five returns), so the left side grows like the square root of the time.

### Gliders between a gun and a pile

![defect picture](../../pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/defects.png)

One row every 7 returns of the head to the left end (time runs down), 4·10^8 steps; dark where the tape differs from itself 10 cells further, i.e. where the background is broken. The upper-left edge is the left end of the tape.

A defect in the background is not static: every sweep reshapes it (it cycles through about seven shapes such as `1^4 00 1^12`, `1^20`, `1^4 0^4 1^4`) and moves it. These moving defects are gliders, the dark lines in the picture.

1. Now and then the right end of the tape grows by 3 or 4 cells (a burst).
1. Within one excursion of the head the left end reacts: it shows `0^5 1^6` and a new glider is born.
1. The glider moves right, at first fast, then slower; gliders that meet merge into one.
1. Merged gliders pile up near the right end, and the next burst follows.

The bursts get rarer as the tape gets longer (33 in 3·10^9 steps, the last at 1.26·10^9), so the right side grows like a logarithm.

Defects as digits. The head does not cross the whole tape every time. Leaving the left end it crosses the background up to the first defect, and there it either turns back or passes, depending on the defect's shape, which changes at every visit. Around 2·10^8 steps the first defect lets the head through on 2 of every 7 visits (the excursions follow the pattern long, short, long, short, short, short, short), so the second defect is visited 7/2 times less often, and so on: the defects form a counter, and the right end, reached only when every defect lets the head through, moves at the rate of the counter's overflows.

### Halting needs a defect at the left end

The only halting transition is C reading 1. C is entered when B reads a 0 and writes a 1 moving right, so a halt needs `B>0 1`: in the background the cell after such a 0 is always 0, so the halt can only come from a defect at the turning point. All gliders seen move away from the left end, so there is no visible path to a halt, but the collision rules have not been worked out, so nothing is proved either way.

The same table, mirrored and started in another state, is the holdout 1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF, which shows the same gliders.

## Particle model

### Seven shapes, a carry and a birth

Seen at the returns of the head to the left end, the tape is the left end, background words `1^8 00`, a dozen defects (the gliders) and the right-end word. A small program, `py/particles.py`, computes the next return from the current one glider by glider: each glider the head reaches changes by an exact run of the machine on a few dozen cells around it. Nothing else is assumed. This model reproduces the machine exactly: at every one of the 55,393 returns up to 10^10 steps it predicts the next configuration, and run on its own from step 1,045 it is equal to the exact macro simulator at all 5,335 checkpoints up to 10^16 steps (53 million returns).

A lone glider goes through seven shapes. Each visit of the head changes the shape to the next one; two shapes of the seven let the head through, the other five turn it back. So a glider is a digit that passes a carry on 2 of its 7 visits, and over 7 visits it moves 26 cells to the right.

| shape | cells | when the head arrives it | moves (cells) | becomes |
|---|---|---|---|---|
| g0 | `1^16 00` | turns back | +8 | g1 |
| g1 | `1^4 00 1^12 00` | turns back | −2 | g2 |
| g2 | `1^20 00` | **lets through** | +8 | g3 |
| g3 | `1^4 00 1^4 00` | turns back | −2 | g4 |
| g4 | `1^12 00` | **lets through** | +8 | g5 |
| g5 | `1^4 0000 1^4 00` | turns back | +8 | g6 |
| g6 | `1^4 00` | turns back | −2 | g0 |


Because glider k+1 is visited on 2 of every 7 visits of glider k, glider k moves at (26/7)·(2/7)^(k−1) cells per return: 3.714, 1.061, 0.303, 0.087, 0.025, 0.007 cells per return for the first six. In a free run of 35 million returns the measured medians agree to the fourth digit. Faster gliders catch up with slower ones; when two come within one word they form a merged cluster for a few visits and then either become one glider (most often), separate again (about a third of the time), vanish together (a few times), or send the head back shifted (below).

**Odd returns and births.** Normally the sweep coming back to the left end is in step with the background. It comes back shifted by 3 cells (an odd return) when the head turned at the right end in the state `1^12` (the right end then grows by 3 cells and becomes `1^4 00 1^4`, which turns the head back once and becomes `1^12` again: a two-state last digit), or when it turned at certain merged pairs such as `1^12 0000 1^4 00`. A shift of 3 is invisible to most gliders but changes g4 into a short-lived variant (`1^4 00 11 00 11 00`, `1^10 00 11 00`, `1^6 00`, `1^8 0000 1^4 00`, then g1 again) that passes the carry one visit later. At the left end an odd return is answered, three visits later, by a new glider g1 seven cells from the end: that is the glider gun. Two odd shifts cancel, so the return is either even or odd and the left end only ever sees these two cases. Every birth in the runs comes from an odd return and every odd return makes a birth (49 up to 10^10 steps; 112 in the free run, 80 of them made by the right end `1^12`).

![glider tracks](../../pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/particles.png)

The particle model run for 35 million returns (about 4·10^15 steps): one dot per glider every 20,000 returns, by its distance from the right end (log scale); time runs down. New gliders (orange) appear at the left end, run right ever more slowly and merge; about a dozen are alive at any time.

**In Lean.** `lean/Gliders.lean` has 15 theorems checked by Lean's kernel, one for each visit: the head starts at the left end with a+1 background words before the glider and b+2 after it, and reaches the next return, for every a and b, with the exact step count. They cover the seven shapes, the four variant shapes, the odd returns through g2 and g4 (with the birth of the new glider), and the two states of the right end.

**Halting.** In this model the machine can halt only inside one of the local runs. None of the about 200 distinct local runs met in the run from blank tape halts. But that set is not closed: colliding gliders make new defects, and some of them halt. Two gliders that meet merged into ordinary shapes in every case tried (all 242 pairs of shapes and phases), but three need not. In `lean/Collide.lean`, gliders g0, g1, g2 placed 3 and 2 words apart merge into one defect, which sends the head back shifted (an odd return, so the left end emits a new glider) and then becomes `1^8 0000 1^8 0 1^4 00`. On the next visit state C reads a 1 in the middle of the tape, after 140,316 steps (`collide_halts`, checked with `native_decide`). A search over all 16,807 placements of three gliders with gaps of 0 to 6 words finds 143 that halt (`py/collide.py search`). So no bound on glider shapes alone can prove non-halting: a proof has to show that the glider gun never lines up three gliders like this. Some intermediate shapes of these halting paths do occur in the run (for example `1^12 0 1^4 00`, 9 times in 10 million returns), each time without the third glider.

## Do three gliders ever meet? (27 December 2026)

Three colliding gliders are the only known way to a halt (143 of the 16,807 placements of `py/collide.py search`,
gaps 0 to 6 words, halt within 2·10^6 steps; 13 of the 8,575 with both gaps at least 2). `py/triples.py` runs the
exact particle model freely and counts, at every return of the head to the left end, the places where gliders come
within G = 6 background words of each other (trusted, Python):

| returns | pair episodes (a gap of at most 6 words) | triple episodes (two consecutive gaps of at most 6) |
|---:|---:|---:|
| 1 to 3·10^6 | 86 | 7, at returns 72, 166, 489, 493, 7,275, 34,940, 34,998 |
| 3·10^6 to 3.5·10^7 | 42 | 0 |

So in the run every close approach of three gliders happened while the tape was short (the last at return 34,998,
before step 10^10); in the 35 million returns after that (to about 4·10^15 steps) two gliders came close 128 times
in all and never a third. None of the seven early triples halted.
This fits the speeds: glider k moves at (26/7)(2/7)^(k−1) cells per return, so a new glider overtakes the slow ones
only after they have merged, and a pair stays close for only a few visits. A halt would need a third glider to
arrive during one of these rare, short pair episodes, and their rate falls (86 in the first 3 million returns, 42 in
the next 32 million). This is a measurement, not a bound: a proof still has to control the spacings the glider gun
produces.

**Where new gliders start** (`py/births.py 35e6`, same run). There were 112 births. 92 came from odd returns made by
the right end in state `1^12`, one glider each (in the first 231 returns, while the tape was short, a few of them
only 4 to 23 returns apart). The other 20 came in 10 *double births* at merged pairs near the left
end (`1^12 0000 1^4 00` turning the head): a second odd return follows 4, 18 or 23 returns after the first. After 4
returns the gaps are unchanged; after 18 or 23 returns the two new gliders stand 8 or 11 words apart, and they merge
within about 20 returns (a close pair at gap 6, then one glider). So after the start-up the only births that start
gliders close together are double births, and they start two, never three. Since return 35,000:

- every other birth started its glider at least 532 words behind the glider ahead of it (at least 935 returns after
  the previous birth, while that glider moves about 0.37 words a return);
- in the double births that made a close pair (returns 678,374, 3,411,203 and 7,834,375), the glider ahead was
  4,740, 547,288 and 645,819 words away.

A triple therefore needs a third glider within a few words of a double birth, i.e. a birth within a few dozen returns
of the previous one, or of two slow gliders far out while they merge. Neither happened after return 35,000: births
get rarer as the right end grows (the intervals between them grow from thousands to millions of returns), so
the gaps they leave grow too. To make this a proof, one would show that the right end makes odd returns ever more
rarely, which is the counter at the slow end, and that pairs far out merge before a third glider can arrive.

## Many returns at once: no halt in 10^100 steps (28 December 2026)

Proved in Lean; the long run itself is evaluated by compiled code.

At a return of the head to the left end the tape is `000 1100`, then background words `W = 1^8 00` with gliders between them. Say that the head *visits* a half line when it comes to it from the left and goes back.
`lean/Digits.lean` proves what one visit does:

- Over a background word the head passes, both ways, and leaves it as it was (106 steps).
- A glider goes from shape G0 to G1, …, G6 and back to G0. The head turns back at it, except in the shapes G2 and G4, where it goes on and visits what stands behind.

So the gliders are the digits of a counter in base 7. After v visits of the first glider the second one had about 2v/7, the third about 4v/49, and so on. The theorem `returns` turns this into N returns at once, for every N, every number
of gliders and any tape behind them, if the gaps are large enough. The N returns take at least 53·N·(N−1) steps.

The program `lean/Jump.lean` uses this. It reads the tape at a return, takes as many returns at once as the gaps allow, and runs the returns in between (where gliders meet, or a new one is born) on a tape written as repeated words
(`tools/lean/TM/WordRuns.lean`, for any machine). The reading and the choice of N need no proof, because their result is checked. Results:

- `lean/Long.lean`: this machine makes 10^100 steps from blank tape without a halt (before: 10^16 in Lean, 8.12·10^19 computed).
- `lean/LongMirror.lean`: the same for [1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF](../1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF/README.md), whose table is the mirror image of this one, started in state E.

One power of ten of steps takes about 2,000 to 4,000 returns that have to be run one by one, and the tape gets longer descriptions, so the time grows with about the square of the exponent.

A trial version in Python, not proved, went on to 10^28.6 returns (about 10^58 steps): 575 births, and 51 gliders on the tape at the end.

**What it does not show.** Nothing about later steps. A halt needs a bad meeting of gliders (see "Do three gliders ever meet?"), and the theorem says nothing about meetings.

## What is established

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (C1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| native | **No halt in the first 10^100 steps.** A program that takes many returns of the head at once, proved right in Lean and evaluated by compiled code. | `holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/lean/Long.lean`, `LongMirror.lean`, `Jump.lean` |
| kernel | **Many returns at once, for every row of gliders.** What N returns of the head do to any row of gliders whose gaps are large enough. | `returns`, `adv_ok`, `holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/lean/Digits.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 32,978 cells have been visited and 22,841 of them hold a 1. | `holdouts/triage.json` |
| kernel | **The two sweeps over the background.** Going right, E crosses `(1^5 00 1^3)^n` in 30n steps and leaves `(1100110110)^n`, a rotation of `(011)^3 0`; going left, A crosses `((011)^3 0)^n` in 38n steps and leaves `(1^4 00 1^4)^n`. At the left end, `A> 0^3 1^2 0^2 (1^8 00)^(n+1)` turns and crosses all n+1 words to the right in 30n+49 steps. | `e_sweep`, `a_sweep`, `left_end`, `lean/Rules.lean` |
| trusted | **The right end grows in rare events.** Up to 3·10^9 steps the right end of the tape grows in 33 short bursts after the start-up (at steps 3029, 7914, 14085, 27710, …, 536503257, 802505958, 1259208777), each adding 3 or 4 cells with the same local pattern (`…(011)^5 E>00` then `F>000`, `E>1100`); between 1.26·10^9 and 3·10^9 there is none. | `py/analyse.py records` |
| trusted | **Each right-end event makes the left end emit a glider.** The left end shows the shape `0^5 1^6`, the birth of a new glider, shortly (one excursion of the head) after every one of the 33 bursts (the delay grows from 218 to 135818 steps); 41 births up to 1.26·10^9 steps, so a few births come without a burst. | `py/sweeps.py`, the defect view |
| trusted | **Defects act as the digits of a counter.** Between consecutive returns of the head to the left end (state A), near 2·10^8 steps, the head turns back at the first defect, about 9,300 cells out, on 5 of every 7 excursions and passes it on 2 (pattern long, short, short, short, short, long, short, repeating). | `py/analyse.py excursions` |
| trusted | **A particle model reproduces the run.** Computing each return from the previous one glider by glider, with an exact run of the machine on a short window around each glider the head reaches, gives the machine's configuration at every one of the 55,393 returns of the head to the left end from step 1,045 to 10^10; run on its own it equals the exact macro simulator at 5,335 checkpoints up to 10^16 steps. | `py/particles.py check 1e10`, `py/particles.py far 1e16` |
| kernel | **Each glider visit, for every distance.** 15 theorems: from the left end with a+1 background words before a glider and b+2 after it, the head reaches the next return with the glider in its next shape (seven shapes and four variants), including the odd returns through the right end `1^12` that make the left end emit a new glider, for every a and b. | `g0_turn` … `end_absorb`, `lean/Gliders.lean` |
| trusted | **Glider speeds.** A glider passes the head on 2 of its 7 shapes and moves 26 cells per 7 visits, so glider k moves at (26/7)(2/7)^(k−1) cells per return; in a free run of 35 million returns the medians are 3.7145, 1.0611, 0.3032, 0.0868, 0.0247, 0.0072 (model 3.7143, 1.0612, 0.3032, 0.0866, 0.0248, 0.0071). | `py/particles.py long` |
| trusted | **New gliders come exactly from odd returns.** A return sweep shifted by 3 cells (made by the right end in state `1^12` or by a few merged pairs) makes the left end emit a glider `1^4 00 1^12 00`, and every new glider comes from one: 49 up to 10^10 steps, 112 in 35 million returns (80 from the right end `1^12`). | `py/particles.py long` |
| native | **Three colliding gliders can halt it.** A tape with the left end, 6 background words, gliders g0, g1, g2 (`1^16 00`, `1^4 00 1^12 00`, `1^20 00`) 3 and 2 words apart, and the right end 40 words further halts after 140,316 steps: the three gliders merge, the merged defect sends the head back shifted (an odd return) and then becomes `1^8 0000 1^8 0 1^4 00`, and on the next visit state C reads a 1 in the middle of the tape. Checked on the list simulator of the shared library by compiled evaluation. Halting defects therefore exist; whether the run from blank tape ever builds one is the open question. | `collide_halts`, `lean/Collide.lean`, written by `py/collide.py lean` |
| trusted | **Which glider collisions halt.** Of the 16,807 placements of three gliders (any of the seven shapes, gaps of 0 to 6 words) after the left end, 143 halt within 2·10^6 steps; with both gaps at least 2 words, 13 of 8,575 do. Some intermediate shapes of the halting paths, such as `1^12 0 1^4 00`, also occur in the run from blank tape (9 times in 10^7 returns), each time without the third glider that would complete the collision. | `py/collide.py search`, `py/collide.py trace g0,3,g1,2,g2` |
| heuristic | **Gliders, merges and a counter.** In the defect picture gliders leave the left end, travel right at about 0.4 words per return of the head to the left end, slow down, merge with each other and pile up as nearly stationary defects some 50–400 words from the right end. The time between bursts grows irregularly (ratios 1.1 to 2.5), which is why the right side grows like a logarithm while the left grows like a square root. | the picture `pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/defects.png` |
| heuristic | **Where a halt would come from.** The machine halts only on C reading 1, i.e. after B reads a 0 that has a 1 just right of it. In the background this never happens. In the particle model a halt can only come from a local run at a defect; the defects seen in the run never halt, but collisions of three gliders can make defects that do (see above). No probability estimate is attempted: births and merges are not random. | `step_none_iff` (kernel) and observation |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a bouncer-like shape) (fitted exponent 0.473). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a counter or of a Collatz-like map whose values are written on the tape (fitted exponent 0.077). | `tools/py/bbtools/triage.py` |
| open | **Does it halt from blank tape?.** Not known. Next step: glider collisions can halt the machine (three gliders placed 3 and 2 words apart do, see `lean/Collide.lean`), so a bound on the glider shapes alone cannot prove non-halting. A proof has to control which collisions the left end's glider gun actually produces: the phases and spacings of new gliders, which are set by the odd returns. Conversely, a halt from blank tape would need such a collision in the run; none occurs up to 10^16 steps. | README.md, Further work |

Levels: kernel = checked by Lean's kernel; native = Lean with `native_decide`; trusted = a computation in this repository (C or Python) that is not formally verified; heuristic = an argument or an observation of pictures, not a proof.

## Further work

Glider collisions can halt the machine (three gliders placed 3 and 2 words apart do, see `lean/Collide.lean`), so a bound on the glider shapes alone cannot prove non-halting. A proof has to control which collisions the left end's glider gun actually produces: the phases and spacings of new gliders, which are set by the odd returns. Conversely, a halt from blank tape would need such a collision in the run; none occurs up to 10^16 steps.

## First look

Growth class **exp/sqrt** (left: sqrt, exponent 0.473; right: exp,
exponent 0.077). After 1,000,000,000 steps: 32,978 cells visited (23,720 left of the
start, 133 right), 22,841 ones.

- left, step 971,123,408: `A>0 0^2 1^2 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 `
- left, step 986,770,586: `A>0 0^2 1^2 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 0^2 1^8 `
- right, step 536,503,257: `0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 `
- right, step 802,505,958: `0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 0 1^2 0^2 1^2 0 1^2 `

## Files

- `py/particles.py`, `c/returns.c`: the particle model and the run it is checked against (`check`, `far`, `rules`, `long`; also for the mirror machine, option `mirror`).
- `py/gliders_lean.py`: writes `lean/Gliders.lean`, the glider visits as Lean theorems.
- `lean/Digits.lean`, `lean/Jump.lean`, `lean/Mirror.lean`: many returns at once, the program, and the mirror machine; `lean/Long.lean`, `lean/LongMirror.lean` (run by `lean/check_long.sh`): the long runs.
- `py/collide.py`: three-glider collisions (`search`, `trace`) and `lean/Collide.lean`, a three-glider tape that halts (`lean`).
- `lean/Rules.lean`: the shift rules, generated by `py/rules.py` with `bbtools.symtm.prove` (shared helper: `holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/sweeps.py`).
- `py/analyse.py image`: the defect picture `pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/defects.png`; `py/analyse.py records`: the bursts of growth at the slow end (up to 3·10^9 steps, several minutes).
- `c/snap.c`, `py/sweeps.py`: the snapshot simulator and helpers shared by the six G01 machines studied together (see the docstring of `sweeps.py`).

## Deep exact run

No halt in the first 8.12x10^19 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 10 cells ran
from blank tape to step 81,296,466,142,732,374,722. It is exact, and at this block size it agrees with the
direct simulator after 2,000,097,599 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/explainer.html`](../../pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/explainer.html)
- [`pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/proof-status.html`](../../pages/holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/lean/check.sh
python3 holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/py/rules.py && git diff --exit-code holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/lean/Rules.lean
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF`](../1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
