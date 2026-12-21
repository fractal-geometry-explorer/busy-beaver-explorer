# Item 49 (14 Dec 2026 list): the bouncers that no accelerator passed 10^11

Thread "Accelerate the 28 stuck bouncers". Machines: the 26 that rleaccel_auto ran in accel51/SUMMARY.md (the "28" counted
two blockjump rows twice). Two are no longer open problems for this item: `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` (decided
by an outside Rocq proof) and `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` (PR 93 engine, tape 2^2764). That leaves 24.

## 1. Why the generic accelerators stall: the tapes do not compress

Greedy parse of the tape at 10^9 steps into periodic runs (period <= 24, at least 3 copies) and single cells; "cells per
token" is how much a sweep-level macro step could save at best. 17 of the 24 sit at 3 to 7 cells per token: their bulk is
an aperiodic word (the rule-102 running XOR, the G08/G09 unary lists, ...), so any engine that crosses runs in one step,
symbolic or not, still pays for every token on every sweep. For those, the cost of an exact run is fixed by the growth law
below: about t/(cells per macro step) operations, and nothing generic beats a fast chunk engine.

Compressible ones (cells per token at 10^9): the Collatz-like `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` (1,195), G06
`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` (313), G06 `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` (68), the two G05 particle
machines (52 to 54), the FIFO queue `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` (21), `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`
(16). The G05/G06/FIFO ones already have their own decoded accelerated runs to 10^12 to 3·10^13.

## 2. New tool: wordrun (variable-word sweep accelerator)

`wordrun.cpp` (here and in the patch as tools/c/wordrun.cpp): an exact macro simulator whose tape is two stacks of
(word, count) tokens with words of any length 1 to 64, so 7-cell and 6-cell words coexist (fixed-block tools cannot do
this; that is why rleaccel stalled on the Collatz-like machine, whose tape mixes b = 1^6 0 and c = 1^5 0). Jumps:
- crossing rule per (state, side, word); a whole run when one copy returns the same state;
- boundary cycle: u^k Z s> w^n with |u| = g|w|: if single steps on the window u^d Z w^g end with the head leaving on the
  far side in state s and the window reading u^(d+1) Z, then every group of g copies does the same (the head only sees
  u-cells, Z and its own copies), so floor(n/g) groups go in one step. This is the moving defect of a round;
- shift rule (the head steps back into the previous copy).
Exactness: `wordcheck.c` compares full tapes with a plain run; 0 differences on 1,091 snapshots to 3·10^9 of the
Collatz-like machine and on 253 to 1,233 snapshots to 3·10^8 of five other holdouts (G05, G06, G09 rule-102, the FIFO
machine, G09 `1RB0RC_1LC0RB_...`); same number of 1s as chunkrun.c at step 300,001,032,299.

Screen (40 s each, seeds = the periodic words of the 10^9 tape, all rotations; seeds.txt): only the Collatz-like machine
gains (10^12.4 in 40 s vs 10^11 for chunkrun). The others stay at or below plain speed, as section 1 predicts.

## 3. Deep runs (longrun jobs, owner "Accelerate the 28 stuck bouncers")

- `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB-wordrun`: 379,940,210,132,428,084 steps, no halt (was 1.32·10^11); paused
  (stopped) after 2 chunks because each chunk only doubles the depth.
- `<machine>-chunkrun-1e13`: ten open machines whose deepest exact run was 10^10 to 5·10^12 now reach 10^13 with no halt
  (chunkrun.c, 16-cell memoised chunks, 1.5 to 2.5·10^9 steps/s); ones, width and tape hash in each job's RESULT and
  in the status claims. Patch: merge-train/incoming/item49-stuck-bouncers.patch.

## 4. Growth laws (growth.tsv)

Width of the visited tape (chunk-granular) from chunkrun progress lines every 10^9 steps to 10^11, fitted on 10^10..10^11.
- width ~ t^0.5 (beta 0.49 to 0.54): 18 machines, the bouncer shape (one sweep per new cell); t/W^2 = 0.15 to 1.9.
  Confirmed to 10^13 by the deep runs (e.g. `1RB0RE_1RC1RE_...`: width x10.06 for t x100).
- width ~ t^0.32 to 0.41: the two G05 particle machines, G06 `1RB0RD_...`, G07 `1RB1RA_1LC0LF_...`, the FIFO machine,
  G07 `1RB1RE_1RC0RF_0LD---_..._0RE1LC` (counter-like: each new cell costs more than a sweep).
Cost of a deeper exact run for a beta = 0.5 machine at 2.5·10^9 steps/s: 10^14 in about 11 hours, 10^15 in about 5 days.
Past that only decoded models help (rule-102 bitset/Lucas engine of accel51 section C; the list maps of G08/G09).

## 5. What would go further

- Collatz-like machine: a second-level jump over whole rounds (Lean already proves one round: b^(k+2) -> b^(k+1), m -> m+10,
  80k+307 steps) would make each phase O(1); wordrun currently spends about 40 macro steps per round.
- Everything else: decode first (accel51 sections B to D); no generic tool will pass about 10^15.
