# Leads 7 Dec item 27: maps for five November pages (thread "Map singleton-family November machines")

Tools here (all plain C/Python, no repo dependency):
- `sim.c`, `simr.c` (RLE tape at events: L/R = new left/right record, l/r = arrival at left/right end), `simruns.c`
  (tape as 1-run.0-run pairs), `tokrle.py` (repeat groups of tokens), per-machine parsers below.
- Build: `gcc -O2 -o /tmp/simr simr.c; gcc -O2 -o /tmp/simruns simruns.c`.

Table relations (dist.py: distance over the 720 renamings and the mirror image, against the 608 list):
- 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC = 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB started in its state C (same direction).
- 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE = mirror of 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE, started in its state C.
- 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- and 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA--- are ONE table (mirror image,
  the second is the first's table started in state B), with 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- (state E) as the third start.
- 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA: same table as 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE and
  1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC (already on its page).

## 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE (counter list): the marker stack

Tape (right part active): numbers n written (01)^n, separated by single 0; some separators are markers `00`/`10`.
Only the RIGHTMOST marker is active; the head sweeps from the right end back to it (sweeps are short when the active
marker is near the end). Write the active part as `a M b1 0 b2 0 ... 0 bk 0F0` (k even in every observation).

Per sweep (measured, steady state, 10^9..10^10 steps):
- M alternates 10 -> 00 -> 10; on 10->00 a -= 1, on 00->10 b1 -= 1;
- b_i += (-1)^i for 2 <= i <= k-1 (even-indexed grow, odd-indexed shrink, one unit per sweep), b_k += 2;
  the tape grows one (01) per sweep.
In separator terms: separators after odd b's move left one unit per sweep, separators after even b's stay fixed.

Events (when a count reaches 3):
- E1: an odd b_j (3 <= j <= k-1) reaches 3: it is deleted and its two neighbours get a new marker between them
  (b_{j-1} 10 b_{j+1}); a new last counter 4 is appended. The new marker is now active (old one frozen).
- E2: a or b1 reaches 3: that count and the active marker are deleted; the marker to the left becomes active again;
  a new last counter 4 is appended.
`m2model.py` implements this; `m2cmp2.py m2_events_full_4e9.txt` compares event by event with the real run from
9.2e8 to 4e9 steps: the marker structure after each event matches in 230 of 281 events; counts differ by up to 13 because
the 3-6 sweep transients of E1/E2 are not modelled; the 51 structural misses are double events (two counts small at
once, e.g. `42 10 42`) and the stack running out at the left end (`0010 37 00 199 ...` frozen prefix).

## 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- (layered x3) and its twin 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---

Left part active (in the first machine's orientation). Blocks (011)^n separated by S = (01)^3 10110; the leftmost count x.
Left-end visits ("C0" records) run three phases (measured on 2.5e8..3e9 steps):
- A (load): x 0/T y: per two visits x += 3, y -= 1: the first block n1 is turned into budget x ~ 3 n1.
- B (convert): blocks to the right are converted one by one: block y becomes 5y - 14 (13 -> 51 -> 241 -> 1191, 44 -> 206,
  all exact in the run), each costing 2y - 7 of the budget (19 per 13, measured over 387 conversions).
- C (append): if the conversion front reaches the right end with budget left, new blocks 13 are appended, 6 budget each.
When x reaches 0 mid-block the block stays split (`m T y`, partially converted) and the next left visit starts phase A
with the first converted block. Reset lists (x = 0) seen: [13,13], [51,20,13x3], [86,51x3,44,13x8], [241,241,191..],
[1191,641..], [3340,44,13x387], [206,51x387,11,21,13x429], [241,241x5,141 T19 51,51x379,...], [1191,...], [4642,1191x2,1012,241x4,...].
So the tape is a list of levels 13 -> 51 -> 241 -> 1191 (block size 5^j-ish), consuming the first block multiplies
budget by 3 and converting a block multiplies its size by 5 at cost 2: an Ackermann-like level counter.
The twin (mirror table, start B) shows the same block sizes 13, 51, 241, 1191 (blocks (101)^n separated by 10011011010).

## 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA (blocks 6j+1)

Tape = reservoir (100)^R at the left, then levels: blocks 1^(6j+1) 00, j = 1, 2, 3, ..., grouped by level with counts c_j.
The head reaches the right end only at phase changes. At each phase change (right records; 4.7e8..1.7e10 steps):
- c'_{j+1} = floor(c_j / 2) for every level (checked on 8 levels over 6 phase changes; off by one at levels >= 7),
- c'_1 ~ R/2, and a new reservoir R' ~ 2.5 c_1.
Example 5.54e9 -> 6.83e9: R 8149, c = 937 1644 181 329 37 64 8 11 -> R 2464, c = 4071 467 822 90 164 18 31 3 5.
The counts alternate (small, big) between phases. Junk blocks between levels (e.g. 11, 7, 17, 23) look like the
remainders of the halving.

## 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC (run conversions)

Right part active. Runs of W = 1011/0111 (4 cells) and w = 10/01 (2 cells), separated by markers
a = (01)^6 0110 1111 0 (runs `[1.1]x6 2.1 4.1`), b = `[1.1]x6 2.1 1.2`, c = `[2.1]x2`.
Steady phase: last runs `W^X w^Y`: one W becomes three w every 4000/2000 right records (X -2000, Y +6000).
When X runs out the head walks back converting runs (W^n -> w^~2n while walking back, W^n -> w^n across a c marker).
Run lengths left behind: 988/991, 1982, 3967/3970, ... (doubling).

## Update 7 Dec (late)

- 1RB1LD...: py/levels.py on 2e10 steps: from 2.4e6 steps on, at all 41 phase changes c'_(j+1) - c_j/2 is in -3..+1 on
  levels 2..6, c'_1 - c_0/2 in -6..+6, c'_0/c_1 between 1.6 and 2.94 (2.4..2.7 mostly). Two phases ~ x1.25.
- 1RB0LC_1LA0RD...: the 2e11 run reaches 29691 = 5*5941-14 (1.09e10 steps) and 78582 at 1.45e11.
- 1RB---...: 61,627 still in place at 2.9e11 steps.
- Lean: Rules.lean for four machines, all checked. The 1RB--- round trip needs count_first=True, max_seg=40.
- Patch queued: merge-train/incoming/singleton-nov-maps.patch.
