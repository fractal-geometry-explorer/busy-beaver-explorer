# 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA

bbchallenge id 26127, group G10, family F08 (a counter beside a chaotic edge). Whether it halts from blank tape is
**open**. Family: **bouncer with a multi-digit counter of 011 blocks**, regular in its first three digits and
irregular beyond.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0RC |
| C | 1LF | 0RD |
| D | 1RA | 1LE |
| E | 0LC | --- |
| F | 1LD | 0LA |

## What it does

The tape grows to the left, one sweep at a time; at the end of each sweep the head extends the tape on the left in
state D. Read from there, the tape is blocks `a = 011` repeated, separated by short separators (`1`, `01` or
`111`; a few other words occur only near the right end):

    a^n0 S1 a^n1 S2 a^n2 S3 a^n3 S4 a^n4 ...

At step 3·10^9 (sweep 21,693; `c/leftsnaps.c`, `py/levels.py`):

    a^21693 01 a^4 1 a^5433 1 a^4 01 a^21 1 a^5 111 a^1395 1 a^69 01 a^101 111 a^59 01 a^65 01 a^44 1 a^42 ...

Each sweep runs right from the left end over the first block, rewrites the separators it meets and turns back
somewhere, zigzagging back and forth across the small blocks on the way. It acts like an odometer whose digits are
the separators:

- **Level 1** (S1, n1, S2) is exactly periodic with period **8 sweeps** from sweep 10 on, and n0 grows by one per
  sweep. The configuration at the start of each of the eight sweeps of the cycle, and how far that sweep changes
  the tape (n0 odd or even):

  | row | S1 | n1 | S2 | n0 | the sweep starting here changes |
  |---|---|---|---|---|---|
  | 1 | 1 | 4 | 1 | odd | deep into the tape (a carry) |
  | 2 | 1 | 4 | 1 | even | S1 only: `1` becomes `01` (Lean `sweep_1`) |
  | 3 | 01 | 4 | 1 | odd | S1 and n1: `01` becomes `111`, n1 − 1 (Lean `sweep_01`) |
  | 4 | 111 | 3 | 1 | odd | up to level 2 |
  | 5 | 1 | 4 | 01 | odd | up to level 2 |
  | 6 | 1 | 5 | 111 | even | S1 only (Lean `sweep_1`) |
  | 7 | 01 | 5 | 111 | odd | S1 and n1 (Lean `sweep_01`) |
  | 8 | 111 | 4 | 111 | odd | deep into the tape (a carry) |

  The four sweeps marked Lean are proved for every length of the blocks and every tape beyond them.
- **Level 2** (S3, n3, S4) is exactly periodic with period **16 sweeps** from sweep 60 on; n2 grows like n0/4.
- **Level 3** (S5, n5, S6) is exactly periodic with period **64 sweeps** from sweep 224 on; n4 stays at 21.
- **Level 4 and beyond** have no period up to 4,096 sweeps in the first 3·10^9 steps (explained below: the
  periods keep doubling, but a draining block shifts their phase now and then). Here the blocks between the
  separators are no longer small: after n6 (which grows like n0/16) come blocks of tens of words (at step 3·10^9:
  69, 101, 59, 65, 44, 42, 32, 17, 31, 26, 21, 22, 11, ...), shrinking towards the right end. A carry from below
  changes a few separators and moves one to three words between neighbouring blocks. The carries arrive on a
  fixed schedule: from sweep 1,000 on, the part of the tape beyond level 3 changes exactly at the sweeps whose
  number is 10, 11, 18, 26, 27, 42, 43, 50, 58 or 59 mod 64, every one of them, and at no other sweep (3,235
  changes up to sweep 21,693). So the high part is a row of medium blocks driven by a periodic input of ten carries
  per 64 sweeps, and that row is where the disorder lives.

So the machine is a counter with exact low digits and a chaotic tail, a variant of the "counter beside a chaotic
edge" of family F08: the chaotic part is the high end of the counter, which the sweeps reach less and less often.

## The wall-and-defect model (24 December 2026)

`py/walls.py` runs the machine sweep by sweep in a form that explains the schedule. During a sweep the head is a
**wall** between two regions: on its left the tape is blocks of `100`, on its right blocks of `011`. Going right,
the wall turns `011` into `100` (D and A take turns, so the state at the far side of a block is its parity); going
left it turns `100` back into `011` (a wave of 7 steps per block). A separator is a **defect** with three forms on
each side of the wall, and the wall either passes a defect or turns back at it:

| wall | at defect | what happens |
|---|---|---|
| right, state A | `1` | passes, leaves `0` behind |
| right, state D | `1` | turns back; the defect becomes `01` |
| right, state A | `01` | turns back; the defect becomes `111` |
| right, state D | `01` | passes, leaves `10` behind, goes on as A |
| right, state A | `111` | passes, leaves `000` behind |
| right, state D | `111` | turns back; the defect becomes `1` |
| left | `0` | passes; the defect is `1` again |
| left | `10` | turns back as D; the defect becomes `0` |
| left | `000` | turns back as D; the defect becomes `10` |

Each interaction also moves a block or two across the defect, which is how the parities change. The two crossings
are exact for every block length, so a block of 6 or more enters the computation only through its parity; the
simulator runs everything else (the wall within 3 blocks of a defect or of a tape end) cell by cell. It reproduces
the direct run exactly: the tape and the step count of all 21,693 sweeps of the first 3·10^9 steps
(`walls.py check`), and it reaches 4,000,000 sweeps (step 1.0·10^14) in a few minutes without a halt.

**Why the low part is a clock.** What happens left of a long block does not depend on what lies right of it, because
the wall comes back out of the block always as the same left-going wave. So the tape cut after the block that follows
separator J runs by itself (`walls.py cycle J T0 P` runs it with the long blocks set to 10^9 and the wall handed back
whenever it leaves). For J = 6 the cut tape returns to the same state after 64 sweeps, with n0 + 64 and n2 + 16. In
those 64 sweeps the wall goes past separator 6 nineteen times, in the sweeps numbered 10, 11, 18, 27, 43, 50, 58 and
59 mod 64 (three times in sweep 10, four in sweep 27, because it is turned back at separator 6 and sent out again). In
sweeps 26 and 42 it only turns at separator 6, which changes the block behind it: that accounts for the ten sweeps of
the measured schedule.

**The odometer never stops, unless the head is lost beyond it (Lean).** Three steps, each for all lengths of the blocks:

1. *The cycle.* `lean/Cycle64.lean` (written by `py/cycle64.py`) proves the 64 sweeps in 83 pieces, and
   `lean/Cycle64Glue.lean` (`py/cycle64glue.py`) composes them: from the start of the cycle, with c + 10 blocks of n6 and
   then any tape X, the machine reaches the start of the cycle again with n0 + 64, n2 + 16 and c + 28 blocks, provided each
   of the 19 arrivals at X is answered by the left-going wave or not at all (`Back`).
2. *Every tape answers so.* `lean/Return.lean` proves that a table of claims "from this state, on a tape that begins with
   these cells, the head can come back past this cell only in these ways" is right for every tape once each claim passes
   a check that uses the other claims. `lean/ReturnData.lean` (`py/returns.py`) is such a table with 783 claims, checked by
   the kernel. By it, six cells left of the point of arrival every return is the left-going wave, whatever stands beyond:
   separators side by side, merges, the blank end, or cells the run never writes.
3. *The long block is not used up.* An arrival can cost up to 2 blocks of n6, and 19 arrivals share the 18 blocks that
   the cycle adds. A second table (1,108 entries: arrival, parity of n6, first cells of the tape behind it) shows that n6
   never falls more than 18 blocks below its start, for every tape. (The worst tapes found cost 17 and 15 in turn.)

Together (`forever`, `lean/Forever.lean`): from the start of the cycle with n6 at least 30 and any tape behind it, either
the machine goes round the cycle for ever, or at one of the arrivals the head never comes back over the last two blocks
of n6: it halts further right or runs there for ever. The run from blank tape is at such a start at step 2,244,487
(sweep 576, n6 = 31; `lean/FromBlank.lean`), so the statement holds for it (`run_from_blank`), and if the machine halts,
the head has first been lost beyond n6 (`lost_of_haltsFromBlank`). What remains open is only what happens beyond n6.

An earlier version of this page first claimed the endless cycle without proof, then took it back and said that for an
arbitrary tape beyond the wall can come back in other forms. That second statement was wrong as well: next to the point of
arrival there are other forms, but six cells further left there is only the wave.

**What lies beyond, as a system of its own.** `shield` (`lean/Forever.lean`, kernel) says that every block of two or more
shields what is left of it: whatever tape stands behind the block, a wall that crosses it comes back as the left-going
wave or never. So behind any long block the rest of the tape sees only a word in two letters, the states A or D in which
the wall arrives, and nothing else of the machine. `c/endsystem.cpp` runs that system with the blank end behind the
block and any word as input:

- The shortest halting word from a blank end is `ADDDADDADADDA`, 13 arrivals (all words up to 30 letters were run). From an
  end that is one separator `1` it has 26 letters, from `01` or `111` one more.
- In every one of these runs, about 8 million arrivals at different tapes, the head came back or halted; it never stayed beyond
  for ever. If that is so for every finite tape (not proved), then "lost" in `forever` means "halts", and the machine
  halts exactly when its low part stops counting.
- With random letters 48 of 152,427 runs of 100 arrivals halted, 45 of them in the first 50 arrivals: halts get rarer as the
  end fills with separators. An arrival uses up 0.85 blocks on average (16/19 = 0.842 would match the worst tapes above).

So a halt depends only on the word that reaches the last blocks. That word is fixed by the counter in front, and
whether it ever contains a halting piece is the open question.

**Mod 128, 256 and beyond: every separator doubles the period.** The first J separators have period 4, 8, 8, 16,
32, 64 for J = 1..6 and then 2^J: 128, 256, 512, ... 8192 for J = 7..13 (`walls.py periods 300000`; the cut tapes
for J = 7 and 8 repeat exactly, `walls.py cycle 7 262144 128` and `cycle 8 262144 256`). So the machine is a
binary odometer in which separator J turns over once per 2^J sweeps. The earlier "no period up to 4,096" at level
4 has one cause: the block after separator 7 **drains**. Per 256 sweeps the long blocks change by n0 + 256,
n2 + 64, n6 + 8 and n7 − 4, and every block further right grows. When n7 reaches 0, separators 7 and 8 meet, merge
into one, and the block that was n8 takes its place and drains in turn. Each merge shifts the phase of the
periods above 64; they happened at sweeps 779, 2,763, 4,427, 6,283, 14,731, 19,915, 26,059, 33,163, 42,251,
54,795, 71,179, 92,235, 153,483, 197,323 and 255,819, further and further apart because the blocks grow.

**Where a halt can happen.** A halt is C reading the last cell of `1100` (then F, D, E follow and E reads a 1).
With the defect forms of the table the left region holds no `11` and the right region no `00`, so the pattern can
form only where defects crowd around the wall or at the blank right end. `walls.py halts` runs every window with
up to 2 left and 3 right defects and gaps of 0 to 2 blocks: none of the 223,860 windows inside the tape halts,
none of the 223,860 at the left end, and 59 of the 223,860 at the right end do. The halting tapes found all end
in `1 01` and the blank tape, after exactly one `011`, with two separators side by side just before that (for
example `1 1`, `01 111`, `01 01`, `1 01`, `111 01`, `111 1`). The wall reaches the right end about as often as
the logarithm of the sweep count (1,124 times in the first 100,000 sweeps, 1,761 in 4,000,000, about 200 more
per factor 10 in steps), and the right end is where the tape is irregular: short blocks, separators side by
side, new separators forming.

**A halt is possible: it is a lottery at the right end.** No property of the tape's form excludes it. The tape

    2 01 5 1 3 111 6 1 3 1 1 01 6 1 2 1 2      (block lengths and separators, head in D on the first cell)

has the same form as the tapes of the run, and from it the machine halts in its 41st sweep, after 18,701 steps
(`walls.py tape 60 2 01 5 ...`, a plain cell-by-cell run, and Lean's kernel: `haltTape_halts` in
`lean/HaltExample.lean`). Random starting tapes (2 to 8 separators, blocks of 1 to 9) give
more: 5 of 1,173,000 halted, in sweeps 41, 85, 96, 96 and 1,476 (`walls random SEED RUNS SWEEPS` with `c/walls.cpp`:
seeds 1 and 2 with 400,000 runs of 400 sweeps, seeds 31, 32, 33 with 100,000 runs of 1,600 sweeps; the first one with
`walls.py random 22 20000 400`). The shape that halts is assembled in steps: the end `111, one 011, 1 01` is what the
wall leaves when it eats the last two blocks at the blank end; a pair `111 111` before it was seen about once per 400
runs; and from `111 111, one 011, 1 01` the machine halts for 164 of 1,872 small tapes put on its left.

How long is that lottery? A visit to the right end counts as a ticket only when its window (the cells near the wall
up to the tape end) is new in the run: many random tapes settle into repeating the same visits. By that count the
random runs had about 1.3·10^8 tickets and 5 halts, a chance of about 4·10^-8 per ticket (five events: 1 to 9·10^-8).
The run from blank tape gets about 90 new windows each time the sweep number doubles (1,068 in the first 262,144
sweeps), about 150 per factor 10 in steps. If its right end is as random as that of the random tapes and the tickets
keep coming, the machine halts, but only after some 10^5 further factors of 10 in the step count. Neither condition is
proved. (An earlier estimate here, 10^-7 per visit, came from one halt and counted repeated visits.)

No halt in 1.58·10^18 steps: `walls run 500000000` runs 500,000,000 sweeps from blank tape, 2,805 visits to the
right end.

## A chain of automata, and why there is no shortcut (27 December 2026)

`shield` says that behind a long block the tape sees only the letters A and D in which the wall arrives. So the tape at the start of a sweep is a
chain: long blocks, and between them short words of cells (one separator, or several with short blocks between them). Each such word is a finite automaton. It
reads the letters that come over the block on its left, changes the lengths of the two blocks beside it, and writes letters to its right. A letter that crosses a block of odd
length is exchanged, which is one more bit of state on each side.

T sweeps are the word "one letter, T times". An automaton turns a word `P U^n R` into a word of the same form (it repeats a state after a few copies of U), so T
sweeps are one pass over the chain. `c/chain.cpp` does this with exact integers. It picks T so that no long block falls below 6 blocks,
joins two words when the block between them gets short, and cuts a long run out of a word. The transitions are not written by hand: each is found by running the machine on a window.

- `chain check 21000`: the tapes are those of the direct run at 16 random sweeps up to sweep 21,000.
- `chain run 60 1560`: **17,085,691,588,804 (about 2^44) sweeps without a halt**, in 26 minutes. Sweep k crosses a first block of about k words, 3 steps a word going right and 7 going
  left, so this is more than 1.4·10^27 steps. The chain has 114 words by then, and 20,890 different situations at the last one were seen.

**Why this does not reach the lottery.** Each separator passes on about 0.82 letters for each one it gets (measured from the 8th to the 40th), and its
period is twice that of the one before. So the word of one period gets 1.64 times longer from one separator to the next, and S sweeps cost about
S^0.71 letters. If the words had a pattern, equal pieces could be done once. They have none that we found: from about the 24th separator on
nearly all of the 4,096 words of 12 letters occur, and a general compressor does not get below one bit a letter. Ten more doublings of S cost 140 times as much,
and by the estimate above a halt is some 10^5 doublings away.

## Halting

The only halting transition is E on 1, and E is entered only from D on 1 (moving left). So a halt is `1 D> 1`: D
reading a 1 with a 1 on its left (Lean: `halt_D`). In the sweeps D meets a separator starting with 1 only right
after a block rewritten to `100`, so the cell on its left is a 0; a halt needs two separators side by side, or a
separator of an unusual shape. `bbtools.ctl` finds closed tape languages (windows of 2 to 6 cells) that cover the
run but still allow halts, with only a local constraint near the head: at K = 6 the head cell and the cells to its
right read `111101`.

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/HaltExample.lean` (kernel): a tape of the run's form from which the machine halts after 18,701 steps.
- `lean/Cycle64.lean` (kernel, written by `py/cycle64.py`): the 64-sweep cycle of the low part in 83 pieces, for
  all lengths of the long blocks.
- `lean/Cycle64Glue.lean` (kernel, written by `py/cycle64glue.py`): `cycle64`, the pieces composed into one theorem,
  with the condition on the tape beyond n6 as a hypothesis.
- `lean/Return.lean`, `lean/ReturnData.lean` (written by `py/returns.py`), `lean/Forever.lean` (all kernel): `forever`, the
  same for every tape beyond, without the hypothesis: the cycle goes on for ever or the head is lost beyond n6; and
  `shield`, the same protection by any block of two or more.
- `lean/FromBlank.lean`: `run_from_blank` and `lost_of_haltsFromBlank`, the same for the run from blank tape. The first
  2,244,487 steps are evaluated by `native_decide`, the rest by the kernel.
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the rightward crossing `walk_DA` (D and A take turns over
  the blocks); the sweeps `sweep_1` and `sweep_01` for all block lengths and any tape beyond; the halting situation
  `halt_D`.
- Trusted computation: `tools/c/rleaccel.cpp` with blocks of 6 cells finds no halt in 3.1·10^16 steps (tape 2.8·10^8
  cells); `py/levels.py` on the sweeps of the first 3·10^9 steps gives the periods above and the schedule of the carries into the high part;
  `py/walls.py` (the wall-and-defect simulator, checked against the direct run) gives the 64-sweep cycle of the cut
  tape, the doubling periods and the windows that halt; `c/walls.cpp`, the same simulator in C++ (same tapes and step
  counts as the direct run on all 21,693 sweeps), finds no halt in 1.58·10^18 steps.

## Deciders tried without success

`bbtools.ctl` with windows K = 2..6 (no closed language without halts), `ngramcps` with widths 2..6, plain and with
`-H 2`, `-H 3`, `-U`.

## For later

- One level more: with the block after separator 7 long as well the same theorem for J = 7 gives n6 + 4 per 128 sweeps,
  but that block drains, so the statement can hold only between two merges of separators 7 and 8.
- Other machines (`py/shield_scan.py`, `c/wallwords.cpp`, a screen over 515 open machines with 4 seconds each): in 198 the
  head comes back from any tape in one form only for some periodic wall, and in 136 of these such a wall of at least 60
  cells occurs in the run. The closest to this one are eight more machines of family F08, all with an alternating
  background `10` and a counter in front of an irregular end:
  1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC, 1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD,
  1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF, 1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC,
  1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF, 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE,
  1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF and 1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB. For the first five a periodic
  low part is already known (32 or 64 sweeps, or two regular levels), so the same theorem looks reachable. Not checked
  yet: that their arrivals never use up the shielding block.
- The same odometer in 1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC and in the three cascade machines whose first
  five blocks have period 64 sweeps (item 5 of the 24 December brainstorm): test whether their periods also double
  per separator.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/lean/check.sh
python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/cycle64.py    # rewrites lean/Cycle64.lean (83 theorems, 2.3 MB)
python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/cycle64glue.py  # rewrites lean/Cycle64Glue.lean
python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/returns.py    # rewrites lean/ReturnData.lean
g++ -O2 -std=c++17 -o /tmp/walls holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/c/walls.cpp && /tmp/walls snaps 21693 | tail -1   # also: run N, clock N, random SEED RUNS SWEEPS
g++ -O2 -std=c++17 -o /tmp/endsystem holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/c/endsystem.cpp && /tmp/endsystem search 30 9000000   # also: random 1 100 15
/tmp/leftsnaps 3000000000 | python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/walls.py check
python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/walls.py cycle 6 1024 64   # also: rules, periods N, halts, run N
gcc -O3 -o /tmp/leftsnaps holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/c/leftsnaps.c
/tmp/leftsnaps 3000000000 | python3 holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/py/levels.py
g++ -O2 -o /tmp/rleaccel tools/c/rleaccel.cpp && /tmp/rleaccel 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA 6 3000000000 ck.bin 300
```

## Pages

- [`pages/holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/explainer.html`](../../pages/holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/proof-status.html)
