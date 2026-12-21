# T63 lockstep: can condition Good40600 be proved? (9 December 2026)

Machines (one table, four starts): 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---, 1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---,
1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---, 1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---.
`Lockstep.lean` (`one_question`) proves they halt together if Good40600 holds. In the orientation of
1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- (start D), Good40600 says the first run r0 (digit 0 of the ternary counter,
at the left end) never gets shorter than 4 cells.

## Result: not proved; it needs the theory of transfers

### 1. What happens at the left end (measured, 10^14 steps, 3,153,668 trips; `trip2.py`, output `trip2_1e14.txt`)

Each trip, written as the moments the head moves between "inside r0" (1), "inside r1" (2) and "past r1" (3):

| trips | left-end sequence | change of r0 |
|---|---|---|
| 1,051,227 | `1A0 0C1` (digit 0: 0 to 1) | +5 |
| 1,051,212 | `1A0 2A1 1B0 0C1` (digit 0: 1 to 2) | +2 |
| 1,051,167 | `1A0 2A0 1C1 2E0 3A1 2B0 1B0 0C1` (carry: bounce on r0, out, home) | +1 |
| 16 + 15 + 14 | carry, then home by `2E0 1B0`, `3A0 2F0` or `3A0 2B0` | +1 |
| 14 | carry, then shuttles `(3A1 2C0)*` use up r1, then `1D0 2A0 1C1 2E0 1B0 0C1` (end of a transfer that moves r1) | −1 |
| 2 | first two trips | +2 |

So r0 never shrinks by more than 1 in a trip, it shrinks only in the 14 trips that end a transfer of r1, and those
are 17 to 2,362,526 trips apart. r0 is about 8/3 times the trip count. The condition holds with a huge margin.

### 2. Why no local proof exists

* The tail (everything past r1) is the only thing that can send the head back towards r0. In the real run it comes
  back into r1 only in states B, C or F (`2B0`, `2C0`, `2F0`).
* With an arbitrary tail it can drain r0: an explicit game (`game2.py`: r0 = 24 cells, r1 = 13 or 21 cells, the
  tail free to send the head back in state A or C at the end of r1) reaches the excluded configuration after 39 and
  77 returns. Each drain round uses a return in state A followed by a growing number of C returns (shuttles).
  With returns limited to B, C, F the search did not finish (the tape keeps growing), so it is not known whether
  that limit alone is enough.
* A closed-tape-language search aimed at the condition instead of halting (`goodcps.py`, windows of 1 to 2 runs,
  thresholds 4 to 12, halting treated as a dead end) reaches the excluded configuration every time: a finite window
  forgets how long r0 is.

### 3. What a proof would need

A statement about the tail: the head comes back from past r1 only as a home sweep, an F return, or a shuttle, and a
run of shuttles that uses up r1 ends a trip. That is part (a) of "what a proof needs" in the README of
1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC--- (the transfer as a rule, with nesting), the same open core as the
halting question. With it, a finite case analysis at the left end (the table above) would give Good40600.

## Update (9 December, later): Good40600 reduced to one fact about the end of a transfer

`absgame.py` / `absgame2.py`: a finite game. The window is the first run r0 (long; its change is the weight), then
exact short runs, up to the first long run after r0 (the wall). Long runs are kept as residue mod 4 and simulated
concretely at two huge lengths (results must agree). Fact used: a long alternating run can only be crossed
leftwards in the sweep phase (every other left-moving state turns right or enters the sweep within 3 cells), so
the tail beyond the wall can only (a) never return, (b) return by a sweep across the wall, or (c) eat the wall.

* No eating: 6 states, cycle +8 per 3 trips. With r1 long, no tail drains r0.
* Eating with arbitrary reveal: negative cycles (drains).
* Real reveals (`reveal.py`, 10^14 steps): all 13 are exactly r0 ≡ 2 (start bit 1), r1 = 7, x1 = 1, wall ≡ 0,
  head far right (`reveal_1e14.txt`).
* With exactly that reveal (`absgame2.py 20000 2 8 3 0 0 0 0 0 1`): 10 states, no negative cycle, min potential -3,
  from trip starts 1,000 / 20,000 / 300,000 / 3,000,000 alike.

So Good40600 follows from fact R: after trip 50, whenever r1 drops below 8 cells, the tape is
r0 · 7 · 1 · (≥ 8 cells, ≡ 0 mod 4) with the head right of that long run. R is about the tail (how a transfer of
r1 ends); `absgame3.py` starts pushing it one level deeper (window to both ends of r1).

## Update 2: level-2 window, checked against the real run (9 December)

Bug fixed in both games: a return is a left sweep from the far right end of the wall, so the part of the wall right
of the head is already flipped (`s.R[-1][0]^=1` in the RET start). Results after the fix:

* Level 1 (`absgame2.py 20000 2 8 3 1 0 0 0 0 1`, canonical end of a transfer): 15 states, no negative cycle, min -3.
* Level 2 (`absgame3.py 20000 none 7` with `CAP=1`, `TW=12`): window = r0 (weight) . r1 (exact if < 8, else
  symbolic with both ends; concretized huge or 8-11) . at most one short run . wall (first run at index >= 2 with
  >= 12 cells; concretized huge, or 12-15 followed by one optional short run and a huge run). Tail = returns by a
  sweep across the last huge run. 1,166 states, **no negative cycle, min potential -3** (`seen3_cap1.pkl`).
* `validate3b.py 1e12 20000 40`: every one of the 501,619 events (trip starts and exits) of trips 20,000 to 284,510
  (10^12 steps, incl. three transfers of r1) is a state of that game. 0 missing.

So, from trip 20,000 on (r0 = 53,320 there), Good40600 follows from these facts about the tail (beyond r1):

* T1 the head comes back only by a left sweep across a long run (proved locally: every other left-moving state
  turns right or enters the sweep within 3 cells);
* T2 when the first long run after r1 has 12 to 15 cells, it is followed by a run of >= 16 cells, or by one short
  run and then a run of >= 16 cells;
* T3 the tail never cuts that first long run below 12 cells (no transfer moves it);
* T4 at trip starts and exits there is at most one short run between r1 and that long run.

T2-T4 hold at every event to 10^12 steps. They say that two neighbouring levels of the counter never run out at
the same time; proving them needs the counter's timing (how fast each x-run shrinks), i.e. the transfer theory.
With CAP=2 the game has a drain cycle (r1 = 1 cell, x1 = 11 cells), so T4 cannot simply be dropped.

## Update 3: the remaining facts are a coincidence question (9 December)

`trans.py` (10^14 steps): every transfer of r1 is [r0, r1, 2, y1, x2, y2, ...] -> [r0-1, y1+12, x2+2, y2+3, ...]:
r1 and x1 leave, every other run moves down two places, r1 goes to the far right. So T3/T4 say: when x1 runs out,
x2 is not small (and the other way round). `xtiming.py`: x1 and x2 both below 40 at a trip start happens 28 times,
all before trip 2,000 (none in trips 2,000 to 1,508,786). In the early run (trips 100-130) such coincidences did
happen and r0 was not hurt, but the level-2 game with two short runs allowed (CAP=2) has a drain cycle
(r0 . 1 . 11 . long, each return bounces off r0), so a coincidence of the wrong shape would be fatal.

x1 shrinks by about 4 cells per 9 trips and x2 by about 4 per 27; after a transfer the levels shift down. Whether
x1 and x2 can ever run out together is a question about the counter's exact values, of the same kind as the
halting question (which asks whether some run is exactly 2 cells at the wrong moment). Heuristically the chance at
the n-th transfer is about 12/(size of x2), the sizes grow like the trip count, and transfers of r1 come about
log(trips) apart, so the expected number of coincidences after trip 2,000 is tiny; that is evidence, not a proof.
