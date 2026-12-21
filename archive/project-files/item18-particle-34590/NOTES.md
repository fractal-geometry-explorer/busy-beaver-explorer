# Brainstorm item 18 (14 December 2026): `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` (bbchallenge 34590)

Thread "Rule out inner 000 in the particle system". The item's title ("No inside 000 in the (1110)^n particle system")
is the lemma of three other machines (ONE_LEMMA_AWAY), which already left the lemma tier on 7 December; the item's
machine and its "why" are 34590, so this work is on 34590.

## Result

- The machine halts exactly through one event (random tests, `wwtest.py`): the first wall reaches the next wall with no
  single separator between, and that wall is frozen in phase `01` -> `0001` -> `.0 1 .1` -> D reads 1.
  Into a frozen `00` wall the merge (`0000`) is harmless. 1,367/1,408 meetings with `01` halt in 40 bounces.
- A two-cell perturbation of the real tape halts: `./pert 100774289 18 -2 300000000` (block 18, 9 -> 7) halts
  286,863,009 steps later; confirmed by `verify.py` (plain Python) from the dumped tape (`ptape.txt`). 1 of 185.
  So no closed set that can't tell 9 from 7 (T <= 7, mod 2) works: target `regular` is unreachable in coarse form.
- n-gram closure on particle words (`ngtest.py`, `ngtrace3.py`; repo copy `py/pword_closure.py`): n = 3..6, T = 4/8/16,
  mod 1/2/4, active/frozen marks: always reaches a halting word in 7-21 rounds.
  NB: an early version had a tokenizer bug (separators starting with 1 read as blocks) that hid all halts; fixed.
- Letter-window CTL, C++ port of tctl.py (`lctl.cpp`): K=6 T=3 reproduces Python (434,928 configs, 41,339 halting) in 3 s;
  K=7: 2,283,007 / 196,812 halting.
- Separator-level simulator `psim.cpp` (exact vs plain machine: tokens and step counts at 290 checkpoints to 1e11 steps):
  wall meetings at bounces 19,686 / 7.24e11 / 7.27e11 (steps 3.4e8 / 5.6075e23 / 5.6076e23), all into `00` walls;
  none more to 1e14 bounces (3.49e27 steps, 90 s) nor to 2.38e16 bounces (25 min run, `ps36.*`).
  Each meeting needs a coincidence: s1 catches the first wall in the same bounce as the wall reaches the next single.
- Frozen walls are in phase 01 about 27% of the time (every 7th bounce to 2e10 steps).

## Open / next

- Is there a phase law (reachable frozen walls always `00`)? 3/3 so far (chance ~0.39 under independence).
  More meetings need a faster simulator: psim's cost is the non-jump bounces (whole active region per bounce);
  a local bounce (only near short blocks) would reach far further. accel.py's 9.1e40-step run (no halt) covers
  about 5e20 bounces, so any meetings up to there were harmless too.
- Patch queued: merge-train/incoming/34590-wall-meets-wall.patch (README section, status claims + halting_odds -> coin,
  c/psim.cpp, c/pert.c, py/psim.py, py/wwmeet.py, py/pword_closure.py, recent.d).

## Follow-up (14 December, 07:10-09:00 UTC): phase law

- `wallmeet.cpp` (= repo c/wallmeet.cpp): GMP integers, jumps once no block < 3 changes (THR=-2, MC=6; same tokens,
  steps at all checkpoints, same tape at 1e14 bounces; 6x faster), longrun checkpoints, EXPOSE events.
- longrun job `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE-wallmeet2` (target 1e40 bounces; old job `-wallmeet` stopped).
  At 5.3e21 bounces / 1.1e43 steps: 216 events (exposures + meetings), 0 exposures in phase 01.
- Exposed frozen wall = right behind another wall (only kind a wall can meet). Real run: all 00.
- Perturbed runs (`pexp.py`, pexp3/4.out): 92 runs x 1e12 bounces: 2,663 exposures 00, 1 exposure 01 (it halted).
  Earlier 200 runs x 1e9 bounces: 5 halts (deltas -4,-2,+1,+4,+4), so no parity/mod-4 protection.
- Newborn walls are always 00; parities of y,z,x around a new wall don't determine the frozen wall's phase.
- Open: the exact relation forcing phase 00 at exposure (triple merge timing vs freeze phase).
- Patch queued: merge-train/incoming/34590-phase-law.patch (first patch landed in PR 914).

## 15 December: why exposed walls are 00 (answer: no exact law)

- Never-first walls are 00 (born 00, only the first wall toggles). Exposure by two simultaneous collisions -> never-first -> 00.
  Real run to 6e20 bounces (wm3.out): 161 such exposures.
- Was-first walls get exposed only by a triple merge; local scan: happens iff x = y + 1 at the birth of the wall in front
  (x: moving sep -> new wall, y: new wall -> single before W2), independent of W2's phase.
- Perturbed runs (pw11-14.out, 320 runs x 1e10 bounces): was-first exposures 46 x 00, 10 x 01; all 10 runs with an 01 one halted,
  and those are the only halts.
- Real run: 7 was-first exposures (2 distinct at 7.24e11/7.27e11 bounces, 5 recurrences at ~2e20), all 00.
- Patch: merge-train/incoming/34590-phase-mechanism.patch.
