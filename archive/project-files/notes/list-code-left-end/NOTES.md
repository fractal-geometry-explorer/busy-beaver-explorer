# Left end of the list-code machines (item 31 follow-up, 5 Dec 2026)

Machines: 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC (all checks below are on this one),
1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC, 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD.
The bulk map W is proved (holdouts/<m>/lean/Sweep.lean, patch merge-train/incoming/list-code-sweep-map.patch).

## Facts measured (heuristic)

- Top-level round trips (head at the right end of the tape, D on 000), 3e7 steps: the tape is always
  0^inf 1^H 0 (1^(3k+2) 0)* 1^(3j+1) with H in {3, 9}. During the recursion H reaches 27.
- Left of the head the tape is always clean right code (every run checked in 400,000 samples to 4e8 steps,
  except the leftmost run and the 4 runs nearest the head).
- Right of the head (pending frames, left code 1^(3a+1) 0^(3b+2)) about 1 in 10,000 runs is off code
  (0-runs of length 1, 3, 6, 9; 1-runs of length 2, 6, 18, ...), at any depth of the stack. These are frames
  whose inner calls came back misaligned.
- A misaligned call comes from the tail length mod 3 (gen.py, list ending in m = 0, tail t):
  t = 3j+1: the bulk W (3 cells used);
  t = 3j+2, j >= 1: x -> x+2, then 0^(j-1), tail 7, 5 cells used;
  t = 3j+3, j >= 1: the same list and tail, 4 cells used;
  t = 2 or 3: the block x merges into the tail (tail 3(x+4)+1), 5 or 4 cells used.
- Gap remainders at finalize: r = 2 standard, r = 0 merges the tails, r = 1 starts a new erase wave that can
  reach the left end (fin.py results in the thread).

## Closed tape languages tried (all fail)

cegar.py: side automata = k-grams of run tokens (run length exact below T, mod 3 above), learned from samples
(samp2/samp3 + learn3.py), missing transitions added on demand, checked with dfa_ctl.cpp (patched: MISSMODE).
k = 1, 2, 3; T = 6, 9; window K = 3..10: each reaches a halt in the abstraction after 0 to 2 rounds; the right side
keeps needing ~1,000 new transitions per round (the off-code frames). Typical abstract halt: the D-mode pass
(111 -> 101) reaching the end of a right-side 1-run of the wrong length class, then D>0 1 0.

## Next step if resumed

Write the round trip for every residue of tail, gap and block, as a finite catalog of rules with "cells used"
u in {3, 4, 5}, verify it against simulation (an engine that only plain-steps the left end), then look at which
rule could put D in front of 0 1 0 (`lean/Route.lean`).

## Second round (5 Dec 2026, afternoon): the triple view

Everything here is measured on 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC (heuristic, not proved).

- **D reads in aligned triples.** With the head in D at p, moving right, the cells (p, p+1, p+2) decide:
  111 -> 101 and D at p+3 (5 steps); 001 -> 111 and D at p+3; 101 unchanged, D at p+3; 000 starts a round trip;
  011, 110 and 100 start a leftward wave (A1->0RF, F1->0LC, C0->1LA); **010 halts** (D0->1RA, A1->0RF, F0 = halt).
  So the machine halts exactly when a D sweep meets a lone 1 in the middle of its triple.
- Counts of D entries from B in 10^9 steps (trip.c): 000 25.0M, 001 25.0M, 111 50.0M, 101 46, 011 7,383,
  100 18,582, 110 9,186, **010 0**. 011 is the gap remainder r = 1 next to a frame tail 1^(3a+1), a >= 1
  (trip2.c): it would halt if that frame tail had length 1.
- Near misses "D>0 0 1 0" (lone 1 in the last cell of the triple): 18,091 in 10^9 steps, anywhere on the tape (nm2.c).
- Lone 1s right of the head: 54,286 reach distance 3 in 10^9 steps, 22 reach distance 5 in 3·10^8, a few reach
  30 (lone.c); the far ones sit at the right end of the tape ("1^5 0 0 1 0^inf"). Left of the head there are none
  beyond distance 2.
- **Left side language** (mk2.py -> Lmod.dfa, 13 states): blank, a first run (length 3e, or any length if it is
  the only run), blocks 1^(3k+2) separated by single 0s, then at most one free run and two 0s. In every
  dfa_ctl / cegar2.py run (windows 8 to 16, seeded at 10^6 and 10^8) the left side never left this language.
- **Right side**: "no lone 1 except at the right end" (Rsimple2.dfa) is not closed: the abstraction finds a halt where a
  D sweep converts a long 1-run and meets a lone 1 at the right end in phase 1. Learned right automata (k = 3 runs,
  T = 9, mod 3) plus on-demand transitions also reach a halt after 2 rounds. The right-side invariant has to know
  the phase of lone 1s and off-code runs relative to the next D sweep; that is the missing piece.

## Third round: phases (5 Dec 2026, last attempt, then stopped)

- **D is always in phase relative to the leftmost 1.** In 3·10^8 steps every D entry from B (the start of each
  triple) sits at position ≡ 2 (mod 3) counted from the leftmost 1 of the tape (phase.c: 0 exceptions out of
  ~3·10^7 entries, all triple kinds). Every lone 1 created right of the head (seen at distance 3) sits at phase 1,
  i.e. in the third cell of a D triple, which is safe (001 -> 111). A halt needs a lone 1 at phase 0.
- **But the anchor moves.** The leftmost 1 changes 15,000 times in 3·10^8 steps, by amounts ≡ 0, 1, 2 (mod 3)
  (2,163 / 10,696 / 2,163); between consecutive D entries it moves by ≡ 1 (2,163 times) or ≡ 2 (3,184 times)
  (anchor.c). So in absolute coordinates the phase of the sweeps jumps, while material already stored right of the
  head keeps its old alignment. That is exactly where the off-code frames and the r = 0, 1 finalizes come from.
- Far lone 1s look like "1^n 0 0 1 0^9 1^4" (rend.c around step 11,249,700): D converts the long run 111 -> 101 and
  the run's end decides the next triple (001 absorb, 100 or 110 wave). A halt would need D to land on the second 0.
- Consequence for a closed language: a phase-aware right automaton has to know the leftmost-1 phase, which changes
  by non-multiples of 3 while old right-side material stays put. Guessing the phase in the right automaton is not
  sound across those anchor moves without extra bookkeeping. I stopped here.

Suggested next idea if anyone resumes: carry in the abstract configuration a per-run "phase debt" (how far the
anchor moved since the run was written), i.e. a weighted or counter CTL rather than a plain DFA pair; or decode the
left-end episodes into a rule system on (H, first blocks, j) whose anchor shifts are explicit.
