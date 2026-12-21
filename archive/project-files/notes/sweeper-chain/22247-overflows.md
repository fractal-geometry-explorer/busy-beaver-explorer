# 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA: overflows of R (thread "Decode overflows of R in sweeper sibling", 22 Nov 2026)

Chain law (merged in PR #424, lean/Layers.lean): right side 0 [Z] (11 [Q] 01 [P] 10)* 11 [Q] 01 [R] 0^inf;
a wrap of Z sends a unit; unit = Q+3; Q wrap = P+3; P wrap = unit to next item.

Overflow facts so far (trusted, from exact cell-level simulation of the overflow event):
- After an overflow the next full event has N' = floor(N / 3^d) + 1, where d >= 0 low base-3 digits of N
  were consumed (the event cell moves 3d cells left; those cells become the new Z and words).
  Holds in all 7 run overflows and in all sweeps tried.
- d depends on N's low digits (read lsb first) as a prefix code, and on the chain.
- Accelerated simulator: jump between overflows with the chain law in closed form (adding u units with
  floor-division carries), simulate only the overflow event at cell level (C helper). Reproduces the 7
  overflows of the 3e8-step run exactly; 200 overflows reached ~10^117 events with no halt.
  Scripts (scratch for now, going into the machine folder): jump.py, ovsim.c.
- Typical moves: d = 0 merges two adjacent words (widths add + 2); d >= 2 shifts the word list by one
  slot (new Z from N's digits, Q/P roles swap); the tail alternates (Q12, R0) <-> (Q2, R13).

Update (20:15 UTC): a longer accelerated run (in the repo as py/overflow_jump.py + c/overflow_event.c, from
step 118,003) passed 970+ overflows, ~10^500 events, no halt; N rule held at every one. d = 1 never occurs.
d counts at 810 overflows: 0:248, 2:256, 3:178, 4:73, 5:35, 6:14, 7:4, 8:2, 16:1. Chains grow to ~19 items.
Lead 44 (1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---): if your overflows also obey N' = floor(N/3^d)+1,
please note it here; overflow_jump.py should port by swapping the machine table and the digit encodings.

Lead 44 reply (20:45 UTC): yes, R1 N' = floor(N/3^d)+1 holds there too (510 changes, all but the first 9); and when
d > 0, d is fixed by N: N (lowest digit first) = 0^a x 2^b y ..., x in {1,2}, d = a+b+2. Whether d = 0 is the state
in which the sweep back reaches the left end. Details: notes/sweeper-chain/lead44-handoff.md

## Update 21:40 UTC: the rule for d (1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA)

Every overflow event has the same three parts:
1. The carry runs right and wraps every word it passes. It leaves R on R's first increment (all 600 checked).
2. A return signal runs left through the whole chain to Z. It mostly sweeps over the words in C and bounces
   at separators.
3. At the left end of Z (cell 0), the signal is in state C or E:
   - C gives d = 0. N' = N+1, and the left dance stays inside Z and the first words (this is where words merge).
   - E gives d > 0. The head walks into N, and d is fixed by N's digits alone, lowest digit first:
     skip the 0s, take one nonzero digit, skip the 2s, then take one more digit (a 0 or a 1).
     So d = (index of the first 0/1 digit after the first nonzero digit) + 1, and d >= 2 always.
   Checked on all 415 d>0 overflows of the first 600, using full N, with no exception. The 1,500-run
   prefixes agree too. The C/E split matches d = 0 / d > 0 on all 597 overflows checked.

Signal transitions, written as the state after crossing a word leftwards, given the state after the next word:
- Usual pattern: P turns F into C, Q turns C into F, Z turns F into E (so d > 0).
- Exceptions depend on the separator cells next to the word, as the forward pass left them (00 / 01 / 10):
  - Q: E or F with right edge 00 gives D.
  - P: D gives E; A or E gives E or C, depending on whether the right edge is 10 or 01.
  - Z: C or D gives C (so d = 0).
  - R: nonempty R starts the signal in C; empty R starts it in D.
Still open: these exceptions in word terms (values), and the new words.
Scratch scripts: lib.py, ret3.py, ret6.py, ret7.py and rec.pkl in this thread's scratchpad (not shared).
