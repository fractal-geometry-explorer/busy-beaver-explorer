# Item 25 (brainstorm-50-dec14): the second gear lead, 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD

Thread "Decode the second gear lead", 14 December 2026. Repo patch: merge-train/incoming/gear2-1RB0LA_0RC.patch
(README "Third round", status.json claims, py/rounds.py, pages, recent.d).

## Result

1. **Round map.** Round k starts with `0^inf 1 0 1 0 1 F> w_k 0^inf` (w_0 empty, step 14). One call (F with 01 on
   the left, until the head leaves those cells in A with 00 there) plus 25 steps gives `w_{k+1} = 10·Phi(w_k)`.
   Same frame as busycoq SOC_Long49b (SOC20), whose `by_rounds` needs only a Good predicate preserved by
   `run 1 (10 *> r)`. Checked vs plain C simulation for 21 rounds to step 1.37e10 (word + step).
2. **Letters** (seg with hub (F,<01)/(A,00)): doubler 1010 (passes 2); digit 100->010->110->100 (passes 1,0,1:
   radix 3, 2 per turn, base 3/2); absorber 0 (takes 1 call, joins next block); ports 1011(011)^m010 ->
   1010 110 (010)^m p1, 1011(011)^m0010 p4/p2, 111(011)^m010 p1, 1110(110)^m010 p2.
   Halting letters: 1111, 10111, 1110111, 10110111, 11100111, 101100111, ... (port + 111/0111).
3. **Exact accelerated run** (gears in closed form, ports one call at a time, end by direct simulation):
   8000 rounds in 744 s, no halt, round 8000 ends at step 10^4809.86, word 146,009 cells. Log: deep8000.log.
   Word grows 18.26 cells/round; steps x4.0 per round. Port letter lengths: mostly 7; longest 32 (round 5575).
4. **Tape picture** at round 1000: ~7.3k cells of doubler runs `(10)^n` separated by single 0s (runs
   5, 1660, 164, 65, 27, 446, 907, ...), then ~10k cells of base-3/2 digits. First run fixed at 5; some separators
   drift right one `10` per round (run 2: 1460, 1560, 1660, 1760 at rounds 800..1100; run 3 shrinks by 100 per
   100 rounds), others are fixed: a particle system in the doubler zone. Front gains ~2 doublers/round.

## Long49-type price?

Frame identical (init/round/by_rounds port verbatim with hub (F,<[0;1]) / (A,[0;0]) and bp=[1;0]); doubler identical.
New: radix-3 digit with passes at two phases (not SOC20's `gear`, which passes only at the wrap; needs a pass count
floor((i+p+1)/3)+floor((i+p)/3)), absorber 0, ports with unbounded m. Good must exclude an absorber being
called in front of 110 when the opened port is followed by 111/0111. Not attempted beyond this assessment.
Natural next step: characterize round words by the separator particles (moving = absorber z, fixed = digit a?)
and prove the port context never contains 0111.

## Files

tm.py (machine + direct call), fast.py (letter simulator, research version), sim.c (plain C sim printing round
words), deep3.py (8000-round run), near.py (port/absorber contexts), top2.py (round starts in plain Python).
