# G13 neighbour invariant, step 1 (14 Dec, 12:20Z)

Data: allb.c prints every A-bounce (A reading 00) of the first 3e8 steps (150,520 bounces), tok.py tokenises.
- Left = top T, then items: digits t0/t1/t2 with widths, defects z0 (a lone 0), z1 (a lone 1), z0z0z0; then sea.
  Right = 00 sea [11 sea]* [0 sea]? (separators 11 and 0). 92% of bounces: plain counter, plain right.
- 192 distinct defect contexts (prev item, defect, width before next, next item). The item below a defect cycles
  t0/t1/t2 with equal counts: the defect splits the counter into an upper and a lower counter.
- Sensitivity (hrun.c):
  * sea length +-1/2 on either side of real bounce tapes: 0 halts in 4,000 tries (2e7 steps each);
  * random plain counters K(ds,x,y), 6 digits, widths 0-5: 0 halts in 3,000 (5e6 steps);
  * random lists with defects: 226 of 6,000 halt; z1 z1 halts 86%, defect next to defect or z1 next to a digit 10-17%;
  * changing one digit value in real tapes with defects: 160 of 794 halt.
  So the invariant can leave sea lengths free; what it must pin down is which defect contexts occur.
- Mechanism: a carry reaching a z0 after a digit tail sees 000 (c_000) and turns `t 0` into `(10)^(k+1) 100`,
  a false top. The counter below then counts against the false top; a carry reaching the false top from below reads
  00100 (c_0100) and carries on into the upper counter.
Next: list the defect contexts as a small grammar (the 192 contexts collapse by the lower digit), sample tapes from that
grammar with random lengths and check no halt and closure (bounces stay in the grammar); then Coq.

## Step 2 (12:40Z): which widths matter
Real token sequences with defects, widths re-drawn at random (3e6-5e6 steps each, hrun.c):
- digit widths random: 13 of 3,000 halt; pairs before each defect random: 5 of 3,000 halt.
- restricted to tapes with `z0 z0` (rw3, 4,000): 47 halt. Every halt has a value-1 digit directly before a z0
  (`t1 z0`, 15% of those halt, any width) or a value-2 digit one pair before a z0 (`t2 a1 z0`, 10%).
  A value-0 digit before z0, or `t2 z0` with no pair between: 0 halts.
- In the real run `t1 z0` (0 pairs) occurs 311+42+... times and `t2 a1 z0` 595+... times, so the halting
  ones differ from the real ones in something further away (lower counter, sea lengths). Not found yet.

## Step 3 (15 Dec, ~01:30Z)
- On real tapes with defects: one digit width changed (0..3): 0 halts / 4,000; right side replaced by a random plain sea:
  0 / 3,000; all digit widths redrawn (R, x real): 3 / 1,500 halt (wk.py, hrun 3e6).
- Delta debugging (dd.py) of those 3: each is caused by ONE digit: a value-2 digit just above `a1 z0`
  (`t2 a1 z0`) whose width went 0->3 or 1->3. Isolated: a carry started below `X (10)^k 0100 10 0` with
  X = `1001100 00` (top, t1 width 0, z0 z0) stops for k = 0,1,2 and HALTS for k = 3,4; with X = `100` it stops for all k.
  So the condition couples the width k of that digit with the word above the defect (the carry crosses the
  defect off-grid and then reads the upper digits shifted). Real tapes have `t2 (k=3) a1 z0` 59 times, so it is a
  relation between k and the upper context, not a bound on k.
- Halts in randomised tapes happen when such a carry runs up to the top word (traces in dd.py output).
- cauto.py: one leftward carry sweep is a 9-state automaton (pending words '',0,1,00,01,100,001,1001), but a stop deep
  in the word is followed by an A pass over the rewritten cells that can start a new carry, so the composite
  "carry until the head passes the start again" is a two-way process; 793 of 30,000 random words differ between the
  one-sweep automaton and the real composite. Next: model the composite (sweep + A pass over rewritten cells) and
  compute for each defect context the set of upper words on which it halts.

## Step 4 (15 Dec, ~01:45Z): the condition is a nested copy of the machine
- comp.py: the full carry (start in C at the boundary, run until A is back at the boundary) on token words.
  With digits only (no defect) nothing halts (tcomp.py, depth 6). With only z0 defects, every halt has the shape
  `t1 z0 P a^n z0 [start]`: a value-1 digit right above an upper z0, a lower z0 with n pairs above it.
- If the token right above the lower z0 is a digit, it never halts. If it is a pair, the outcome depends on n
  arithmetically: halting n for prefix P (hx.py): eps {2}, t0 {2,4}, t1 {1,3}, t0 t0 {2,4,8,10},
  t0 t1 {1,3,7,9}, t0 t2 {2,6,8}, t1 t0 {1,5,7}, t1 t1 {4,6}, ... Suffix classes a^n are all distinct for n <= 9:
  not regular.
- Why: the lower z0 becomes a marker, a^n a sea, P a counter on the shifted grid, and `t1 z0` its top word.
  The "carry" is a full nested round of sweeps (8 bounces for P = t0 t0, n = 10). It halts when the nested counter
  carries into its top, because the top `1100 0` read shifted has a 1 next to `100`.
- So the missing condition is: no nested round ever carries into an unsafe nested top. That is an arithmetic
  statement about nested counters (counter value vs round length), the same kind of question as the whole machine,
  one level down. A proof needs (a) a Coq lemma that a defect region runs as a shifted copy of the counter, and
  (b) an arithmetic invariant on counter values and sea lengths at every level. (a) is routine with the carry
  rules; (b) is the open research step.
