# Lead 16 (6 Dec 2026): the tail of twins 2a/2b is a base-3 counter

Machines: 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- (2a), 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- (2b).
Patch: merge-train/incoming/lead16-twins-2ab-tail-rule.patch (README/status for both, lean/Tail.lean, py/tailinc.py, py/tailcheck.py, c/tailwin.c).

Result: right of the count site (a pair of F positions P, P+2 visited equally often), after a fixed stretch, the tape is
3-cell digits 000=0, 101=1, 001=2, 100=hole, LSB at left. Each count = D enters the tail at its left end = one increment
(tailinc.inc). Holes swallow an increment (a -> .), carries stopping at 1 or hole leave a hole. Lean: 6 theorems
(tail_one, tail_hole, tail_zero, tail_carry_zero/one/hole), both twins, kernel only.

How found: per-epoch "tick map" g(tail) by running the TM from a real snapshot with the tail replaced (gen.py Ctx.g),
tabulated on all tails up to length 8, residual-minimised to a sequential transducer (derive.py): 3 states at most
epochs = inc; 4 states at 3e8 (inc^2); 7 states at 1e9 (first digit a phase, rest inc/inc^2). epoch.py automates it.
No tail up to length 8 halts or leaves the 4-letter alphabet in any context tested.

Open: (1) that each count is exactly one read (seen, not proved; needs the path count-site -> D at tail start);
(2) carries leaving the digits into a (01)^k block (2a 1.75e9-3.75e9, and after 1.775e10): carry passes through the
block and increments the digits beyond; rule not worked out; (3) overflows rebuilding the stretch between the middle
counter and the tail (number of count sites changes: 1 at 3e8/1e9, 3 at 5e9/1.25e10 in 2a).

## Session 2 (06:00-07:00 UTC, 6 Dec)
- Marker 0101 rules proved (gen_tail.py: marker_in/out/back, marker_first/_out/_back). inc_marked in tailinc.py.
  marker reads END DIFFERENTLY: F three cells left of the tail (c1 cleared) or C two cells left.
- tailcheck (marker-aware): 2a 19,070/19,070, 2b 11,644/11,644 reads fit.
- cyclecheck.py: at the rarest F position, fixed row (e.g. X||||||b|||) + tail; tail gets exactly 2^j incs per visit.
  2a: 2 (2.5e8), 64 (5e8-3.75e9), 128 (4e9-8.25e9), 1 (8.5e9-1.125e10), 32 (1.15e10-1.75e10), 4 (1.775e10-). Changes follow overflows.
  2b: 1 in 70/79; 9 windows 2.5e8-2.25e9 have no fixed row (tail directly right of middle counter; reads at site 61/63 are inc^1 or inc^2).
- Epoch 2e9 (2a) one cycle of 512 steps: middle counter 3 bits -> 8 reads; the "(10)^8" right of site 80 is 4 markers.
- Patch lead16-twins-2ab-tail-rule.patch replaced with the squashed version (22612a46 on b5c58517).
- Longrun overflow-dumps: A1 bursts 2a at 2.71e10 (width +11 each overflow), 2b at 2.76e10, 4.32e10.
- Around each 2a overflow (window 2e6 before / 1e6 after, /home/user/w/rb/winat.c + cyclecheck): rows/k
  X|:1 -> X|:1 (2.76e6, 1.84e7) ; X|||||:16 -> b||:2 (1.91e8); X||:2 -> X||||||b|||:64 (4.47e8); ->b|:1 (1.68e9);
  X|:1 -> X||||||b||||:128 (3.83e9); -> X|:1 (8.34e9); -> X||||||b|X|||X|b|||:32 (1.13e10); -> X|||X||:4 (1.75e10);
  -> X||b|||||||X||:64 (2.71e10). Rows at site 53 contain the middle counter itself (0101 = '|' = one-digit).
- 09:40 UTC: longrun at ~4e11 both. New overflows: 2a 2.30e11 (width 253); 2b 6.60e10 (221), 3.96e11 (235).
  After them (winfrom.c from AFTER tape + cyclecheck): 2a X|:1 ; 2b X||:2 ; 2b X|||:4. 2^j law holds.
  Next overflows probably beyond 1e12, so the job likely adds no events; it only extends the no-halt range.

## Session 3 (7 Dec, after "go ahead with all")
- CTL route: /home/user/w/ctl (rx.py regex->DFA, samp.c, gramset.c boundary-gram collector, winset.c, g2dfa.py).
  Token-regex languages L=0*PRE(1010|1000|110)*, R=0*(10*)?(000|101|100|001|1010)* accept ~all static samples but
  dfa_ctl K=4..12 -> VIOLATION (transients missing). Observed boundary 17-grams (K=8,k=16) over 2e9 / 3e10 steps:
  L 404->539, R 7533->8531 grams (NOT saturating) -> VIOLATION; every window on the violating path is a real window.
  satctl: no DFA invariant with <=11 states per side (holdouts/satctl.json).
- Halting needs "A>1 1" (A reads 1 only at overflows) or "1 1 C>1".
- Overflow data (rb.py): the tail's upper segments beyond a marker survive overflows (e.g. "|Xab.b" at 2.71e10);
  the row in front of the tail (middle counter in marker form) and k=2^j change at each overflow.
- Left side tokenised (1010=1, 1000=0, 110='|') is a chain of binary counters: L (21-23 digits) | M (5-6) | small
  counters (e.g. "10|110||010|..." after the 1.75e10 overflow). Snapshots every 20 steps after an A1 burst:
  /home/user/w/rb/snapfrom.c + /tmp/tok.py style decoding (see 7 Dec session). After the overflow at 1.75e10:
  L=23 zeros, then |M(5)|10|c|c|... ; before (1.7e10): L(22)|M(6)|0|010|0|. The overflow converts the top of the
  left/middle structure into new '|'-separated counters. The small counters run fast (sub-counts between tail reads).
- Hypothesis to test next: L|M|c1|c2.. is one binary counter with '110' separators at fixed digit positions; each
  increment of its low end = one tail read; separators are inserted at overflows (rebuild = width change).
- 7 Dec 08:55: single-binary-counter hypothesis (concatenate L|M|c1|c2 MSB-left) FAILS: steps between distinct values
  are 254,134,3326,128,126,... not constant. Fine trace (/tmp/snc.txt style, 20-step snapshots from the A1 tape at
  1.7531522881e10): M (5 digits) changes 00010,00110,01010,01110,10010,... (+4 MSB-left) per sub-cycle; next piece "10"
  constant; c2 (3 digits) cycles 010,110,... and looks LSB-left; c3 appears/disappears during each sub-cycle (it is
  being written and erased as the head passes). Next lead: decode each piece's orientation and role per sub-cycle
  (which piece counts tail reads), then the overflow map on (L,M,c1,c2,...,tail).

## Session 4 (7 Dec ~09:00-10:00 UTC): roles of the counters (2a)
Tools: /home/user/w/rb/winsnap.c (snapshots every E steps in windows), /tmp/dec.py (chain decode + marker view),
/tmp/perL2.py (tail incs per L increment at the site visited once per L increment).
- Chain decode (1010=1,1000=0,110='|', MSB left): L | M | small pieces. In epoch 1.75e10-2.71e10:
  L = 23 digits, increments by 4 (its last 2 digits stay "00"/"10"); M = 5 digits "xxx10": the first 3 count
  (+2 per count in the 4th... i.e. a 3-bit counter); 8 M counts per L increment; EXACTLY 4 tail increments per M count
  (190/190 counts checked, inc_marked on the tail beyond the fixed row X|||X||). So 32 tail incs per L increment.
- Tail increments per L increment by epoch (site visited once per L inc): 2 (1.8e7-1.9e8), 16 (1.9e8-4.5e8),
  64 (4.5e8-1.68e9), 64 (1.68e9-3.83e9), 128 (3.83e9-8.34e9), 32 (8.34e9-1.13e10), 32 (1.13e10-1.75e10), 32 (1.75e10-).
- (L digits, M digits) per epoch: (19,5) (20,5) (20,6) (21,5) (21,6) (22,5) (22,6) (23,5) (23,6): from 1.9e8 on each
  overflow alternately gives M one more digit (5->6) or moves one digit from M to L ((L,6)->(L+1,5)).
- So 2^m tail incs per L inc with m = (M counting bits: 3 if M has 5 digits, 4 if 6) + r, r = row bits:
  r = 1,2,3,3,2,1,2 for epochs from 1.9e8. r is not monotone: it must come from the tail at the overflow.
- At an overflow the low tail is rewritten and a cell shift appears between low and high tail (a marker inserted):
  e.g. 1.75e10: tail .abbXbXbbbXa.b -> low part .bbX then the upper digits shifted by one cell.
- Next lead: how r (row) and the low tail after an overflow follow from the tape just before it.

## Session 5 (7 Dec ~10:00-11:00 UTC): counter chain via crossing profiles (2a)
- xprof.c: rightward head crossings per cell in a 2e7-step window after each overflow (xprof_2a.txt here).
  Counts double every 4 cells inside a binary counter (LSB end = right end), drop at '110' separators: this shows
  the chain directly. After 1.75e10: L (LSB rate 35000) | M 5 digits (280016) | 2 digits (280016) | 3 digits
  (560028) | 3 digits (320016) | 2 digits (320022) | base-3 tail (rates fall ~2.7x per digit). Matches the
  sample decode shape (23,5,2,3,0,3).
- At L-increment moments (head inside L) everything right of L that is a binary counter is all ones, e.g. epochs
  after 1.75e10: "|11|111|", after 8.34e9: "|1|1111|", after 1.68e9: "|1111": the row counters overflow together.
  L+M width at those moments: 25,26,27,28,29 (+1 per overflow).
- Not yet derived: rule mapping the row (small counters) across an overflow. Row widths drift (e.g. 4 -> 1,4 -> 1,3,1,3
  -> 2,3,0,3 -> 2,7) and the crossing rates of the last row counters are not powers of two of L's rate, so the row
  counters are not a plain binary cascade. Suggest: trace one overflow symbolically with the marker rules, or
  study the row in the 3-cell (marker) alphabet where the tail's rules are proved.

## Session 6 (7 Dec ~11:15 UTC): marker view across the 1.75e10 overflow
- At L-increment moments after the 1.75e10 overflow the cells right of L read (marker view, offset 1):
  X||X||| s1s2 |||X|| T  where s1s2 is a 2-digit segment (values bb, Xb, XX, .X, bX, .b, ab) and T the low tail,
  then an upper tail misaligned by one cell ("0100001100000001", i.e. a 1-cell shift inserted at the overflow).
- Between sampled L increments the tail T always gets a multiple of 4 increments (inc_marked), but the ratio to
  the L+M progress varies 0.05-0.10: s1s2 is a separate base-3-with-holes counter (holes eat increments); each of
  its carries seems to give 4 tail increments. s1s2+markers+T is NOT one inc_marked counter (no n < 60000 fits).
- So the right structure is a cascade of base-3-with-holes counters joined by marker groups that multiply the
  carry (|||X|| -> x4?). Exact semantics of a marker group with an X inside (e.g. "|||X||") is the next thing to
  derive: prove symbolically what a carry entering "|||X||" does (symtm, like marker_in) - likely it passes 1 carry
  and toggles X, i.e. the group is itself a binary digit, so 4 = 2^2 from two such X digits (X||X||| and |||X||).
- dentry.c (here): counts "D moving right onto p with 0 1 0 to its left" per cell over 2e7 steps after 1.75e10.
  It fires along every carry walk, not just at tail entries; rates: 80005 at the tail start (cell 188), segments
  before it 80004/40002/20001 (162-177), 140007 (151-159), 70004 (121-144), 8750-35002 (106-125). A careful
  accounting of these rates per segment, with the marker rules, is the way to get each segment's radix.

## Session 6b (7 Dec ~12:00 UTC): THE MARKER-RUN DOUBLING LAW
- readsim.py (here): simulates ONE read: tape "1010 010" + encoded string, D on the first cell, until the head
  goes left of the start. inc2.py: digits . X b a (base 3, LSD first, a = hole) as in inc; a run of k markers 0101
  passes each carry on as 2^(k-1) increments of the rest (marker run itself unchanged).
- 5,000 random strings starting with a digit (digits and markers, length 2-13): read == inc2 in all, no halt;
  reads end with F or D three cells left of the string, left context 1010000.
  (Strings starting with a marker shift the left context; handle separately.)
- With inc2 the whole right side R (from the cell after L's "11", offset 1) is one counter: after 1.75e10, each
  settled L increment = exactly 16 inc2-increments of R (43/43, /tmp/fine.txt from winsnap E=1).
- Marker run = binary one-digits read with a 1-cell phase shift ((0101)^k = 0 (1010)^k shifted), so M's ones in
  marker view are '|' runs: before the 1.75e10 overflow R = X||||||b|X|||X|b|||b|T (M = 6 ones = "||||||");
  after it B = 0^23 111111 and R' = X||X|||Xb|||X||T' with the upper tail shifted by one cell.
- Next: state the overflow map on R in these terms; prove the doubling law (symbolic k) via the binary-counter
  lemmas (counter_increment has the same shape).

## Session 7 (7 Dec): Lean doubling law and read totality (patch twins-2ab-marker-doubling)

- Interface for a read: `L 0 1 0 D> T` ... ends `L q> 0 0 b T'` (head on the first of the three context cells, about to step
  left). Exits: B>000 (turned at a 1 or hole), F>000 (zero made, possibly after carry), B>001 (tail starts with a marker).
  Found by g2.py: all marker-led reads, any k, exit identically (C on the cell left of the context, context 101).
- 16 symtm rules (py/gen_reads.py -> lean/Reads.lean), all proved first try on both twins: read_one/hole/zero/carry_*,
  mk_first, mk_in, glue_base_B/F, glue_again, glue_last, glue_carry_B/F, glue_carry_again, glue_carry_last.
- Marker.lean (hand): marker_base (DRead T T' -> MRead |T |T'), marker_step (MRead T T1, MRead T1 T2 -> MRead |T |T2),
  carry_digit, carry_marker, DIter, doubling (DIter 2^k T T' -> MRead |^(k+1) T |^(k+1) T'), carry_run,
  read_step/read_total (induction on marker count), mread_total. Axioms propext, Quot.sound.
- Overflow, type 2 (4.47e8, 3.83e9, 1.13e10) after-windows: /tmp/t2after.txt (winsnap 60000 1). After a type-2 overflow the
  left reads 0^19.. then "SS" then 111111 (lsnap tool); L then increments by its second-lowest digit (last digit stays 0).
  Not yet decoded into an exact map.

### Overflow decoding (7 Dec, unfinished)
- Settled view (state just before the head re-enters the left counter, ovw.py on /tmp/fineall.txt): after PRE the tape is
  L (binary 1010/1000) then W, and W parses fully from the first cell after L: W = "aX" + T. Early on, each L increment
  is exactly one inc2 read of T (1.84e7: T = X||XX|b|.Xab.X -> b||XX|b|... -> X||ab|b|... as L goes 0,1,2).
  Later T = c |^5 Y (c in {X,b}): every 2 L increments Y gets 2^4 = 16 increments (matches the "16" law).
- Overflows alternate: type 1 when T starts X (L=1^n), type 2 when T starts b. An overflow is LOCAL: from the start of the
  overflowing increment (C on the 11 after PRE (1010)^n) the head goes at most ~20 cells into T, ~500-10,000 steps.
  The left end grows 2 cells (lo -34 -> -36 at 1.84e7), the deep tail keeps its absolute cells, so the prefix of the
  right side must shrink by 2 cells. Two type-1 cases fit "the first hole-then-zero (a. = 100 000) becomes a marker
  0101" (1.84e7: X||X.a.b| -> X||XX|b|; 1.91e8: X|||||X|bba. -> X|||||XbX||), plus a change just before it.
- Ambiguity that cost time: a 1010 binary digit of L and a marker of the right side are the same cells shifted, so
  "L length" and "C-start" detection is ambiguous right after an overflow. Validated anchor: real step 18366504
  (C at L end, PRE (1010)^17 C> 11 S) runs 572 steps to 18367076 (PRE' (1000)^17 C> 11 S2, left end 2 cells further),
  ovsim.py reproduces it exactly. S = 0101101010101011010001000000010101000101100001000101,
  S2 = 0101010010101010110110101010010101000101100001000101.
- Next idea: a symbolic overflow simulator: concrete left end + n, T abstract beyond its first few symbols, using the
  Lean Read interface (L 0 1 0 D> T ... L q> 0 0 b T') as a macro step whenever D starts a read; prove the overflow
  with symtm for the concrete prefixes that occur (type 1: T = X |^m ..., type 2: T = b |^m ...).
- ovt1.py (on /tmp/fineall.txt, 2a, all 9 overflows to 2.71e10): from the start of the overflowing increment
  (C> on the 11 after PRE (1010)^n) to the first later C> on 11 two cells further right with 1000 to its left:
  TYPE 2 (4 of 4: 4.47e8, 3.83e9, 1.13e10, 2.71e10): right side `b|||||Y` (parsed right after the 11) becomes `X||||Y`
  (parsed 2 cells after the new 11), Y untouched, 316-352 steps: the leading two and one marker collapse into a one,
  same absolute right end. Clean rule.
  TYPE 1 (1.84e7, 1.91e8, 1.68e9; 8.34e9 and 1.75e10 do not parse after): `0XX||X.a.b|..` -> `0XX||XX|b|..`,
  `0XX|||||X|bba.b..` -> `0XX|||||XbX||b..`, `0XX||||||b|||.abbXbX..aba.b` -> `0XX|||||X||||...X..|.aba.b`;
  534 to 9,734 steps, so reads are mixed in. Not yet a rule.

### Overflow simulator (7 Dec, later; patch twins-2ab-overflow-left-end)
- ovmacro.py: an overflow = fixed left-end walk (12n+76 steps) then, type 1 only, one unusual read; afterwards every
  L increment is one plain read of the word `|`+T at h+4 (inc^1 exactly).
- Lean (symtm, max_seg=40): ov_one `L 0 0 PRE (1010)^n C> 1 1 0 1 0 1 R` -> `L PRE 1 0 0 (0100)^n 0 1 0 D> 0 1 R`;
  ov_two `L 0 0 PRE (1010)^n C> 1 1 0 0 1 0 1 0 1 R` -> `L PRE 1 0 0 (0100)^n 0 C> 1 1 1 0 1 0 1 R`. Both twins.
- Open piece: the read of `0 1`+W started by ov_one. aread.py simulates it standalone (context 1010 010); it reproduces
  all 5 type-1 overflows of 2a; it exits like a marker-led read (C at -4, context 101) and its traces show the
  4-cell middle-counter walk (E/B over 0001/0101), not the 3-cell tail walk. f(W) for short W in aread.py table.

### 8 Dec check-in
- Tabulated the unusual read f on W = P + "a." + "X.b" (aread.py, P = X followed by up to 3 of . X b |). Partial
  pattern: when P is X followed by ones and markers, f(W) = | + P' + | + rest with the last X of P written as ".X"
  (X -> |.X|, XX -> |X.X|, XX| -> |X.X||, X||| -> |.X||||), i.e. the hole+zero becomes a marker. Many other P give an
  output that does not parse as a tail (phase shift), so f is not a map on tails in general; the real W are a special
  family. Not solved. Both patches (twins-2ab-marker-doubling, twins-2ab-overflow-left-end) queued in incoming/.
