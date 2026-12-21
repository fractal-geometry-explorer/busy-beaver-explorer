# G12 family 3 (1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF and kin) — handoff, 7 Dec 2026

Merged in busy-beaver-explorer #833 (merge train 5): two-counter race, right counter never resets,
stretch boundary predicted and confirmed at step 182,816,702,357, no halt to 1.9e11.
Repo tools: holdouts/1RB1LE.../c/seg.c, py/counters.py (table of L/Z race per epoch).

Next step (not started): log every stretch boundary to 1.9e11 (the middle runs and Z before/after each
carry into the middle) and find the map between stretches; then jump whole stretches and look for
0 1 0 left of a leftward D only at boundaries. fl*.txt here are `tmrun ... at F L` outputs
(T to 1e11 and 1.9e11, M3 to 2e10); jump.py/codec.py/lib.py are the scratch versions of counters.py.

## 7 Dec 2026: boundaries decoded empirically (patch g12f3-boundaries in merge-train/incoming)
jumper.py (exact accelerated sim: per-case carry costs measured on the machine, exact ints; re-detects the engine
cell B and L's width after each boundary) runs T to 1.69e34 in 10 min, no halt; jr8.txt = full log (STRUCT lines =
layout changes). 20 boundaries: extend Z / shorten run next to Z by 6 / remove a used-up gap / cut L's low 7 (or 2)
digits into middle material (next epoch n drops 3-12). Old fit-based jumper drifted by a few steps past 1e14 (float
rounding); ignore jr4/jr5. Longrun job ...-jumper stopped (superseded). Next: write the boundary map on
(n, middle material, Z layout+value) and check it against the log.

## 7 Dec 09:50 — step 1 done, step 2 started (coordinator: prove boundary map keeps whole digits)
lean/Carry.lean (in patch g12f3-nearmiss, 3 commits): carry/carry_blocks (L increment, any length, 2n+7 steps),
zcarry (Z words: j threes + word v<3, 16j+7 or 16j+15 steps). Next: Z bits ('b' digits), gaps, and the carry out of
the last word = extension. Right end at overflow: top words all 1100 then a single '1' cell then blanks; after the
extension the end reads '0 1011' (jump 35 in nearrun/jumps.jsonl). Trace the real boundary from jumps.jsonl states
(synthetic left contexts gave misleading traces).
zext done (extension boundary). Next: Z bits/gaps and the left-side boundaries (shorten/remove/cut).

## 7 Dec (later) — boundary decomposition (step 2), patch now 5 commits
Every step of every count (17,040 events from the 142 jump states, plus all boundary events) is one of:
F< run (F over 1s), D> run (D writes 0 over 1s), f (F0), S = D0 A0 B0 C1 (`0 0 1 -> 1 1 0`, ends F),
T = D0 A0 B0 C0 (`0 0 0 -> 1 1 1`, ends D two right), W = D0 A1 E1 B1 (D walks left over a 0111 group).
`D0 A1 E1 B0` and E0 never occur. mac.py prints any count in this alphabet (tr.py/ov.py/stop.py helpers here).
A boundary = the ordinary outbound pass through the middle + either zext (end `1`) or zwrap (blank end:
(1100)^k -> (0111)^k, D walks back over them) + a stop fix where the walk meets `000` (A-stop, S) or `1111`
(D-stop, D>4 S F<2 fT D>2 S) + the SHIFT PASS: F walks left and moves every separator 0 one cell right
(`f D>1 S`, Lean sep/shift_pass) + when the pass reaches B it carries on as an ordinary L count (dips into L).
So shorten/remove/cut are not separate mechanisms: they are the shift pass meeting different material.
Lean (Carry.lean): zwrap, shift6, sep, runs/rr/passCost, shift_pass — all kernel-checked.
Open: the outbound pass through the middle is a recursive zig-zag (D>k sweeps write 0s that then act as a tiny
000/111 counter: S F<j fT D>j ...); it leaves the middle unchanged except a parity flip at offsets 16-17.
Characterising it with run lengths as variables is the remaining hard part of step 2.
Key insight (7 Dec late): the "middle" is NOT static material — it holds the LOW digits of the right counter in an
exotic code. Odd (rightward) events alternate deep (reach Z) and shallow (turn inside the middle). Within the
outbound pass, a D> sweep zeroes a run 1^a, and that zero region then works as a small 000/111 binary counter
(carry, then S pushes the material on its right one cell) until the material to its right is absorbed; rows of
`F` positions at each S are printed by the snippet in this note's session (see mac.py; event 1 from jump 16).
The repo's generic run-length rule prover (tools/py/bbtools/rleaccel_rec.py, K=1,3,4, 60 s) reaches only 1e7
steps here — the nesting defeats it. Next: write the middle's digit grammar (which run shapes occur, how one
increment rewrites them), verify it on every count from the jump states, then Lean rules per digit move.
10:50 — astop (6 steps) and dstop (23 steps) proved by rfl; patch now 6 commits. Checked on all 8 wrap boundaries
(n=91,109,148,166,184,235,253,301): zwrap -> d_walk groups -> astop|dstop -> shift_pass over the runs read off the
tape lands F exactly where and when predicted (passCost). Remaining for step 2: the outbound bridge crossing.
Bridge crossing (event 1 of jump 16) in higher macros (Cj = F<j fT D>j = `carry`, S, sh = shift/sep, Wx = word cross):
D>12 S C2 S F2 sh C4 S C2 T D>1 S F5 sh C7 S C2 S F2 sh C4 S C2 T Wx1 D>7 S C2 S F2 sh C4 S C2 T Wx1 D>10 ...
A ruler-sequence pattern: the zeroed run is a binary counter (carries C2, C4, C7 ...) interleaved with S pushes.
Next: state "counter in a zeroed run pushes k cells" as one lemma by induction (like L's counter), then compose.

## 7 Dec 12:40 — general picture of the middle (coordinator: try a general rule; land proved parts first)
The early middle (59 cells at n=49) is consumed by boundaries: bridge B..first word = 59 -> 29 -> 9 -> 5 cells.
From n>=175 every jump state parses as
   L digits | tail (one of 11101110, 011101110, 1111110, 1110000; others only in a cut epoch) | bridge 00110 (or 001111011)
   | b | w^a ( [111101] b w^c )* | end (`1`, `01011`, or (1100)^k blank)
The only gap type left is [111101] followed by a 1-cell bit b ('0' = 1). Gaps are created by wraps (the shorten
remnant 1^4 0 1) and removed later (n=301: all merged, b w53).
A gap+b is a transparent binary digit: a carry crosses it with `D>4 S F<2 fT D>2 T`, the return F pass restores it
with shifts (jump 108, events 28222/159294/290366). The D-stop after zwrap is exactly the walk meeting a gap
(`1111 0 11` = gap + b); the A-stop is the walk meeting the bridge.
So the late regime is a mixed-radix counter: L (binary) + right counter (base-4 words with interspersed 1-bit gap
digits), and boundaries = wraps that rewrite the lower words by one shift pass and add/remove gaps.
Plan: (1) Lean lemmas gcross (carry through gap+b) and greturn; (2) an abstract late-regime configuration
(tail, bridge, segment list with values, end) + its transition per count/boundary, verified against every jump
state; (3) then look for an invariant or a proof that the abstract system never reaches a halting tape.
bridge.py / show.py and the snippets in this session live in /home/user/work/nearrun (copies here).
12:55 — gcross (21 steps) and ginc (29 steps) proved by rfl; patch now 7 commits (still in incoming).
late.py: grammar parser for the right side (bridge, b, words w0-3, gap g<bit>, end). Over 13,050 count states from
jump states n>=175 it fails on 3,546; the failures show the missing tokens: a second gap type [1111111010]
(1^7 0 1 0, n=175-205), a third [111010] after wraps (n=286,301), and words in shifted phase (1110/1010...) for the
rest of a stretch after a wrap. Next: add these tokens, get 0 failures, then write each token's carry/return lemma.
13:35 — late2.py: DP parser with tokens w0-w3 (1011/1101/1010/1100), g1/g0 (1111010/1111011 = gap+bit),
h (1111111010), k (111010), bridges B1/B0 (00110+bit), Bw (001111011), Bv (001111010). Parses 11,914 of 13,050
count states from jumps 55+ (B re-found within +-15); the 1,136 misses are all inside cut epochs (n=184,217,235,247),
where the bridge is being rebuilt ("1011 1111 1110 1110 1111...").
Carry behaviour (synthetic, D arriving from the left): w3 crosses in 6, g1 crosses in 21 (Lean gcross), g0 increments
(Lean ginc), h crosses with a dance that runs into the following word and is restored by the return pass (jump 60,
events 8/24/40, "D>7 S F<2 fT D>2 T ..."). k never reached by a carry in 200k counts from jump 129.
Next: token-level abstract simulator (L value + token list with values), validated against jump states; it shows
whether the boundary evolution is regular or Collatz-like.
14:30 — regular or Collatz-like? L's value at each overflow (jumps.jsonl, iL/2^m) is not random: it is 0.35-0.40
(n<=217) or just past a wrap of L, 2^-7..2^-11 (n>=235), and its bits are sparse with recurring motifs
(1011001010101100000001..., 1000000100000001000000000101...) that reappear shifted at later boundaries: L at
the boundary seems to record where earlier boundaries fell. Next: fit an exact recurrence for (n, m, iL, Z layout)
from one boundary to the next on the 20 logged ones (the counts are a race: each count adds 1 to both counters).
14:40 — race arithmetic: every logged overflow state has Z = 2^cap - 9 (jump states are 9 counts early), and
between overflows with no cut in between dL is an exact power of two (2^19, 2^20, 2^40, 2^16, 2^15, 2^21: the new Z
capacity minus what the boundary leaves in Z). dL is not a power of two only across cut epochs (L loses low digits).
So the dynamics is binary arithmetic (adds of powers of two plus digit cuts), not Collatz-like multiplication.
Next: write the cut as an exact map on L's bits and the boundary as a map on (L bits, Z layout); check on all 20.
15:35 — cut check: across the overflow event and 3 more counts L only increments (same prefix, low part +1 per L
count) at every boundary except n=184, where L shrinks 61 -> 57 digits and the tail grows (01110 -> 01111110111011100).
So most cuts happen later in the stretch, when L's own overflow carry runs into the rebuilt tail, not at the Z
overflow. Next (when resumed): follow the stretch after each wrap to L's overflow and log the tail/L rewrite there.
Paused here; no check-ins scheduled.
15:50 (coordinator: continue at full speed, no check-in replies needed) — lcut_log.txt logs the L-overflow
event of every cut stretch (jumps 24,59,77,88,98,117: before / after / next jump state). Picture: L's low end is not
clean 000/111 next to B; it holds separators (single 0s, e.g. `1^9 0 111 0 111 0`) that the F pass shifts. At L's
overflow the carry zeroes the clean high part; the low structured part survives, and by the next epoch the engine
sits 5-11 cells further left (B 113->102, 188->180, 222->217, ...), so that material joins the bridge on its right.
So "cut" = L overflow with structure in L's low end; the bridge is rebuilt from it. Next: express the low end as
(clean digits)(separator runs) and follow the separator runs across epochs: they are the true "middle".
17:35 — L's low end (cells after the last clean digit up to B), per stretch: normally `0 111 0` (or `0 111 0 111 0`);
in cut stretches it grows (`0 1^9 0 111 0 111 0`, `0 1^6 0 111 0 111 0`, `0 111 0 1^6 0 1^5`, ...) from separators the
wrap's shift pass pushed across B. At the next L overflow the engine moves left by exactly
len(low end) - 8 when the low end ends in 0 (jumps 24, 59: 11, 8) and len - 12 when it ends in 1^5 (77, 88, 98: 5, 9, 12),
which puts the standard low end back next to the new B; the rest joins the bridge.
Next concrete target: a Lean lemma for one whole count in the late regime (B1/B0 bridge, words, gaps) for any L and
any token values, composed from carry, a bridge-crossing rfl lemma, zcarry, gcross/ginc and shift_pass.
19:50 — Lean count2 (kernel-checked): one whole late-regime count (two D events) from
  0 1^r 000 P | 0 0 (1100)^(j+1) zw(v) R   to   0^(r+1) 111 P | 0 0 1101 (1011)^j zw(v+1) R
in 2r + 16(j+1) + 23 + tz v steps: = tbeat (T at B) + zcarry + carry (r+2) + cfix (8 steps). L +1, Z +2 per count
(Z LSB-first base 4: 1101 = 1 replaces 1100 = 3 with a carry). Patch now 8 commits. Matches synthetic simulation for
r in {3,6}, j in {1,2}, v in {0,1,2}. Remaining count cases: j = 0 (first word not 3) and the L side when B-1 or the
low run is not of this shape (other phase), then iterate.
21:45 — Lean count1 (lowest word 1 -> 3, 2r+38 steps; tbeat + zturn 1 + carry + cfix2). Z gains 2 per count so in
the late regime its lowest word stays in {1,3}: count2 (lowest 3, j+1 threes) and count1 (lowest 1) cover every count
that does not overflow Z. Patch 9 commits. Next: encode L as binary (low end `0` then 000/111 digits, r = 3*(trailing
ones)) and Z as base-4 words after `00`, prove count : (x, z) -> (x+1, z+2) on encodings, then iterate by induction
to jump a whole stretch (until L or Z overflows).
00:00 (8 Dec) — lean/Count.lean: Lenc/lbits (L as m digits), Zenc/zdig (Z as k+1 base-4 words), linc/zinc (carry
shapes of +1), count_num (one count on encodings) and stretch: n counts at once, x -> x+n, z -> z+2n, any m,k,x,z with
x+n < 2^m, z+2n < 4^(k+1), z odd. Kernel-checked. Every jump state from n=253 on (jumps 106-141) has exactly this shape
(L whole digits from cell 1, B = 3m+2, B-1 blank, B and B+1 blank, words from B+2, lowest word odd).
Two kernel claims added to status.json, pages rebuilt, test_holdouts OK. Patch 10 commits.
Next: the boundary at the end of a stretch (L overflow and Z overflow from this shape) as lemmas, so stretches chain.
02:30 — stretch_blank (Count.lean): with blank tape past L's top digit (true in every late state: cells <= -3 blank,
L's MSB digit at -2) L's overflow just writes a new top digit (carry turns on blank 000), so a late stretch ends only
at a Z overflow; x < 2^m, any n, result in m+n digits. Patch 11 commits.
Late Z layout: the "bridge bit" is part of Z's first word (00110b = 00 + word 110b at B+2). Z = words, then gap
[111101]+bit, then words... (jumps 106-141: w10 g w39, w53, ...). Next: mixed-radix Z (words radix 4, gaps radix 2)
— carry-through list lemma with d_cross3 / gcross, return with f_back and gback (F over shifted gap 1110111 restores
1111011 in 14 steps, cross_l convention u=[true]) — then the Z overflow at the far end (zext / zwrap) from this shape.
04:00 (8 Dec) — DECIDED OUTSIDE: busycoq PRs 133/134/135 (Alex Havrilla, 3 Dec, unmerged) prove M1, T, M3 never halt;
compiled here at 69c20cb, closed (upstream-watch/busycoq-prs/132-137). Their proof (~28k lines Rocq, shared engine with
132): eras as lists over a 3-letter word alphabet (WV/WK/WQ), a regular invariant Good199 checked by tables, era ->
era progress, start chain from blank. Our Lean (Carry.lean, Count.lean) is explanatory: counters, stretches, boundary
pieces; it does not decide. Patch commit 12 cites the PRs (external.json, decisions nonhalting, pages). Lean work on
chaining boundaries stopped; scheduled check-ins cancelled.

## 06:00 8 Dec — 1RB1RF pair (3a/3b): run = orbit of S -> 0 V(S)
- Top visits: B at q with "111"+blank on the left; exit C at q-1; 10 steps (3b; 12 in 3a) later B at q-1 on 0 V(S). Start: step 14 (3b)/16 (3a) on "11".
- Seven rules (zvis) proved in Lean, lean/Visit.lean both twins, nonhalt_of_visits. Patch: merge-train/incoming/1rb1rf-visits.patch.
- Word calculus on {0110,0010,1100}*: V(0110W)=0010W, V(0010W)=0110V(W), V(1100W)=1100V(V(W)), V(blank)=0110. Closed 11-state DFA.
- Top tapes (00110)^k X; X cycles 4 stages; stage A ~ (0110)^12 0011 Y. Stage D windows 110(1100)^m... need V-of-tail prefixes.
- SAT (twin/osat.py, outward DFA + Cl relation + Top) UNSAT up to 21 states. Tape-level CTL of the 7-state twin split machine (sat7.py) UNSAT up to 14.
- Next: symbolic calculus for the defect region (stage D), or richer SAT with V-image prefix branching.

## ~08:30 8 Dec — 1RB1RF: stage-A form and closure attempts
- zvis dumps (twin/zvisd.cpp, ck1/): from top visit 19 on, every 4th top tape is P^k (0110)^12 0011 Y, Y in C (checked to tv 121, Y up to 22,983 cells).
- Four-step map from (0110)^12 0011 Y returns to that form for all 1,650 random Y in C (up to 20 words) — twin/g4.c + acyc2.py. With M<6 copies of 0110 it fails; M>=8 works.
- Stage computations: A->B (rule 01), B->C (rule 000), C: 0011100 rule, call on S=(1100)^11 011 Y, so Z=V^2048(011Y); D: X_D=110(1100)^11 Z, V(X_D)=110(0110)^11 0011 Y'.
- Visit tree (twin/tree.py) handles reads of V-images; tchk.py = greatest-fixpoint closure check for a fixed DFA; rdiag.py traces failures.
- Shapes of all visit tapes in 6 cycles: 40 shapes (twin/shapes.py), e.g. C, 11C0C, C011C, C010C, 011C, 000C, 110C, C0011C.
- Per-shape union language: gap was the doubling step (needs (1100)^j · Zfamily components). build7 adds them; Python checker too slow at ~thousands of states -> port tchk to C++.

## ~11:00 8 Dec — 1RB1RF: closure checker progress (twin/dump11-14.py, chk2.cpp with WX=<state> "last removal" trace)
- Real cycle indices (g4 reps): D at r=12,16,20,24; A at 13,17,21,25. r=28 (C->D) is already too slow to simulate directly (V^2048 on a long tail).
- Stage D chain closes in chk2 once Z is typed by counter parity: components 0110C/0010C and (1100)^j.dC, 110(1100)^j.dC, 0110(1100)^j.dC, plus outputs (1100)^j.011N and 0000C. CLB 110(1100)^j.0110C -> (1100)^{j+1}.011N for j=0..11.
- The base of the D chain needs W0 = V^odd(Z) to start 0010 (V(0110W)=0010W, V(0010W)=0110V(W)).
- Real tails: Y in 1100C at A stages r=17,21,25 (r=13 is a transient). V_A^n(1100W) = 0 V_B^{n-1}(110 V(W)) for n>=2. Random tests: V_B(110C) in N (0/5000 fail), V_B(110N) not, V_A(0110N) not, V_A on general N halts often.
- Whole cycle on the tail: Y=1100W |-> Y' = V^2046(110 V(W)). V(110 V(W)) always starts 1100 (so stays 1100 forever), but the junction then moves right one level per doubling; junction-free Y' needs enough applications. Real tails: steps to reach 1100C are 16, 9, 3 at r=17,21,25. Random W of <=9 digits: 300/300 reach 1100C within 2046.
- So a pure regular invariant "Y in 1100C" holds empirically but its proof needs a bound on junction-resolution time; open.
- ~12:00: wsim.cpp (word-level top map) reproduces A stages at cycles 1-3 (Y lengths 51,103,167) but the 4th cycle does not finish in 300 s: V(1100W)=1100V^2(W) nesting makes work grow like 2^(number of 1100 digits). Direct simulation, even at word level, stops at cycle 3.
- dump15.py (Y in 1100C, Z in 0110N): the checker now fails only at the D stage. Closing it needs "the junction reaches the tape end within the V^2046 budget", which is a counting fact a regular language cannot express. Open: either find a regular strengthening (junction position vs count of 1100 digits) or a hand proof by induction on the counter.
