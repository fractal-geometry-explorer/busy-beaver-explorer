# Window avoidance for the G11-X twins (lead 18, 6 Dec 2026) -- working notes

Machines: 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE and 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA (same program).
Program: py/vx.py in the repo folder of the first machine. Tokens (mirrored tape): a=0110 b=0010 D=1100 z=0000.

Facts found (computational, scripts here, need /home/.../py/vx.py on the path):
1. From round 24 on (checked to round 124), at round 4e the tape is (00110)^e . F0 . X with
   F0 = 0011100 D^8 a 01 a^11 0 (90 cells) and X a pure token word over {a,b,D} followed by blank (front.py, pkt.py).
2. The visit packets the front sends into X are the same every epoch from round 32 (pkt.py): 2047 = 1024+...+1 aligned
   visits at X's first cell, and a big stream at X's second cell.
3. Every epoch the whole token word X is re-gridded by one cell: at round 4e+1 the tape is a token word on the grid
   shifted by one (grid.py). The stream at the second cell does that conversion, cell by cell, down to the tape end.
4. Junction calculus (jc.py, MODE=110): tapes N . j . Y with N, Y arbitrary token words and j in {000, 001, 011, 110}
   are closed under one visit, and no halt window is met (8 abstract states). So a tape with one junction of these
   four kinds never halts.
5. jc3.py / jc4.py: same calculus with the front kept concrete (front cells upper case). Remaining imprecision: the
   abstraction cannot see that nothing lies between the front and the junction '0' at the front's end.

## Later on 6 Dec
6. jc9.py (regions as token counts 0..RC or "many"), RC=3: from the front, first spurious window after ~150k
   steps: two junctions 001.001 meeting with an empty gap near the tape end.
7. jc11.py / jc13.py (regions as exact token strings of length <= RC, else "many"), RC=2, LKEEP=8: no halt window
   up to 685k steps and 22.5k abstract states, not converged in 28 min. Running as longrun job
   1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE-window-closure (jc13.py, checkpointed).
8. Lean plan if it closes: step-indexed proof. Claim(n): for every abstract state q, S in gamma(q), R:
   (forall S' in gamma(Sum q), m <= n, alive <S',R,B> m) -> alive <tail S, cons (S 0) R, F> n, by strong induction
   on n, using the micro-step rfl facts of Visits.lean; gamma(q) = Lang of an NFA whose edges are the abstract pops.
   No termination proof needed. T^e prefix handled by R5 frames (11101)^e on the right.
9. LKEEP=8 and LKEEP=24 runs: spurious windows after ~725k / 760k steps, always with 2-3 junctions right behind the
   front and a counter only a few digits long (the abstraction allowed X of 3 tokens). Real X has a fixed 160-cell
   prefix from epoch 12 on (0110110011000110...). Job -xpre (jc14.py, XPRE = that prefix, LKEEP=168) starts from
   F0 . prefix . (long counter) instead.
10. -xpre job (stopped at 670k steps): one spurious window ('10' after two 001 junctions with an empty gap), and
    1,696 distinct top states: the abstraction lets junction states of X leak back into the front (the front reads
    X's first cells), so fronts other than F0 appear. Next idea: cut the epoch at a point where the front never
    reads X (compute the exact sequence of visit packets the front sends, as numbers, from a fully concrete run of
    the front with X opaque), and run the junction calculus on X alone with that packet sequence as its input.
11. THE EPOCH MAP (iface.py, qmap.py). The front's whole interaction with the counter X during an epoch is:
    round 4e: aligned visits at X's cell 0: 1024, 512, ..., 1 (2047); then visits at cell 1: 2, 124928;
    round 4e+1: visits at cell 1: 65536, 32768, ..., 2048; between them the front only reads X's cell 0 (always 0).
    Hence X_{e+1} = V^253954( tail( V^2047(X_e) ) ), checked equal to the real run for e = 7..29.
    So the machine never halts iff iterating this map from X_7 never makes a visit meet a halt window
    (and the dropped cell is always 0).  xq.py runs the junction calculus on this map.

## Later on 6 Dec (2): how each epoch's junction is flushed
12. Queued in the merge train as g11x-epoch-map.patch: py/epochmap.py (map + clean --iface), py/junctions.py (= jc.py,
    one-junction lemma), README section, recent.d entry.
13. Counts: in X_e (old grid) #digits - #D = 17 at every epoch 7..29 (flow.py).
14. jflush.py: X_e stays pure (one grid) during V^2047. After tail, the junction sits in the fixed prefix for visits
    1..9 (positions 0,0,0,4,4,12,12,36,36 on the new grid), and visit 10 makes the WHOLE tape pure on the new grid
    (from epoch 11 on, always exactly visit 10; 20/72/14/26 at e=7..10). After that the word stays pure (a pure word
    under V is a plain counter: only R1-R4 apply, all grid preserving, and no window can occur).
15. The flushing visit is a wave (tr10b.py): it walks the new grid (cells 0,4,8,...) with a large count, crossing the
    old-grid word by R6/R7 steps that each spend one visit and send single visits ahead on the old grid. Its count
    (wave.py, log2 of the count at each new-grid cell) is >= 2^8 everywhere inside the old tape (minimum at cell 168,
    inside the fixed 160-cell prefix) and reaches 2^835 at the old tape end at e=29; past the end it decays and writes
    the new cells (the growth of the counter).
16. So the window question reduces to: (a) visits 1..9 and the start of visit 10 are fixed (prefix is fixed), (b) a
    wave with count >= 2^8 entering any old-grid word Y from this prefix crosses all of Y and leaves a pure new-grid
    word. (b) is not regular as stated (the count can halve at digits); it needs a quantitative condition on Y, e.g. a
    lower bound on the wave count in terms of prefix counts of the new-grid tokens, kept by the epoch map. The
    single-visit closure from the concrete tape after visit 9 (jf.py MODE=c:...) is too coarse: its norm forgets
    the count and returns junction states.

## 7 Dec: the counter is a number (value view)
17. Read a pure token word with weights: walking from the head, a digit at current weight w contributes bit*2^w and
    raises w by 1; a doubler D lowers w by 1. One visit at the head adds exactly 1 to this value Val (a digit with
    count n at weight w passes floor/ceil(n/2); D passes 2n; this is consistent with the weights). (val.py)
18. Val(X_e) = 122873.0068659065... for every e >= 17 (differences 1e-12, 1e-16, 1e-24, ... 1e-67: the fractional
    part is refined at deeper and deeper weights). The top 17 digits (weights 0..16, after the last point where w<=0)
    are always the binary number 122873. Weights go very negative in the settled prefix (min -263 at e=23), so the
    prefix holds the fine fractional digits.
19. Per epoch: Val 122873.f -> +2047 -> 124920.f -> tail + 10 visits (wave) -> f' (< 1, final weight 0: the integer
    part is consumed) -> +253944 visits -> 122873.f' (the overflow writes the new top digits; writes on blank tape are
    not value preserving). f: .003357 .004638 .006542 .006527 .006927 .006866 .006866 ...
20. The wave of visit 10 is that unit increment: its count at new-grid token p is 2^(B(p)) * 1.007 where B(p) =
    #D - #digits of the NEW word (X_(e+1) types) before p (wave4.py: log2 n(p) - B(p) in [0.99, 1.01] until the end).
    So the wave survives exactly as long as the new word's weight stays <= 0.
21. Token types are monotone in time at a fixed token index: a D never becomes a digit; digits sometimes become D
    (ttypes.py, every epoch 7..30). Every proper prefix of X_e has B > -17, and B = -17 at the end.
22. Visible structure (aligned by index): settled prefix in {a,D}* that never changes again and grows each epoch,
    then an active zone with b's, then the fixed top "...aaaaaaabaabbbbbbbbbbabbb". The machine is computing the
    fractional digits of a fixed real (0.0068659065...) in this positional system; whether a window can appear
    depends on how those digits are produced. A proof likely needs the exact arithmetic of tail+wave (f -> f').
23. rnd.py: random pure token words whose first token is a digit, then tail, then single visits until pure: 1,199
    of 1,200 became pure with no halt (one needed > 5000 visits: head "bbbbbb"). Words starting with D halt at once
    (tail leaves 100). So flushing looks generic; the epoch question is how fast.
24. wave5.py (e=20, counts >= 64): per new token the wave count goes n -> 2n or 2n-2 (new D) and n -> (n-c)/2 with
    c in {0..5} (new digit). Deficit relative to 2^B grows by at most 5*2^-B(p) per token, so the wave survives if
    sum_p 5*2^-B(p) stays below its starting count factor. With types monotone (21) this gives a candidate inductive
    invariant: a lower bound g(p) on the balance profile B, kept because B only rises at old indices. Missing: the
    exact local wave lemma (finite table of junction contexts with symbolic count), and the end region (the top 17
    digits 122873 and the tail growth).

## 7 Dec (2): how robust is the epoch?
25. rany.py: for 1,000 random token words a.Y (Y over a,b,D, up to 80 tokens) the epoch map never halts and gives a
    pure word starting with a. With b first the result starts with D (and the next tail would halt at once).
26. rpre.py: with the real 160-cell prefix P, P.Y for random Y (up to 2,000 tokens, any mix, b-heavy too) always
    gives P.Y' pure: prefix kept, no halt.
27. But not universal. fl.py/hill.py (hill climbing on Y, 40 tokens): flush times 101,422 and 201,310 visits, and
    aaaaabbbbbbaDabbbDabbDabbaDabbbbbabbbbbD needs > 400,000 > 253,954, so the epoch ends with a junction left. That
    word still recovers (pure again after 2 more epochs, no halt), but random tapes with two junctions halt about
    half the time (r2j.py, also with the second junction at the head), so a proof cannot rely on that.
28. The slow words are digit-heavy: their weight (digits minus D from the head of P.Y) reaches 20-22. The real
    counter keeps every proper prefix at weight <= 16 (final 17). Hill climbing restricted to weight <= 16
    (hill3.py) found flush times only up to a few thousand visits (a^20 gives 3,082). Working hypothesis: Inv(X) =
    "X = P.Y pure, proper prefixes of weight <= 16" is kept by the epoch map and forces a flush well within the epoch.
29. inv.py: 260 random Y with P.Y of proper-prefix weight <= 16 (ceiling-hugging walks, 100 and 400 tokens): the
    epoch result is pure, keeps P, has proper-prefix weight max exactly 16 and final weight 17. Candidate invariant
    Inv(X) = "X = P.Y pure, every proper prefix of weight <= 16".
30. Proof plan for Inv (not started in code):
    - stage 1 (V^2047) and the counter visits after the flush never change token types, so weights are unchanged
      there; only the tape end grows.
    - visits 1..9 after tail stay in P (concrete).
    - the flush is NOT always visit 10 under Inv (P.a^20 needs 3,082 visits), so the proof must count visits: a
      junction at a position of weight w is hit about once per 2^w visits; with w <= 16 that gives about 3*2^16 =
      196,608 < 253,954 (tight; likely why the numbers work).
    - wave steps with large counts: count = M - d with M = 2^B*c0; track d mod 2^K and B capped, giving a finite
      abstraction of the count; exact counts below 2^K.
    - one-junction lemma (py/junctions.py) gives no-halt throughout.
    A web search for the machine name found no outside analysis.

## Wave lemma (7 Dec, for the family X thread's CounterLemma)
Coordinates: B = the counter right after the 90-cell front (same as X here), tokens D=1100, o=0110 (a), i=0010 (b);
e(prefix) = #digits - #D.
31. **Inv17 is NOT enough.** B = P . o^19 i^5 D o o (P = the fixed 160-cell / 40-token prefix of the real counter)
    satisfies Inv17 (proper prefixes <= 16, e(B) = 17), but the junction left by U' needs 262,154 visits to flush
    (> 253,952), so B' is not pure: CounterLemma with Inv17 is false as stated. (Here the run recovers in the next
    epoch without halting, but tapes with two junctions halt about half the time, so this cannot be absorbed.)
    hill5.py finds it; stall.py shows the mechanism.
32. **Flush mechanism.** The widget left by U' stops only at 1-digits (i): U sweeps over D and o (U(D S)=D U(V S),
    U(o S)=D V(U S)), stops at i (U(i S) = D 011 S), and then needs 3 carries per further i (011->001, 001 i -> o 000,
    000->011, ...). A carry reaches depth x once per about 2^e(x) head visits, so a stall at a high-e i costs about
    3*2^e(x) visits. With e up to 16 a few stalls already exceed the epoch.
33. **What the real counter satisfies (much stronger).** From epoch 10 on (epoch 9 is an exception, its top is not all
    digits): B = F . I with every prefix of F of excess <= 1, e(F) = 0, and I = 17 digits; from epoch 12 on
    I = iooiiiiiiiiiioiii (epoch 12: oooiiiiiiiiiioiii), and F starts with P. So all the slack in Inv17 is unused:
    the counter is a fraction part F (weights <= 1, value < 1) plus a 17-digit integer part I = 122873 or 122872.
34. **Inv* test.** B = P . F . I with prefixes of P.F of excess <= 1, e(P.F) = 0, I in {iooiiiiiiiiiioiii,
    oooiiiiiiiiiioiii}: 210 random F (60 to 300 tokens, including (oD)^n / (iD)^n oscillations at excess 0..1):
    the flush is always at visit 10 of the U-pass (the wave), B' again has this shape, and I' is one of the two
    values (istar.py). With I arbitrary (17 random digits) the shape is not kept (istar2.py: tops with D, F excess
    up to 6), so the invariant must fix the integer part.
35. Suggested invariant for CounterLemma: Inv*(B) = "B = P.F.I, every prefix of P.F has excess <= 1, e(P.F) = 0,
    I in {iooiiiiiiiiiioiii, oooiiiiiiiiiioiii}", base case at epoch 12 (concrete). Wave lemma to prove: for such B,
    the visit at step 10 of the U-pass carries a count >= 1 across all of F (count about 2^(-e_new) minus at most
    5 per token, with e_new <= e_old <= 1) and leaves a pure word; the remaining visits are a pure counter adding a
    fixed amount to I (integer part, a finite computation since I has two values and the carry out of F is 0 or 1).
36. In the operator form B' = V^253952(U'(V^2047 B)), V^2047(B) always starts with i, so U' stops at once
    (U(i S) = D 011 S): the widget 011 starts at the counter head and the flush happens during the 253,952 visits
    (my "visits 1..9 in P, wave at visit 10"). mauto.py: U-sweep compatibility automaton (m pending carries; D: m ->
    2m+1; digit b: need m = b mod 2, then m -> (m+b)/2; failure = widget 011 left there). Use it for the sweep
    started when the widget turns into 110 (V(001 D S) = o 110 V(S), V(001 o S) = o U(S)).
37. hill6.py: inside Inv* (f up to ~70 tokens), the slowest flush found is 366 visits after the 110 visit.
38. **Inv* alone is not enough either, for long f.** f = o^8 (oD)^k (excess hovers at 0/1): flush time 468, 1,068,
    3,468, 13,068 for k = 50, 200, 800, 3200, i.e. about 4 visits per token, so for k > ~63,000 the flush passes
    253,952. Mechanism: a carry reaches a token of excess e once per about 2^e head visits and the widget needs a few
    carries per token, so flush time ~ c * S with S = sum over the tokens x of Pre.f of 2^e(x).
39. **S is an invariant of the real run:** S = 8.262 at epoch 12, then 8.247, 8.245 and exactly 8.245 (to 3 decimals)
    for epochs 14..30 (the deep settled part contributes almost nothing). Random Inv* counters (120, S_in from 8.4 to
    80): every epoch output has S_out in [8.23, 8.45], flush at visit 10. So the epoch contracts S.
40. Suggested invariant: Inv** = Inv* and S(Pre.f) <= 9 (or a safe bound such as 16). Wave lemma: Inv** implies the
    widget is gone within K visits (K about c*S, far below 253,952), and the output has S <= 9 again.
41. (S as in Counter.lean: sum over tokens of 2^(excess before the token).) Flush time vs S over 70 inputs
    (random, (oD)^k, hill6 bests): flush <= 8.1*S in every case (max ratio 8.1 at S = 38, flush 308; (oD)^800:
    3,468 visits at S = 2,408). With S <= 9: flush <= ~75 visits.
42. Epoch effect on S (68 random Inv** inputs, S_old 8.3..135): no D ever becomes a digit at the same index;
    S_new over the old indices is 7.23..7.30 (always below S_old), and the tokens added at the end of f contribute
    1.000 (to 1e-4). So S_new is about 8.25 every time.
43. Statement handed to family X (wave lemma, widget terms): start z = 011 . enc(Pre[1:] ++ f ++ I'), visits at the
    head. Claim W1: if fracOK 0 (Pre++f) and S(Pre++f) <= 9 then within 128 visits the tape is a pure token word
    (no widget), with no halting window on the way (one-junction lemma). Claim W2: the word reached is
    Pre ++ f'' ++ I'' with D-positions of f'' a superset of those of f (index aligned after the one-cell shift),
    and after the remaining visits (pure counter, inc) fracOK and S <= 9 hold again.
44. **Proof sketch for W1 (value accounting).** Tape N . w . R: N pure (already re-cut, new grid), w the widget, R
    the old-grid rest. Measure a carry arriving at token index x in units of 2^e_N(x) head visits ("value").
    (a) Per token, the widget needs at most 3 carries: from 010: 010->000->011->001 (3); from 000: 2; from 011: 1;
        001 + D -> o 110 V(R) (advance, widget 110), 001 + o -> o U(R) (advance, sweep), 001 + i -> o 000 R (advance);
        110 + one carry = U, which advances through D and o for free and stops at i as 011 (U(i S) = D 011 S).
        V(R) calls on the rest only change digit bits of R (pure counter), never types, and the bound in (a) does not
        depend on bits.
    (b) Head visits K deliver at least (K - Cap(N)) * 2^-e_N(x) carries at x, where Cap(N) = sum over digits of N
        of 2^(excess before the digit) <= S(N) (value the counter N can hold without carrying out).
    (c) If the re-cut prefix never has a larger excess than the old word at the same index (types only d -> D,
        item 21/42), then e_N(x) <= e_old(x), so passing token x costs at most 3*2^e_old(x) head visits.
    Summing: flush visits <= 3*S + S = 4*S (plus the first few visits inside Pre, concrete). Measured max is 8.1*S,
    so (a) or (c) is slightly off for some transition (probably the 010 start or the o emitted in 001 D -> o 110,
    which raises e_N by 2 for one index); the constant needs checking, but any constant c with c*9 < 253,952 works.
    To formalise: an induction on R with the measure (widget state, carries owed), using Widget.lean rules and
    inc for N.

## Widget walk: exact table and index map (answer to family X, 7 Dec 03:30)
Index map. After the tail, new token j = last 3 cells of old token j + first cell of old token j+1. A widget always
sits on the last 3 cells of some old token k ("widget at k"); the initial 011 sits on old token 0 (Pre's first
token, a digit i after phase 1).
Transitions (one carry arriving at the widget at k; R = old tokens k+1.., head-relative rules from Widget.lean):
  state  next old token   emits (new index k)   new widget        calls into R       carries used
  010    any              -                     000 at k          -                  1
  000    any              -                     011 at k          -                  1
  011    any              -                     001 at k          -                  1
  001    D                o                     110 at k+1        V once on R[k+2..] 1   (v001D: o 110 V(S))
  001    o                o                     U at k+1 (sweep)  -                  1   (v001o: o U(S))
  001    i                o                     000 at k+1        -                  1   (v001i: o 000 S)
  001    blank            o o (flushed)         -                 -                  1
  110    (U, same carry)  see U                                                       1 for the U pass
  U at k: old token k is the one the 110 sits on; next old token t = k+1:
  U(D S) = D U(V S):  emits D at k, calls V once on old k+2.., continues U at k+1           0 extra
  U(o S) = D V(U S):  emits D at k, continues U at k+1, then ONE post-carry enters at new k+1 0 extra (post-carry = generated value)
  U(i S) = D 011 S:   emits D at k, widget 011 at k+1, stop                                  0 extra
  U(blank) = D i:     emits D at k, flushed
Facts read off the table:
  * the emitted token at index k is D whenever old token k is D (110 only ever sits on an old D or on an old o just
    swept, and U always emits D); at a digit index it is o (via 001) or D (U passing it). So D-positions only grow,
    index by index, and e_N(k) <= e_old(k) for every emitted index (this is item 21, now from the table, not from
    W2).
  * per old index the widget consumes at most 3 carries (i-runs: 001 i -> o 000, then 000 -> 011 -> 001); every
    transition consumes exactly 1 carry, U passes any number of indices on its one carry.
  * calls into R (V on R, post-carries) are generated value: they change bits of R and of N, never types, and the
    cost bound above is the same for every bit pattern.
Value accounting: head visits K = (value kept in N's digits, <= Cap(N) <= S) + sum_k c_k 2^e_N(k) - (generated
value >= 0), with c_k <= 3, so a widget still present after K visits forces K <= S + 3*sum_{k<=pos} 2^e_old(k) <= 4S.
The measured 8.1*S was at S = 38 with an additive constant (the concrete Pre part); asymptotically flush/S -> 1.4
((oD)^800: 3,468 visits, S = 2,408).
CAVEAT: S covers Pre++f only. The widget must also cross I (17 digits, excess 1..17): by the same count that could
cost up to 3*2^16 at the top digits, which is too much. In the real run and all tests it crosses I in the same U
sweep (the V calls of U(D S) and the post-carries turn the i's of I' into o's ahead of U). This needs a separate
finite check: widget state on arriving at I x the few last tokens of f x I' in {phase-1 images of I0, I1}.
45. I-crossing check (exh.py): all 256 fracOK f of length 8, and 3,000 sampled each of length 10 and 12, times both
    I: flush visits take only the values 10, 12, 14, 26-28, 74-76, 266-272, 4114-4118 (= 2^k + small for
    k = 1,2,4,6,8,12). The worst, 4,118, is P.aDaaaaaaaaaD.I1 (also o^8.I1: 4,114). So crossing I costs at most
    about 2^12 + 20 visits on top of the f part, and the total bound is about 4S + 4,200, far below 253,952. The 2^k
    values are stalls at digits of I' (excess k) that the sweep does not clear. To make this a finite proof:
    enumerate the widget state on arrival at I, the pending post-carries, and e_N at the end of f (<= 1). Only those
    can matter, because I' is concrete.

## W2 (S <= 9 kept), first findings (7 Dec 03:45)
46. Monotonicity alone gives S_new <= 7.2246 + S_old(f) + tail, about 10.3 at worst (tail 1.0-1.285), so W2
    needs contraction on the old f indices (family X: after the epoch, the excess there is <= -2, contributing 0.06-0.25).
47. Contraction is NOT universal: f = o^8 (oD)^k has no conversions at all (the excess keeps hovering at 0/1, so S
    is unchanged); such f have large S, so W2 must use S <= 9. Under S <= 9, f is deep except for its final rise to
    excess 0, and that rise alone costs about 1 of the 1.776 allowed.
48. conv.py (40 random epochs, every digit index of f): the conversion rule after an old D is deterministic: b
    converts to D, o stays. After a digit it depends on more history. This is the U-sweep parity automaton (item
    36): after D the pending count is odd (m -> 2m+1), so b (bit 1) matches and U passes (it emits D: conversion), and o
    mismatches (U stops, later 001 emits o: stays). After a digit the parity of m depends on higher bits.
    Next: state W2 through this automaton. The sweep restarts with m = 0 after "001 o" and m = 1 after "001 D".
    Bound the excess drop along the final rise using the bits of the rise, which phase 1 (+2047, item 45 facts) and
    the side carries fix.
49. **Inv** is not kept in one epoch.** f = D^20 o^28 (or D^20 i^28, D^12 o^20), with I in {I0,I1}: fracOK holds and
    S = 8.232, but after one epoch the top 17 tokens contain D (e.g. ...DDabbaabbbbbabbb), so I' is not in {I0,I1},
    and S computed on all but the last 17 tokens is 24-35. One more epoch restores the real shape with S = 8.232
    exactly, so this is a transient, not a halt. hillS.py found it as its starting point.
50. The real counter's shape is stricter than Inv*: at epoch 30, B = Pre . g . (digit run), where the excess over g
    stays <= -8 (falling to -63 at epoch 30) and the final ~80 tokens are ALL digits, climbing from the minimum
    straight to +16/+17. So the "integer part" is really a long run of digits (the fractional digits just below
    weight 0 plus the 17 integer digits). The common suffix across epochs grows (16, 25, 26, 30, 54, 68, 92 tokens
    from epochs 12..19). A closed invariant probably has to describe this run: "B = Pre.g.R, g of excess <= -8 and
    R a digit run of length (17 - min excess)" plus something about R's bits (D^20 o^28 has this shape and still
    goes through a transient). Next: search for a property that is closed in one epoch (sample-based closure test).
51. fracv.py: 88 random Inv** inputs (generic f) all keep Inv** after one epoch, with fraction values spread over
    0.01..0.93. The failures are special: f = D^20 . digits^28 with Val fraction exactly 0 or 1 (all o / all i)
    fail, and so do single-b variants with fraction >= 1/16 (I1) or >= 1/4 (I0). Small positive fractions
    (2^-28 .. 2^-8) pass. So the one-epoch failure set is not a value window; it depends on the deep shape (a long
    all-D stretch followed by a long all-digit run). Next: characterise it, or switch to a two-epoch statement
    (in all examples so far, the second epoch restores the real shape).
52. qsuf.py: one epoch does not force the real suffix (outputs of generic inputs keep Inv** but end differently), so
    "ends with the fixed real suffix" is not an invariant reachable from generic inputs.
53. two.py: the structured family f = D^k . R with k = 4..40 and R = all o, all i, or all o/i with one bit
    flipped at each position (806 shapes, both I values, 1,612 cases, those with fracOK and S <= 9): 689 keep Inv**
    after 1 epoch and the other 923 after exactly 2. No halts, nothing needs 3. In the intermediate epoch the flush
    always comes at visit 10 (max 10). Recommendation: the two-epoch form (CounterLemmaK with n in {1,2}). The
    intermediate shape is "Pre . f1 . top" with D in the top 17, and its flush is as fast as the normal one.
54. tops.py (the 923 cases needing 2 epochs): the intermediate counters end in one of only 5 tails, written from two
    tokens before the last D: aDDabbaabbbbbbbabbb (429), aDDababbabbbbbbbbabbb (403), bDDabbaabbbbbabbb (52),
    bDDabbbababbbbbbbbbabbb (26), bDDabbaababbb (13). But the head before the tail is NOT fracOK: in 494 cases its
    excess goes above 1, and its S reaches 275 (the input's long digit run stays unconverted and rises high). So
    the intermediate predicate must allow a high head. Candidate: "Pre . D^k . R . tail_j" mirroring the input
    family. Generic inputs never needed the second epoch in my samples; only the structured "D-block + digit run"
    family does.
55. mid.py: InvMid = "pure, starts with Pre, total excess 17, ends in one of the 5 tails of item 54, S(head) <= 300".
    Random InvMid inputs (400 + 500 samples): one epoch gives Inv** in 520 cases, Inv** after 2 in 4, and 1 case
    lands outside Inv** u InvMid:
    head babbbbbDababbDabDababb + tail bDDabbaababbb (S = 300.0) -> ...aabaabbbbbbbbabbb (top all digits but not
    I0/I1, S = 19.4), and that returns to Inv** in the next epoch. So Inv** u InvMid is not closed either. The
    picture: everything with moderate S flows back into Inv** within 1-3 epochs, through a small zoo of near-tops.
    A clean closed invariant probably needs the top to be "any 17-digit run" with a bound on S, plus a W1 that
    does not use a fixed I. That means bounding the top crossing by a finite check over all 2^17 tops (feasible:
    2^17 * few arrival states), not just I0/I1.
56. invc.py: InvC(C) = "pure, starts with Pre, total excess 17, S(all but the last 17 tokens) <= C", with any top.
    Random samples (heads with excess up to 2/4/6, tops with 10-30% D) stay in InvC(300), flush <= 530.
    But hillC.py finds exits quickly:
      h = aaaaaaaaaaDaaaaaDDDDDDaaDDDaDa, top abbaabbbbbbbaaaab: S 215 -> 334 -> 8.3 (then the real shape)
      h = abDabDabDabbbDaDabbDDa, top abbbbbbbbabbbaaab:       S 14.4 -> 457 -> 12.0 -> 8.3
    so a bound on S alone is not closed for any C we can pick a priori. Everything returns to S = 8.3 within 2-3
    epochs (the attractor is very strong), but S can spike to about 30x its input in one epoch.
57. S_total (all tokens, including the top) is not a Lyapunov function either: it rises in 8 of 300 random epochs (by
    at most 0.24), and along the spikes above it goes up by about 600 for one epoch before settling at 131079.2.
Status: W1 (flush within the epoch) is solid with value accounting plus the finite top check. W2 (closing the
invariant) is open: one-epoch invariants tried (Inv17, Inv*, Inv**, Inv** u InvMid, InvC) all fail; the multi-epoch
return is robust in every test. The next idea is a potential that combines S with how far the top is from the
I0/I1 tops (spikes come from bad tops), or an explicit k-epoch statement with k <= 3 that tracks the intermediate
shapes symbolically.
58. valmap.py: the epoch pins the counter value. For 300 random inputs with Val anywhere from 500 to 123,000,
    Val_out = 122873 +- 0.03 almost always (one case 122862.5), and S_out about 8.2-8.5. So Val is a strong
    attractor coordinate. But "|Val - 122873| <= 1 and S <= 20" still leaks for short heads (12-18 tokens):
    bbDabbbabbbD + I0 (S 11.2, Val 122873.87) -> Val 122828.6, S 23.8; DbbbabbabDab + I0 -> Val 122870.2.
59. hillC with C = 2000 (4 seeds): seed 4 exits InvC(2000):
    h = aaaaaaaaaaaaaaaaDaDDDDDaDaaaDaaDDDaDDDDaDaDaDaDD, top aaabbbababbabaaaa: S 1709 -> 2024 -> 8.28 -> real shape.
    With C = 20000 (HM 13) the climb just walks S_in up to the bound: S 19845 -> 19986 -> 8.26 -> real shape.
    So near the bound one epoch keeps the high head and adds ~100-300 (S_out ~ S_in + small); the epoch after
    that collapses it. InvC(C) is not closed for any C, but the overshoot looks additive, not multiplicative.
60. hillR.py (start in Inv**, maximise epochs to return to Inv**): f = aDDaaDaaaaDaDaaDDabbab, I = I1 gives
    S 8.72 -> 24.2 -> 9.38 and then sits at top bbbabbbbbbbbbabbb, S = 9.38 for 12+ epochs. So the return target
    "S <= 9 and top in {I0,I1}" is wrong: there are other near-fixed tops with S just above 9. attr.py (143
    random fracOK counters, random 17-digit tops, 10 epochs) all end at I0/I1 with S 8.23-8.30, so these other
    regimes are rare, but they exist. Any k-epoch return statement must use a looser target (e.g. InvC(C)).
61. **Two-epoch InvC looks closed.** hillC2.py / hillC2s.py maximise S after 2 epochs from InvC(C) inputs.
    C = 2000: 4 random-start climbs (1,500 steps each) give worst S2 = 20, 34, 78, 31; 3 climbs seeded at the known
    spike cases (items 56, 59) give worst S2 = 95, 204, 180 (the 204 case: h = aDaDDaaaaaaaaDaaaaabbbDDDaDaDDDDDa,
    top bababbabbbbbaabba, S1 = 108). C = 20000, seeded at the 19845 case: worst S2 = 5472 with S1 = 19128
    (h = DaaaDaaaaaaDaaaaaaaDaaDDaaDaaDDaaDaaDaDaaaaDDaaDDDaDaaDaDaDDDaDDDaDDaDDDDDaD, top aaaaabbababbababb).
    No HALT, no impure word, no exit. The intermediate S1 can reach about C + 300, still far below the W1 limit
    (flush <= ~4 S + 4118 < 253,952 needs S below ~62,000).
    Candidate for CounterLemmaK with n = 2: InvC(2000) B -> InvC(2000) (Epoch^2 B), intermediate S <= 2,400.
    Not proved: the mechanism is "a high head is carried for one epoch, then flushed by the next".
62. **InvC(2000) is false as an invariant (tops with D).** hillT.py: B = Pre . aaaaaaaaaaaaaDaaDD . aaaaaaabDabbbbbbD
    (S(head) = 215, excess 17) needs 794,890 visits to flush (limit 253,952); the epoch output is not a pure word.
    The prefix excess reaches 18 inside the top; a stall at excess >= 17 costs about 3*2^17.
63. Fix: InvC'(C) = InvC(C) and every prefix of B has excess <= 17 (MX = 17 in hillTm.py / hillC2m.py).
    - tops17all.py: all 2^17 all-digit tops after head aaaaaaaa: flush <= 196,618 (top aaaaaaaaaaabbbbbb = 3*2^16 + 10).
      Distribution of bit lengths: 2^k + small, k <= 17.
    - hillTm.py (heads and tops with D, MX = 17, InvC(2000)): worst found 206,090,
      head aaaaaaaaaaaaaDaDDDaaaDaa, top aaaDaaaDaDabbbbbb (excess reaches 17 only at the last token).
      Under the limit by ~48,000, but the search kept creeping up; not exhaustive (3^17 tops x heads).
    - hillC2m.py (two-epoch closure with MX = 17, C = 2000, 3 seeds): no exit, worst S2 = 78.
64. Arrival states at the top (sep.py, hillD.py). With random heads the wave usually crosses everything at visit 10;
    the big crossing costs need a head that delivers no carry (all-a-like). hillD.py maximises
    flush(h + top) - flush(a^(8+e0) + top) (e0 = excess where the top starts) over InvC'(2000) heads and tops with D:
    4 seeds x 600 steps, worst +460 (head aaaaaaaaaaaaDaDDDaaaDDDaaaaaDDDD, top bababbabbbabDabab).
    So, empirically, crossing(h, top) <= crossing(canonical head, top) + O(S(head)): the canonical all-a head is
    the slowest arrival up to the head's own W1 term. Not proved.
    The reduced finite check is one canonical head per top, but there are 65,920,000 tops under maxOK 17
    (by number of D: 131,072 / 1,048,576 / 3,899,392 / 8,912,896 / 13,926,400 / 15,597,568 / 12,673,024 /
    7,241,728 / 2,489,344 for 0..8 D). At ~10 ms per Python flush that is ~180 CPU hours: too big for brute force
    in the kernel. The data suggest a structural bound instead: crossing ~ 3 * 2^(e_max - 1) + lower-order stalls,
    where e_max is the highest excess a digit reaches inside the top (a^11 b^6: e_max 17, 3*2^16 + 10).

## 8 Dec: the conversion automaton (thread "Prove the five halt windows are never met"; scripts in conv/)
conv/ws.py is a token-level copy of Walk.lean (vis / wstep / uvis), checked against walk_B12 and against py/vx.py at
cell level. NB a widget 011/001/000/110 with nothing behind it is already a pure tape (o / i / blank / D), and
110 o^k = D^(k+1) as cells, so "flushed" must be read at cell level.
65. **The new doubler pattern is a carry automaton of the old word.** Let X = W + 2047 (phase 1). Run m := 0 over X:
    D: m -> 2m+1; digit with bit b: eff = (b+m) mod 2, m -> floor((b+m)/2). The new word (new grid, index j) has a digit
    at j iff X[j] is a digit with eff = 1, else a doubler (plus one extra digit at the end, then the incNil top).
    Reason: the widget consumes old tokens in two modes; S-mode (state 001) emits o, U-mode emits D; the mode for
    token j+1 is S iff token j was an effective-1 digit; the only writes into the old part R are single carries right
    after each D (001 D and U D), so the bit seen at token j is bit j of X + sum_{D at k} 2^(e(k+1)) (pred.py: 300
    random counters, all match).
66. **Epoch length.** Each wstep happens at a fixed new index p (fixed by the type machine of 65: before an S-mode
    token 3 wsteps after S+i, 2 after U+i; 1 after S+D; 0 inside a U sweep). With ctype = sum over wsteps of
    2^(e_new(p)) and Cap = sum over new digits of 2^(e_new): visits until the last old token is consumed
    <= ctype + Cap + 1, and in practice = ctype + (value stored in the new prefix) (cost.py).
67. **Value of the new counter (exact):** Val(W') = 253952 - ctype + post - (2^17 - 2^e_end)
    = 122880 - ctype + post + 2^e_end, where post = sum of 2^(e_new) over U-mode eff-0 digits (the post-carries of
    U(o S) = D V(U S)) and e_end the excess where the incNil top starts. ctype over Pre is about 7, so the value
    sits at 122873 + (small deep sums).
68. **Item 64 is a finite DP and the bound is false under maxOK 17.** topdp.py: tokens of the top are D / digit-eff-1
    / digit-eff-0, eff bits are free (choose the top's bits), cost as in 66. With a D in the top, crossing can cost
    ~2^19. Explicit (worst2.py, cellchk.py, cell2.py at cell level):
       B = Pre . o^10 . ooooooooo iiiiii D o   (invC 2000: Pre prefix, excess 17, max prefix 17, S(head) ~ 12)
    ws-flush at 524,296 visits; at cell level the counter is impure after epochs 1, 2 and 3 and pure after epoch 4
    (no halt). So CounterLemma2 (InvC 2000, two epochs) is false; so is any InvC'(C) two-epoch form.
    Same with ...iiiii D o i (327,688) and ...iiii D o i i (262,152). All-digit tops: worst 196,616 (o^11 i^6 + 2046).
69. **Real run (real4.py):** the new excess at the start of F (the final digit run) is far below the old
    (e.g. epoch 29: e_X -653, e_new -917) because of many eff-0 conversions in the active zone G (132 at e29); the walk
    over F's eff bits then rises (mostly ones) to -842 at I. Max new excess after Pre is -8 at every epoch 12..29,
    flush 8 visits. Depth is kept by conversions in G, not by zeros in F.
70. Attractors (attr2.py): random counters Pre.G.F.I (G <= -1, I in {I0,I1}, v in [-0.02, 0.04]) settle within 3
    epochs into regimes with flush 8, G <= -5, S(G) <= 0.096, |F| growing; v ends at 0.0234, 0.0069 (real) or -0.0938.

## 8 Dec (2): the deep middle is Cryptid-like (scripts conv/rec.py, settle.py, cplx.py, dstar.py, rs*.py; repo py/conv.py deep)
71. Value pins the top. Val = 122873 + d, d = 0.006865906495304691 (binary 0.00000001110000011111011011...) from
    epoch 19. After phase 1 the top digits hold 124920 + d: bits at weights -8..16 are fixed and contain 12 zeros, each
    a conversion. With >= 1 more conversion below, the top 25 tokens land at new excess <= -8. Pinning d needs C and
    Post outside Pre tiny, i.e. a deep middle (|C|,|Post| <= 4 S' of the middle).
72. Exact recursion (every epoch 12..33): L' = 2(c_H + z_R) + 4, L = final digit run length, z_R = conversions in the
    run, c_H = conversions between Pre and the run (from total excess 17). z_R ~ 0.42 L (d's digits are 57% ones),
    c_H ~ 0.17-0.22 L. With c_H = 0 the run shrinks ~0.84/epoch, so no invariant using only d's digits and a
    worst-case middle can close (the depth bound contracts by a constant factor).
73. The tape converges to a fixed infinite word (types AND bits): first 3,912 of 8,449 tokens at epoch 33 equal
    epoch 34's; from token ~200 on it is over {D, o} only (10 i's in 8,000), o-density 0.3465; factor counts
    52 / 435 / 1,705 for n = 6 / 10 / 14 (~2^(0.8 n)): positive entropy, not morphic.
74. c_H conversions are parities (b + m) mod 2 with m the automaton's carry count, ~2^2700 at the run start at
    epoch 30. A proof needs c_H >= ~L/10 every epoch: Cryptid/Antihydra-type. Heuristic halting odds negligible
    (a halt needs these parities to fail over ~L tokens, L >= 1,800 and growing 20%/epoch). Queued as
    g11x-deep-middle.patch. Thread stops here.
