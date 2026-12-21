# Family X twins: search for a closed set (5 December 2026, thread "Decode the family X epoch recursion")

Machines: 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE and 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.
Program (proved in lean/Visits.lean, patch familyX-epoch-recursion in merge-train/incoming): S_(k+1) = 0.V(S_k),
seven rules R1..R7 (see README of the reference machine). Halting needs a visit to start on one of
10, 111, 1101 (not followed by 100), 001111, 0011101. Simulator: holdouts/<ref>/py/vx.py.

## What was found
- Visit windows are a small stable set: 38 distinct 8-cell windows at visit arrivals, unchanged from round 48 to 120
  (102 of 12 cells from round 80; 16 and 20 cells still creep up slowly). `wins2.py K ROUNDS`.
- At every epoch start (round 4e) the tape is (00110)^m . F . T where F is a fixed front of ~28 words with at most
  four loose cells (token view: `001DDDDDDDDDo01ooooooooooo0o`, D=1100 o=0110 i=0010) and T is a pure word over
  {1100, 0110, 0010} ending in `...iii` and blank. Same F at rounds 60, 64, 100. `defects2.py R...`.
- The pure counter language {1100,0110,0010}* blank is closed under V and never meets a bad window (R1/R3 digits, R4
  doubler, V(blank)=0110 blank). But it is NOT the right body language during an epoch:
  - visits reach the body at two phases (cells c and c+1): periodic words reparse, e.g. `0110 0110` read one cell
    later is `1100 1100`; and `0 . 1100 = 0110 . 0` as strings, so an extra 0 ("defect") travels down the counter
    the same way the 00110 prefix is transparent;
  - so "front exact + body = pure counter, absorbed" (absrun.py) fails: the first round already sends ~4·10^6 visits
    into the body at the shifted phase.
- Visit arguments deeper than cell 40 (rounds 40..52, `argparse.py`): parsed greedily into tokens, most have exactly
  one loose piece `001` (3598 of ~4300), a few have up to 9 loose cells.
- Fuzz (`fuzz.py`): flipping one digit (0110 <-> 0010) in the back half of the tape and running 16-24 rounds: 0 halts
  in 400 trials; flipping digits in the front (cells ~50) halts 2 of 200. So the danger is only in the front gadget;
  the counter part looks robust.
- Plain window abstraction (state = first k cells, kwin.py) is not closed for k = 8, 10, 12 (reaches 00111111 etc.).

## Suggested next step
Write the body language with the travelling defect explicitly: words over {D,o,i} with at most one inserted `0`
(and the `001` end piece), check closure of V on it by the relational fixpoint (state of argument -> states of result,
as sketched in kwin.py but with a reverse-reading DFA so preimages are exact), and handle the front F by exact
symbolic simulation of four rounds with the body abstract. If that closes, the Lean proof is: Visits.lean rules +
an induction on visit length that arguments stay in the language.

## Second pass (5 December 2026, later): tokens + widgets, exact front, unbatched engines
Scripts in `scripts/` (Python) and `scripts/c/` (C). Run from a copy of `scripts/` with
`holdouts/<ref>/py` on the path for vxrec.

### Facts established
- **Exact front.** From epoch 7 (round 28) through epoch 10, every epoch starts (after the 00110 words) with the same
  90 cells F = 0011100 (1100)^8 0110 0 1 (0110)^11 0, then the counter. In token+widget form:
  `[001] D^9 o [010] D^11 . counter` (D=1100, o=0110, i=0010; widgets are 3-cell pieces).
- **Unbatched engines.** `vxu.py` (Python, 5M visits/s) and `c/wcat.c`, `c/sigcat.c` (C) run every visit with no
  batching; they agree with vx.py (tape and step count) and reach epoch 10 (914M visits, 8.5 min with sampling).
  The batched vx.py hides intermediate arguments, which is why the earlier learned languages kept "discovering" shapes.
- **Front words.** All visits that start in the front in epochs 7-8 use exactly 93 distinct front words
  (`ufronts.py`, saved in ufronts_7_9.pkl); none new in epoch 8.
- **Token + widget coordinates.** Parse tapes into D, o, i and the 3-cell widgets 110, 011, 001, 000, 010 (plus a
  single leading 0). Every one of the 84,567,391 visit arguments of epochs 7-8 (outside the 00110 prefix) has one of
  21 shapes (`c/sig_7_8.txt`): T, T[010]T, T[000]T, T[010], [110]T, blank, T[110]T, [010]T, [000]T, T[011]T, [001]T,
  T[001]T, zTzT[010]T, TzT[010]T, [010], [001]T[010]T, [011]T, zTzT, TzT, zT[011][000]T, T[011][000]T (T = token run,
  z = single 0). So during an epoch there is at most one widget in the counter plus the front's own widgets.
- **Hand-derived widget rules** (all follow from R1-R7, written U(S) = V(110 S) for token-aligned S):
  V(D S) = D V(V(S)); V(i S) = o V(S); V(o S) = i S; V(blank) = o blank;
  V(011 S) = 001 S; V(010 S) = 000 S; V(000 S) = 011 S;
  V(001 D S) = o 110 V(S); V(001 o S) = o U(S); V(001 i S) = o 000 S; V(001 blank) = o o;
  U(D S) = D U(V(S)); U(o S) = D V(U(S)); U(i S) = D 011 S; U(blank) = D i.
  So a widget hit by a carry cycles 010 -> 000 -> 011 -> 001 -> (moves one token deeper as 110) and a 110 widget
  rides down the doublers. Every visit window in these rules is one of R1-R7 (never a halting window), *provided two
  widgets are never adjacent* (110 110 D starts with 1101101, 001 110 D with 0011101: both halting windows).
- **Checker fix.** With the 00110 prefix inside the regular language, every top-level tape got the same automaton
  state (the prefix erases what follows), so the fixpoint merged all fronts and produced fake tapes. `fix2.py`
  (`run_top`) instead strips the prefix exactly in the round law (rule at the top: R1 -> 000 S, R2 -> 0011 S or S
  minus a 0, R3 -> V(S), R4/R7 -> 01100 ..., R6 -> 110 V(S)).

### Where it stops
With `fix2.run_top` from the epoch-7 tape and the language "tokens + separated widgets" (`gtest.py`), the fixpoint
still fails, always at the deep end of the counter: the language allows short counters, a widget reaching the end
(where blank = 000...) makes adjacent widget pairs like [010][01] or [000]1, and those then merge into the top state
as fake short tapes. With the 21 measured shapes as the language it fails because V of a short abstract counter puts
a widget at the end of the round-4e+1 top ([110]T[010]), a shape not seen in epochs 7-8.

### Next step (not done)
1. Model the deep end explicitly: what a widget becomes when it reaches the blank (V(001 blank) = o o,
   U(blank) = D i, V(010 blank) = 000 blank = blank!) and require the counter to end in the observed way.
2. Or skip automata and prove by hand in Lean: invariant "tape = prefix . front word (93 cases) . counter with at
   most one widget, widgets never adjacent", proved by induction on visit length using the rules above.

## Third pass (7 December 2026): exact front x abstract counter, and why it cannot close
- `split.py`: fixpoint whose arguments are pairs (exact front bits, abstract counter state). Front windows are exact,
  windows straddling the split use exact preimages of the counter automaton, the 00110 prefix is stripped exactly,
  and the split is re-anchored at each epoch start (front = the 90-cell F). Counter languages tried: 4/6/8-grams of
  tokens+widgets from complete data (`c/bgramcat.c`, `c/tgramcat.c`, whole-tape grams), generalised grams, and the
  regular "digits with at most one widget".
- Fake tapes from the prefix and from the front are gone (only 1 real->fake front transition remained, the epoch
  re-anchoring, now handled). Every remaining failure is the same: **a new widget leaves the front while the abstract
  counter still holds the previous widget** (e.g. front ...110 + counter i D [000] D gives [010] next to [000]); two
  widgets meeting produce a halting window (110 110 D -> 1101101, 001 110 D -> 0011101).
- Why: each round the front launches one widget, and in the real run that widget is swept to the end of the counter
  (and absorbed) before the next one comes: the round sends 2^h carries with h large (the level map). Whether the
  sweep finishes depends on how many carries reach each depth, which is a number, not a local pattern. So any
  closed set must carry level/count information; a regular language over tokens and widgets cannot (all counter
  values are allowed, including ones where the sweep stalls).
- Physical picture: each widget is a one-cell shift; its sweep shifts the whole counter by one cell, which is why the
  counter looks frozen in top-relative coordinates from epoch to epoch.
- Route if continued: a non-regular invariant using the level map (h(x) = log2 of carries reaching cell x per round),
  e.g. "every cell of the counter receives >= 4 carries per round" plus "a widget at cell x is swept past x after <= 3
  carries", proved by hand in Lean with Visits.lean.

## Fourth pass (7 December 2026): the epoch as an operator on the counter
- Split every epoch-start tape as (00110)^m . F . B with F the fixed 90 cells and B the counter (pure digits D/o/i at
  epoch starts in the real run, token-aligned right after F).
- **Exact epoch operator** (`opcheck.py`, 100 random counters, 0 mismatches):
  Phi^4((00110)^m F B) = (00110)^(m+1) F B' with
      B' = V^253952( U'( V^2047(B) ) ),   253952 = 2^18 - 2^13, 2047 = 2^11 - 1,
  where U'(X) = V(110 X) with its leading 1100 removed (the 110 widget launched by the front enters the counter and
  shifts it by one cell). The front's own computation is the same for every B (`ops.py`: the visits the front sends
  to the counter top have the same counts for all B: 1024,512,...,1 aligned, then the U pass, then 124928, then
  65536,...,2048 one cell later).
- Random pure counters behind F (400 cases, up to 150 digits, 1-3 epochs; `randpure.py`): never halt, front returns,
  counter stays pure.
- But the counter lemma is **false for arbitrary counters** (`ctrlemma.py`, `multiep.py`): about 5% of random
  counters with long runs of digits keep a widget after one epoch, and iterating then halts (e.g. o^29 i^28 halts in
  the second epoch, window 1000100010...). So the proof needs an invariant on the counter that the real run keeps
  (some lower bound on carries reaching every depth, i.e. on the level h(x)), proved preserved by B -> B'.
- **Candidate invariant (INV17)**, read off the real run at epochs 7-24 and never violated there: for the counter B
  (tokens D, o, i), let e(P) = #digits(P) - #D(P) for prefixes P. Then e(B) = 17 and e(P) <= 16 for every proper
  prefix. (So the level 18 - e(x) of every cell is >= 2 except the last token, where it is 1.)
- `invtest.py`: 600 random counters satisfying INV17 (17-97 tokens), 2-4 epochs of the exact operator: always pure,
  INV17 kept, no halt. Counters with excess 16 or 18 are mapped to excess 17 after one epoch.
- So the non-halting proof reduces to: (1) front lemma: for every pure B the four rounds act as B -> V^253952 U' V^2047 B
  (front computation independent of B); (2) counter lemma: INV17 is preserved and no bad window occurs; (3) base:
  the epoch-7 tape. Useful identities for (2): U'(D S) = U(V S) = D U'(V S); U'(o S) = D V^2(U'(S)); U'(i S) = 011 S;
  U'(blank) = i; and the widget cycle [011] -> [001] -> (D: o 110 + carry on | o: o D U'-walk | i: o 000) etc.

## Fifth pass (7 December 2026): the epoch lemma in Lean
- Split with the window-avoidance thread (window/NOTES.md in the machine folder): they do the wave lemma, this thread
  does Lean. Patch queued: merge-train/incoming/familyx-epoch-lemma.patch (branch claude/project-thread-qia3vk,
  rebased on main 0fb58ec6).
- lean/Epoch.lean: VisitN, batch lemmas (dbl, dig0, dig1), the evaluator `ev N1 N2 fuel n c k` on tapes c . T k,
  `ev_sound` for any `Chain N1 N2 T`. lean/EpochRun.lean: `epoch` (kernel `decide +kernel` run of the front with a
  symbolic counter), `base` (top visit 28), `base12` (top visit 48), `not_halts_of_inv`. lean/Counter.lean: InvStar,
  `CounterLemma`, `not_halts_of_counter_lemma`. All kernel only, both twins (twin: .E state, 12-step gadget).
- INV17 is NOT kept (partner's counterexample P o^19 i^5 D o o, confirmed with multiep.op): replaced by InvStar
  (P f I, prefixes of P f excess <= 1, e(P f) = 0, I in {iooiiiiiiiiiioiii, oooiiiiiiiiiioiii}).
- Prototype of the evaluator: /home/user/w/cl/symev.py (copy in scripts/ below).
- Later: lean/Pure.lean (inc, inc_sound, inc_shape, carry/incW, inc_append, pass, room_of_frac, **phase1**: the
  2047 visits for every Pre f I with fracOK: f unchanged, Pre[0] o->i, I gets exactly 2046), lean/CounterEv.lean
  (evEpoch, evEpoch_sound, CounterLemmaEv -> CounterLemma, evEpoch B12 = B13 by kernel), lean/Widget.lean (widget
  rules v011 v010 v000 v001D v001o v001i uD uo ui). All in the queued patch (amended, commit c9512499 locally).
- The 110 visit is U(i S) = D 011 S (Pre' starts with i), so phase 3 starts on 011 . enc(Pre[1:] f I').
  wavetrace.py: in the batched run at B12, aligned visits 512..1 reach f first, then the wave enters f on the
  shifted grid with one batched count ~6.5e7. Partner (window thread) is writing the widget-walk recursion; their
  hill climbing: junction clears within 366 top visits after the 110 visit (of 253,952).
- To resume the Lean work: the repo patch is merge-train/incoming/familyx-epoch-lemma.patch (apply on main 0fb58ec6).
- InvStar now includes S(Pre f) <= 9 (sDy dyadic, SBound). lean/Walk.lean: token-level walk vis/wstep/uvis
  (mutual, fuel), walk_sound, walk_B12 (kernel: epoch 12 -> 13). scripts/walk.py is the Python port (matches
  multiep.op). Remaining for CounterLemma: (A) flush within 253952 visits for all f (partner's value accounting,
  window/NOTES.md items 41-45: <= 4S + ~4200, I-crossing finite check), (B) output shape incl. S <= 9 again (W2,
  only measured; no paper proof yet).
- W2 study (scripts/w2.py, 300 random epochs via walk.py): S(Pre) = 7.2246 fixed; after an epoch the old f indices
  all have excess <= -2 (usually -5..-7), contributing 0.06-0.25 (max 1.25 for inputs with S >> 9); the tail (old I
  region + growth) contributes 1.000-1.285. So S_new ~ 8.25 by contraction, not monotonicity. Asked the window
  thread for a paper W2. Plan for W1 in Lean: induction along f on (widget state, carries owed) over vis/wstep/uvis,
  with carry lower bound carry*2^e >= n - Cap (conservation).
- Later: EpochN / not_halts_of_inv' / CounterLemmaK (invariant may return after several epochs; Inv** has transients, e.g. f = D^20 o^28, window NOTES items 49-51).
