# Higher level of the translated-counter holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (6 Dec 2026)

Lead item 6 of leads-50-20261206. Prior work: deepmind-neighbours/refresh-20261205/ (EPOCHS.md, coq-thread/).
Tools: tools/sim2.cpp (the coq-thread jump simulator plus: start from any configuration, exact restart dumps,
`G` = dump trail and right side at every counter jump), tools/groups.py, tools/shape.py, tools/fuzz2.py, tools/closefuzz.py.
Build: `g++ -O2 -o sim2 sim2.cpp`. Start from a restart: `./sim2 TM STEPS flags "<L0>" "<right runs>"`.

## 1. Every restart is the same configuration on the left
From macro step 13,213 on, every restart has exactly the left part

    L0 = 1^3 0 1^2 0 1^5 0 1^17 0^2 1^3 0 1^3 0 1^2 0 1^3 0 1^3 0 1  C>   (head in C)

= busycoq's `RecT (P 0 1^17) TLone [D2] D1 r` with P = 1^3 0 1^2 0 1^5: a 2-digit lone counter at its maximum, wall 17.
So the whole run is a map r -> r' on the tape to the right of L0 (restart dumps: restarts_6e9.txt).

## 2. What r looks like
At every restart r is a list over three pieces, in this order:
- marks `0^g 1^6` (any gap g),
- staircase ends `E = 0^6 1^12 0^2 1^4`,
- at the far right, the remains REM of the last main counter (its erased digits `0 1^6 0 1^6 ...` and a top part).
Most marks come in staircases `S_j = 0^(2*4^j-2) 1^6 ... 0^30 1^6 E` (busycoq's S3B of SG), preceded by a few
"head" gaps. groups.py prints r in this notation.

## 3. The dynamics: walkers
Everything between restarts is busycoq's own generic machinery (the 35 of 36 Gen hypotheses that hold here):
- a counter (lone, or TDig after a merge) counts through a gap, 2 zeros per increment (count_maxQ);
- it absorbs a mark it runs into (recT_absorb: one more digit);
- a lone counter at its maximum drops its top digit, leaving an S2T trail block `1^(k+2) 0 1 1 0` in its wall
  (s2_det / s2_phase); the coordinator's wall law (wall exactly 2^(2n+1) - 3n - 6 when it lands on 1 2^(n-1)) is
  busycoq's s2_phase constant;
- when the counter is gone, the A-sweep turns the trail blocks into marks on the right (sweep: S2T -> S3B) and
  arrives at P, where the run restarts at L0 (this replaces busycoq's `seed`, which needs blank tape).
So each cycle the walker leaves marks roughly where its overflows happened, and the next walker replays them.

## 4. The higher counter
- Pure part (r with no REM; run from L0 with blank right): the largest counter per cycle follows a ruler pattern
  6, 13, 6, 27, 6, 14, 6, 59, 6, 14, 6, 29, 6, 14, ... like a binary counter whose digits are staircases of heights
  about 6, 14, 29, 59, 120 (h -> 2h+2).
- It is not a clean binary counter: some carries leave an extra mark behind. These pile up at fixed scales
  (gaps ~4^14.50 and ~4^30.50; at 2.25e9 macro steps there are 6 and 6 of them) and every later walker must absorb them.
  This is why the ruler pattern breaks (coordinator's levels thread: 94, 61, 138 where ~30 was expected).
- Main epochs: the pure part grows until a walker reaches REM. It then merges with the old counter (a frozen counter F
  appears in the trail, busycoq's S1/S2/S3), the merged TDig counter absorbs the staircases still in front of it and
  counts to its maximum; overflow sweeps back to P with the trail turned into the new first marks.
  Epochs 7, 22, 52, 115, 238 (n -> 2n+8, 2n+8, 2n+11, 2n+8). The next one is not reached by 6e9 macro steps:
  at 2.25e9 r = `g5.17 g6.54 g13.39 g14.50x4 g14.49 g14.22 S13 g29.77 g30.50x6 S29 g61.28 g61.50 S61 g123.28 S122
  g219.28 S218 g238.94 REM` (g = gap, log base 4) and nothing changes up to 6e9.
- Consequence for a proof: there is no LevD-style formula. The epoch map depends on how far the pure part has got
  when it reaches REM, and the pure part carries growing debris. An exact level recursion (busycoq TM1 style) would
  have to describe the debris, which grows without a fixed pattern.

## 5. A grammar invariant instead
At every counter jump of the real run to 3e8 macro steps (shapes3e8.txt, 6,900 jumps) the tape is

    P T* (F T*)?  [counter: lone, TDig D1 or TDig D2 top]  (0^g 1^6 | E)* (0^g REM)?

with T = S2T trail block, F = one frozen counter (only while the right side is blank, i.e. during a merge).
No numbers are needed except: the first gap after a restart is at least 40.
Evidence that this is closed and safe:
- fuzz2.py: 600 random right sides `0^g0 1^6 (0^g 1^6)*`, g0 >= 40, other gaps any value 0..10^6 including odd: no halt
  in 3M macro steps each. (With g0 < 40 the startup at L0 halts, e.g. g0 = 16.)
- closefuzz.py: 40 random right sides with E pieces too (first gap 40..3000, up to 12 more pieces, gaps 0..10^8),
  1M macro steps each: no halt, and every counter jump stayed inside the grammar (40 of 40).
A Coq proof along these lines would be a closed-set argument over this grammar. Transition lemmas it needs:
1. walker steps for any valid digits (increment, absorb, drop top digit): in busycoq Gen already (iinc_exists,
   iinc_sound, recT_absorb, s2_det) - generic, reusable as is (HoldCount.v already checks count_maxQ with D1 tops);
2. absorb at both parities of the gap and through E (new local rules, es'-provable);
3. sweep + restart at P for any trail and any r (new: replaces `seed`; sweep itself is generic);
4. startup from L0 when the first mark is >= 40 away (finite case analysis on where the first mark is met);
5. the merge with REM for any lone-counter state when it arrives (the one hard piece: TM1's S1/S2/S3 handle it
   only for its fixed shapes);
6. TDig counter overflow: top3 / OVT / era1 (generic) then the sweep of item 3.
Item 5 is the gap. If merges can be shown to always reduce to the shapes TM1's S3 lemmas cover, the rest is generic.

## 6. Merge proof in Coq (thread "merge proof", Dec 7)
Files in coq/: build in busycoq verify/ (commit 69c20cb): python3 mkTCGenH.py (makes TCGenH.v from TCGen.v), then
`coqc -Q . BusyCoq -Q ./BigInt BigInt` on Compat820.v, TCGenH.v (~9 min), HoldRules.v, HoldMerge.v, HoldMerge2.v.
All theorems print "Closed under the global context".
- HoldMerge.merge_half / merge_half_m1: any walker (l0 tp ws d0) meets remains D (count3 D = 0, Zl D1 or 1^7 tail)
  and ends frozen: lstack (d0 :: rev ws) (base tp l0) <* [0;0] <* [0;1;1;1] <{{A}} [0;0;0] *> S3B (ks ++ [k]) ...
  with k >= 12 (nearest mark).
- HoldMerge2: re-pairing. A lone walker's tokens 3 :: toks (ws ++ [d0]) read as TDig t, digits REP, plus one last
  token b_n. If b_n = 2 (d0 = D0 or D2) the frozen tape is exactly busycoq's rs_open input. restart_tp (restart for
  any top) + lone_repair give frozen_restart: if REP = W' ++ [Dm] the walker resumes as
  RecT (l0 <* 1^9) (TDig t) (W' ++ [D2]) D2. merge_lone composes this with merge_half (whole merge, Qed).
- Real merges (frozen walkers F56/F116/F248/F488 from sim2 G output; D3 token is (4,3) spatially):
  F56 (7->22): lone d0 = D3 (b_n = 3). F116 (22->52): lone d0 = D2, REP = TDig D2 + 27 digits ending Dm: frozen_restart
  applies (Example f116). F248 (52->115): lone d0 = D1, b_n = 3, REP has a D3. F488 (115->238): d0 = D3, b_n = 3.
- b_n = 3: the frozen walker reaches lstack (rev REP) (base (TDig t) l0) {{A}}> 0^12 1^7 r (one zero more than the
  b_n = 2 case's 0^11 1^7 after low9). Not proved yet: needs the bottom rules for 8 free zeros instead of 7, and RP
  carries for REP with a D3.
- Still open for the first half: remains with a D3 digit (22-digit epoch, m^19 0 3) and the Zl D3 tail (7-digit epoch).
Tools: tools/p9.py, p9b.py, bq.py, f248.py (simulate from the frozen or post-low9 states, find the first clean RecT).
- Later: restart3_tp / frozen_restart3 (Qed): b_n = 3 and REP = W' ++ [Dm] -> RecT (l0 <* 1^9) (TDig t) (W' ++ [D3]) D0
  (new local rule rs3, es'-proved). Both frozen_restart lemmas match simulation (tools/f248.py run on small walkers).
- The three real b_n = 3 walkers all carry a D3 near the bottom, so their re-pairing ends in an invalid (x,4) pair.
  Simulation (tools/d3case.py) for lone d0 = D3, re-pair t :: W ++ [(x,4)] + token 3:
    x = 2: resumes as RecT (TDig t) (W ++ [D2]) D0;   x = 3: RecT (TDig t) (W with last digit sc'd ++ [D0]) D0.
  Not proved yet (needs the rule chain for the dangling 4-token). frozen_walkers.json has the four real token lists.
- Queued: merge-train/incoming/translated-counter-merge.patch (busycoq/merge/ in the holdout folder; check_merge.sh
  passes from a clean TCGenH build in about 5 min on top of ES_v3).
- D3-bottom case, what is known (lone d0 = D3, ws last digit (a, x)): rs3 still applies (the 4-token of D3 stays as
  l <* [1;1;1;1;0]), giving lstack (rev ws) (base TLone l0) <* [1;1;1;1;0] {{A}}> 0^12 1^7 r. The next erase takes
  the tokens x, 4 together (for x = 2 the right becomes 0^6 1^3 then the remaining zeros), then the usual erase / turn
  at the lone top / copy back; after the copy the left ends with token a and the right starts 0^3 1^6 0^8 1^7.
  End result (tools/d3case.py, 14 random walkers each): x = 2 -> RecT (TDig t) (W ++ [D2]) D0, x = 3 -> RecT (TDig t)
  (W with last digit sc'd ++ [D0]) D0, where t :: W is the re-pairing of 3 :: toks ws minus its last token.
  Next: find each intermediate as an es'-provable local rule (try l <* [1;1;1;1;0] <* [1;1;0] {{A}}> [0;0;0;0] *> r
  -->* l {{A}}> [0;0;0;0;0;0;1;1;1;0;0;0] *> r first), then chain with erasesH / turnBH / rcopy_tp as in restart_tp.
- tools/zone.py WS D0 STEPS prints the bottom zone each time the head enters (C, after a copy pass) or leaves it
  (A, to erase): these entry/exit pairs are the local rules still to state and prove for the D3-bottom case.
  Example m2m0 3: final RecT at step 821 = TDig D2, digits 1 0 2 2, low digit D0 (the x = 2 rule).
- (later, Dec 7 ~09:30 UTC) Proved by es' (coq/E4Rules.v): e24 / e34, the erase of the last ws digit's x-token
  together with the dangling 4-token: l <* [1^x;0] <* [1;1;1;1;0] {{A}}> 0000 *> r -->*
  l {{A}}> [0;0;0;0;(0 if x=3);1;1;1;0;0;1;1;1] *> r. NB: in `l <* A <* B`, B is nearest the head.
- tools/disc.py: chain(t, V, r) iterates from a copy-end state `decstack V (L<*TB t) {{C}}> [1;1] *> r` to the next
  erase-start `lstack (rev V') (base t' L') {{A}}> [0;0;0;0] *> r'` (the generic erases/turnB/rcopy round then
  gives copy-end (t', V', r')), until a RecT. Every step of the D3 case stays in these forms; tops flip between
  lone and TDig (re-pairing) along the way. Example: chain('2','10',[0,1,1,1,0,0,1,1,1]+[0]*8+[1]*7) (x = 3) ends
  RecT T2 '110' d0 0 after 3 rounds. Plan: emit each local step as an es' lemma on a token-form tail
  (X <* TAIL_IN {{C}}> RIN *> r -->* X <* TAIL_OUT {{A}}> ROUT *> r, tail long enough to cover minh), and prove the
  chain with lstack_tok/tokside equalities (any even list of 2/3 tokens re-pairs to valid digits).
- (Dec 7, later) coq/HoldMerge3.v (Module H7846c), all Qed, closed: the x = 3 pending-carry case is proved.
  round_tok / round_tok1 do one generic sweep round on a token list; 18 es' local lemmas pc3_{m,0,1,2}_i do the bottom
  steps; pc3_chain_{m,0,1,2} chain them (5/4/5/4 rounds); pc_entry takes the frozen walker to the first erase;
  pc_walker composes it all: for tb e = 3, e <> D3, t23 (toks ws ++ [ta f]),
    frozen lone walker (D3 :: rev (ws ++ [f; e])) -->* tokside ((3 :: toks ws ++ [ta f]) ++ tl) (l0 <* 111^k <* [0])
    <* [1;0] {{C}}> R   with (k, tl) fixed by (tb f, ta e). Covers F56 and F488 (both x = 3).
  Still open: x = 2 (rule e24 exists), the F248 case (D3 second-to-last, d0 = D1), non-Dm re-paired endings in the
  non-carry case, the first-half D3 remains, and turning the token-form end into RecT (lstack_tok').
- (Dec 7, later still) coq/HoldMerge4.v (Module H7846d), all Qed, closed: F248 case. f248_walker: frozen lone walker
  with ws = W ++ [Dm; D3], d0 = D1, W <> [], t23 (toks W) -->* tokside ((3 :: toks W) ++ [2;3;3;3;3;2;2])
  (l0 <* 111^4 <* [0]) <* [1;0] {{C}}> R. Round 1 = local rule fa (es') + erasesH + turnBH + busycoq rpass with
  RP derivation rp_f248 (RP_trig: Dm, D3 -> D0, Dm, tx = 111); then 2 token rounds + 3 es' rules (tools/gen5.py).
  tok_RecT / tok_RecT3 turn token-form ends into RecT; f248_RecT and pc_RecT state all three endings as RecT
  (pc's d = D2 tail contains a D3 digit: ws' = V ++ [D3; D0], d0 = D0). Examples f248_fits, f56_fits, f488_fits
  check the real token lists. So all four real frozen walkers are covered in the second half.
  Patch: merge-train/incoming/translated-counter-merge-carry.patch (HoldMerge3/4 + check_merge.sh + README + recent.d).
  Still open: first half with D3 remains (22->52 epoch) / Zl D3 tail; general non-Dm re-paired endings (not needed).
- (Dec 8) coq/HoldMerge5.v (Module H7846e), all closed: first half with D3 remains. merge_half_rp (copy by any RP;
  22->52 remains decoded from restarts_6e9.txt line 3 = Dm^19 0 3 + Zl D1, rp_rem22 -> Dm^19 1 m), merge_half_z3t
  (Zl D3 tail via busycoq s1_z3t; 7->22 remains = Dm^5 1 + Zl D3). Composites, end to end: merge7 (F56),
  merge_lone22 (F116), merge_f248 (F248, inv_rem52), merge_pc (F488, inv_rem115), merge_pc_m1 (1^7 tail).
  All four real merges proved (conditional on the k2 gap equation, as busycoq's merge lemmas are).
  What remains for a full decider: merges of every later epoch (item 5 of section 5), i.e. a general closed-set argument.

## 7. General merge argument (started Dec 8)
Goal: section 5 item 5 for every epoch, i.e. (a) any frozen lone walker resumes as a RecT counter, (b) every epoch's
remains have a shape the first half covers.
Findings so far (tools in /home/user/w, copied to tools/: rounds.py, lrec.py, incf.py, gfuzz2.py, rstat.py, bstates.py):
- Fuzz of frozen lone walkers with random Inv-valid digits (ws up to 12 digits, D3 allowed, d0 in 0123): every one
  reaches a clean TDig RecT (only exception: ws = m, d0 = m, which halts; d0 = Dm walkers are not RecT states anyway).
- The change is NOT bounded at the bottom: a D3 inside ws travels up one digit per round (e.g. 022232/0: rounds
  L0223m1, L023mm.., L03mmm), 2 to 7 rounds observed. So the second half must be an induction over rounds.
- Each round is busycoq's pass on the lone (or re-paired) view: erase to the top, turn, copy back with RP (fires and
  triggers on D3s are RP's job, generic and proved: erasesH, turnBH, rpass, rp_exists). Only the steps at the bottom
  between rounds are machine-specific.
- The bottom context at round starts looks finite: distinct 26-cell right sides at round starts saturate at 83 over
  2,000 random walkers (growth 56, 71, 77, 78, 80, 80, 82, 83, 83, 83).
Plan: (1) extract the bottom automaton: states = (right side, last few tokens, view parity), transitions = local es'
rules between rounds; check closure on fuzz; (2) generate the local lemmas (as gen3coq/gen5) and prove a round lemma
with RP for a generic prefix whose last digits are concrete; (3) induction on rounds with a measure (the D3 moves up);
(4) then (b): characterise each epoch's remains (they come from the merged TDig counter's overflow) and show the
first half applies (merge_half / merge_half_rp / merge_half_z3t cover the observed shapes).
- (Dec 8, later) auto.py: how far right the frozen restart reaches (head position; R starts at cell 9, and the first
  half only guarantees R begins with k - 6 >= 6 zeros). For 994 of 1,000 random walkers the head stays at <= 9 (R
  untouched, as in all four real merges). But a D2 run before a D3 pushes it right linearly: walker 0 2^j 3 / d0 = 0
  reaches cell 9, 9, 13, 13, 17, 21, 25, 25, 29, 29, 33, 37, 41, 45, 45, 49 for j = 0..15 (about 2.7 j + 9).
  So a general second half needs the nearest mark at least ~3 * (length of the D2 run before a D3) + 12 cells away,
  i.e. a lower bound on k from KS in merge_half, or an argument that such walkers never meet the remains.
  Idea to test next: the frozen walker keeps counting into the zeros of R (2 zeros per increment, like count_maxQ),
  so after a local entry the restart may be a few busycoq increments (incf_sound, generic) plus a local exit.
  Tested: no lone RecT state with zeros on its right occurs during the frozen restart (lrec.py on 4 walkers), so it
  is not plain busycoq counting; the round-by-round automaton (RP pass + local bottom rules) stays the plan.
- auto.py events(toks): F (frozen) -> E (round starts: head back at the bottom, state A, 0000 ahead, after visiting
  the wall end) -> ... -> R. Lone view at round starts, plus 0-2 junk tokens at the bottom (a partial digit, or 4/9/10).
  rpcheck-style test (800 walkers, 1,880 rounds): modelling a round as busycoq rpf on the lone view of the round start
  (junk stripped) predicts the next round start except for its last 0-2 tokens in 1,839 rounds (depth 0: 648,
  1: 939, 2: 252); the 41 others are rounds where the D3 fires on a D1 or Dm (trigger, nested pass) or the next event
  is the final R in TDig view. Rounds per walker: 1-5. So: round = erase + turn + RP pass (generic) + local bottom.
- automaton.py (key = last 2 digits of the RP-pass output + junk tokens + right side at the round start; value = next
  event's bottom tail and right side): deterministic for 1,000 walkers (456 keys, 0 conflicts) but the key set does
  not saturate (353 / 578 / 857 keys for 500 / 2,000 / 6,000 walkers, a few conflicts at 6,000) and 7-15% of walkers
  have a round the 2-digit cut does not fit. Cause: the right side grows with D2 runs (it stores how far the carry
  has climbed), so the bottom dynamics is not finite-state. A general second half needs parametric local lemmas
  (right side patterns indexed by a run length, proved by induction) on top of the RP rounds, not a finite table.
