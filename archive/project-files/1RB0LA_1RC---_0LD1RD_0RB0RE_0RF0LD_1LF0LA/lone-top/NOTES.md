# Lone-top counter invariant for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA (thread "Prove the lone-top counter sibling", 6 Dec 2026)

## Finding 1: the run does not depend on the gap lengths (simulation)
- js.py = jumpsim.py of the sibling folder (busycoq count_maxQ jumps) made importable; sim.py = one macro step, crit() = C>1 0 1.
- randexp.py SNAP LO HI MACROS TRIALS SEED: at macro SNAP (28402 = right after an absorb) replace every gap (0-run >= 7) of the
  stack right of the head by a random length in [LO,HI] and run. Results: [7,40] 40 trials, [7,3000] 20 trials, [7,1e6] 10 trials x 3e6
  macros (6 restarts each): never C>1 0 1. With gaps drawn from [2,12]: 7 of 40 trials reach C>1 0 1 (a halt).
- randL.py: same for the 1-runs on the left (wall, trail blocks) at random lengths >= 9: 16 trials, no near miss.
- gapexp.py: at 28402 the first gap g = 1..6000: only g = 4, 6 go wrong (follow.py 28402 4 3e6 reaches C>1 0 1).
=> conjecture: the machine never halts on ANY packet stack whose gaps are all >= 7. So an invariant need not track the
   irregular gaps (2^15+736 ...) at all; this suggests a regular invariant.

## Finding 2: walls are multiples of 3 at the restart; the first gap of a packet = wall - 4 (A erases the wall leftwards).

## FAR attempt (far/my.cpp, busycoq FAR closure farclosure.h, mirrored: original right side exact, left side by a DFA)
DFA = "or" tokenizer (ones before each 0, exact below CAP, above CAP kept mod MODR) x (window of last K tokens) x grammar S
(blank, early prefix 3 3, trail blocks big 2, wall, 0, base, digit area). Exact DFA runs clean (sanity).
Progress: CAP 8 fails at 1271 events (walls must be >= 11 at collapse); CAP 64 MODR 3 K 12 reaches 10.7M events, still a halt.

## Finding 3: the counter's digits do not matter either (simulation)
randD.py 28402 3e5 TRIALS SEED ALLOW3: at macro 28402 replace the 8-digit counter by a random word over {m,0,1,2}
(15 trials) or {m,0,1,2,3} including invalid D3 pairs like 33 (10 trials) and run 3e5 macros (2 to 4 restarts):
never C>1 0 1. So the busycoq scan rule (Inv) is not needed for safety; the counter self-corrects.
=> the left-side automaton can let the digit area be any sequence of small tokens.

## FAR progress (6 Dec, ~10:00 UTC)
far/my.cpp current DFA (args: K CAP maxEvents J MODR BIGT; env K2, SMALLW):
- "or" tokens, CAP 64, above 64 kept mod 3; window of last K tokens; grammar S remembers the last wall token exactly
  (or mod 3 if >= 64), whether the wall came right after a trail block ("post"), small trail blocks (>= 9) allowed;
  base token 3 or 4; digit area = parity + last token. post && wall < SMALLW => folded digits must be Dm (2,3).
- In the first-epoch region (blank prefix, or a non-post wall < 64) the window is K2 instead of K (keeps that phase exact).
- K=8 K2=24 SMALLW=12: 60M events, no spurious halt and no junk state. Full run to 140M events started.
Diagnostics: farclosure.h logs events with both premises (FARLOG), anc.cpp gives the ancestry of the failure,
realdfa.py + `REAL=` mode give the DFA states of the real run, front.py lists the first over-approximating events.

## 2026-12-06: early-region blowup fixed
- K2=24 window version (far/my_k2window.cpp): no spurious halts but 1.2M real early states (whole counter kept in the window while S=BL).
- Fix (far/my.cpp): fold the oldest token as soon as the window exceeds K and the folded grammar state is
  neither early nor JUNK; keep the K2 window only while folding would land in an early state.
  Real states (3e8 steps): 35,554 pairs, 10,399 DFA states, no junk.

## 2026-12-06 (later): window parameters, compact closure
far/my.cpp now has env switches (defaults reproduce nothing useful; set all explicitly):
K2 (early window), SMALLW/DMN (post-descent small-wall Dm rule; FALSE in reality for long counters, use SMALLW=0),
TRMIN (min trail block size; real cascade has B=8 and B=2, use 2), EP=1 (post small walls windowed),
K3 (window for post small-wall digits), WX (post walls >= WX collapsed mod 3), K4 (window for first-epoch digits,
non-post big wall), ZR (forbid digits after a 0 token; never triggered).
far/farclosure2.h: same closure, ~50 bytes/event instead of ~75 (packed uint64 events, open addressing). Verified
identical event counts on a halting config.
Results (`./my2 6 64 N 1 3 64`):
- K3=12 WX=64 K4=0: no halt to 60M, DFA 2.39M (21 wall classes x 180k).
- K3=12 WX=12 K4=0: spurious halt at 24.1M; chain goes through first-epoch DIG wl=66 post=0 with K=6.
- K3=12 WX=12 K4=12: DFA saturates at ~1.1M (5 x 203k post-DIG windows) but spurious halt at 165M events (8.1 GB).
- K3=8 or WX<=8 (with K4=12): spurious halts at 1.4M-6.6M events.
Conclusion so far: windows of 12 counter tokens are needed and still not enough; even a closure at this size
(1.1M states, >165M events) would be very heavy to check in Coq (upstream Spaghetti: 43k states, 1.9M events).

## 2026-12-06: busycoq's translated-counter theory transfers almost entirely
(ALREADY KNOWN: holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/TCNeighbour.v records 35/36 for both siblings.
 New here: exact exhaust forms. Ours needs 8 blank cells (Coq: coq/TC_Ours.v exhaust_ours, axiom-free);
 item 6 needs 9 blank cells and leaves 1^12 0 0 1^4. #428 needs 7.)
gen/chk.py checks the local rules (hypotheses of `Section Gen` in busycoq BB6 verify/PR_TranslatedCounter.v, which
proves #428 1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA and #513) on any machine by finite simulation.
With SA = A, all of decode1, erase1, low1, turn1/2, lowexit1, fast, low3, exit3_0/2, trig_m/1, exitT, fire2,
fire3_m/1, turnL, detach, top3, era1, mark, absorb, opening, rs_open, low9, trig_mg/1g, e2_0, e2_2, e3_0
hold for this machine AND for 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (item 6).
The only local rule that differs is `exhaust` (end of the lone counter, S2):
  #428:  ... -> l <* [1;1;0] {{A}}> 0^10 1^12 0 1^3 r         (EXR = 1^12 ++ EXT1, EXT1 = [0;1;1;1])
  ours:  ... -> l <* [1;1;0] {{A}}> 0^10 1^9 0 1^7 r          (does NOT fit EXR = 1^12 ++ _)
  item 6: ... -> l <* [1;1;0] {{A}}> 0^10 1^12 0 0 1^4 r      (fits, EXT1 = [0;0;1;1;1;1])
So RP / incf / climb / S1 / S2 theory carries over; what is new for this machine is everything after `exhaust`
(the restart: lone counter over the gap stack, descents leaving trail blocks).

## 2026-12-06: what is left is the same level invariant as item 6
epochsim (item 6 folder, run on this TM, gen/epochsim_n_3e8.txt, 3e8 macros): round peaks (largest digit count
per round) = 2, 7, 15, 7, 31, 7, 16, 7, 67, 7, 16, 7, 33, 7, 16, 7, 136, 7, 16, 7, 34, 7, 16, 7, 67, 7, 16, 7, 34, 7, 16, 7, (87 cut)
-> a ruler pattern; every round: rebuild with 2-3 digits, climb (absorb markers), peak, descend one digit at a time
(wall 2^(2n+1)-3n-6 on landing at the full lone counter), each descent leaving a trail block.
Coq status: TCTheory.v (busycoq Gen) compiles; TC_Ours.v proves all 31 shared rules + exhaust_ours (8 blanks,
leaves 1^9 0 1^7) for this TM, axiom-free. busycoq's S2/s2end/exhaust chain (Gen lines ~1910-1940) must be redone
with 0^8 and the new tail; the climb/descent/sweep/restart invariant over the ruler of rounds is the open part,
exactly the "level invariant" item 6 asks for. So item 7 is not a cheaper sub-problem of item 6: it needs the
same round-level invariant (with the lone top only).

## 2026-12-06 evening: restart grammar (inv/rtest.py, inv/ftest.py, inv/trace.py)
Restart = the counter goes from 2 to 3 digits (jumpsim RecT). At every restart the LEFT side is identical (blank
left half + the fresh 3-digit counter) and the right side is
   SEED W,  SEED = 0^6 1^6 0^6 T,  T = 1^9 0 1^7,  W in ( (0^g 1^6)+ 0^6 T )*  with every g >= 7.
rtest.py: replace W by a random member (gaps 7..12, 7..5000, 7..40 with 1-6 packets, some up to 1e9): 116 random
stacks, every completed round returns to a restart of the same form (L identical), never C>1 0 1.
During the climb the left side is just 0inf 1^w (the wall) and the lone counter: RecT (0inf <* 1^w) TLone ws d0 r.
ftest.py: random climb configs (wall 9..1e6, random valid counter n=2..16, gap 0..1e6, random stack): 40+40 trials,
no halt / no C>1 0 1; the only grammar misses come from tapes the generator builds that the run cannot produce
(a tail right after a gap with no marker, n = 2).
=> the invariant can ignore exact gap sizes, wall size and counter digits: a "parametric regular" invariant
   (phases with free parameters), unlike #428's exact level arithmetic.

## 2026-12-06 late: event catalogue, part 1 (inv/ev.py, inv/realw.py)
Value of a counter = sum d_i 4^i over (ws ++ [d0]), digits m=-1,0,1,2,3 (redundant base 4).
- Even gap, `0 0`: exactly busycoq's IInc (value +1, ws/d0 as IInc, g = tx ++ 1^3 goes into the wall). 300/300 checks,
  sentinel tail untouched.
- Odd gap before a marker, NEW: `RecT l0 TLone ws d0 (0 1^6 0^4 r) -->* RecT l0' TLone ws' d0' (1^6 r)` with
  value(ws',d0') = value(ws,d0) - 2 and ws' still ok_scan. 453/600 random counters, all four d0 values
  (d0=1 -> m, d0=2 -> 0 same ws; d0=3 -> 1; d0=0 -> 2 with a borrow into ws, e.g. 2mm,0 -> 122,2).
  So the machine has a BORROW (decrement) pass that busycoq's Gen section does not have; it needs its own generic
  lemma, the mirror of RP. After it, recT_absorb applies to the moved marker.
  Exceptions (147/600): mostly counters whose top digit is m (borrow runs off the top) and tiny counters (n<=2);
  next step: check whether those counters are reachable (busycoq's Q/U shapes) or need their own rule.
- Real runs DO have odd gaps (realw.py, restarts 1..9: first gaps of packets like 1580337171, 435583329,
  7777676913827809875), so the odd rule is needed. Real gaps reach ~1e40 by restart 7.
Still to catalogue: tail T (0^6 1^9 0 1^7) at both parities, blank end, exhaust near markers, restart seed run.

## 2026-12-06 late: the odd-gap event at tape level (inv/tr2.py, inv/find.py, inv/realodd.py)
- Real runs (realodd.py, 3e6 macro steps): the odd case C> 0 1^6 is reached with low digit 0, 2 and 3 and top digits 1/2
  (never top m), so the 147 random exceptions (mostly top digit m) look unreachable.
- tr2.py trace (counter 2,2,1, r = 0 1^6 0^12): the event is a series of ordinary translated-counter passes
  (leftward erase1 sweeps `A[0] 0^4`, turn at the base, rightward decode), i.e. busycoq's RP machinery;
  only the right-end trigger is new. find.py: from `dec d {{C}}> 0 1^6 0^k` (k = 4..12, any tail) the head
  leaves dec d to the left in state A, independent of k and of what follows:
     d=m: l <* dec Dm {{C}}> 0 1^6 0^4 r  -->*  l <{{A}} 0 0 1^3 0   1^12 r      (97 steps)
     d=0: l <* dec D0 ...                 -->*  l <{{A}} 0 0 1^3 0 0 1^10 r      (86)
     d=1: l <* dec D1 ...                 -->*  l <{{A}} 0 0 1^3 0 0 1^12 r      (98)
     d=2: l <* dec D2 ...                 -->*  l <{{A}} 0 0 1^3 0 0 0 1^10 r    (87)
     d=3: l <* dec D3 ...                 -->*  l <{{A}} 0 0 1^3 0 0 0 1^12 r    (99)
  These five "odd triggers" are the new local rules; next: show the following left pass is an RP pass
  (era1/erase1/turn rules already proved) ending in RecT with value -2 and the marker moved 4 cells right.
- find2.py: after the odd trigger the head (state A) zeroes the near half `1^a 0` of the next digit d1
  (Rl d1 = 1^a 0 1^b 0 near-first), for every (d1,d0), and stops at `l <* 1^b 0 {{A}}> 0^4 ...` with
  right side 0^(5 or 6) 1^3 0 [0|00|000] 1^(10|12) (d0 as in the trigger table). So the borrow pass enters the
  ordinary erase sweep in the MIDDLE of digit d1 (half-erased), which busycoq's RP does not do: this is the
  new generic lemma needed (a borrow-pass relation, analogous to RP, with its own right-end exit rules).
- Digit-level effect of the borrow event (ev.py with ALL=1; borrow0.txt = 413 distinct d0=0 cases, plus 859 d0=1,2,3):
     d0 in {1,2,3}: d0 -> d0-2, ws only "normalised" (every 3 fired into the digit above, exactly RP's
                    fire/trig cascade with no increment); no other change in any of 859 cases.
     d0 = 0:        d0 -> 2, low digit of ws -1 (0 -> m, 2 -> 1; only 0/2 occurred there), then the same
                    3-normalisation (e.g. 032 -> 1m1, m30 -> 0mm, 13m0 -> 2mmm).
  So the borrow pass = an RP-type rightward pass (busycoq's rpass/RP can likely be reused as is) preceded by a
  new left part (odd trigger, half-erase of d1, erases, turn) and followed by new right-end exits that deal with
  the 1^10 / 1^12 left by the trigger and restore 1^6 four cells further right.

## 2026-12-06 night: borrow event in Coq (coq/TC_Borrow.v, coq/BorrowPass.v)
Build: in busycoq verify/ with TCTheory.vo and TC_Ours.vo: coqc TC_Borrow.v (3 s), coqc BorrowPass.v (needs TC_Borrow.vo; file
name in verify/ must match the module name used by the Require, i.e. copy coq/BorrowPass.v there).
- TC_Borrow.v: 32 local rules, all by `rule` (generated by inv/gen_coq.py from simulation, inv/gen_exits.py):
    otrig_d (d=0..3):  l <* Rl d <* [1;0] {{C}}> 0 1^6 0^4 r  -->*  l {{A}}> 0^4 Zb_d r
       Zb0 = 111 00 1^10, Zb1 = 0 111 000 1^10, Zb2 = 0 111 00 1^10, Zb3 = 00 111 000 1^10
    ex_Z_e (Z in Zb0..3, Zc1..3; e in m,0,1,2): l <* dec e {{C}}> 11 Z r --> either a finished RecT-like
       `l <* P {{C}}> 1^6 r` or a new left pass `l <* [1] {{A}}> 0 Er x Z' r`.
       Zc1 = 1110 1^10, Zc2 = 1^13, Zc3 = 111000 1^10.
- BorrowPass.v (uses busycoq's erases/turnB/back/rpass/dec_inputB from TCTheory with our proved rules):
    passZ: a full RP pass with arbitrary junk Z on the right.
    borrow0  (d0=0, low digit e of the normalised ws in {0,2}): one pass,
       RecT l0 tp ws D0 (0 1^6 0^4 r) -->* RecT (l0 <* 111 <* tx) tp' (rev rout ++ [pz e]) D2 (1^6 r)
    borrow12 (d0=1,2): two passes (second like busycoq's recT_trans), d0 -> m / 0, ws normalised twice.
  Both Qed, no axioms beyond busycoq's.
- Parity: d0=0 needs e even and d0=3 the exit table only closes for e odd (m,1). Real runs (inv/realodd_long.*,
  5e7 macro steps) have odd events (n,low ws,d0) = (3,2,0)x16, (7,0,3)x8, (15,2,3), (16,2,2), (34,0,3), (33,0,1), (67,0,3):
  d0=0 always with e even (good) but d0=3 comes with EVEN e, the case the table does not close.
- d0=3 with e even: the exit produces a non-standard digit. Generalised encoding found (inv/wdig.py):
    digit (n,f): Rl = 1^n 0 1^f 0, Er = 0^(f+1) 111 0^(n-2) 111, bt = 11 0^(f-2) 111 0^(n-2), value 2(f-2)-(n-2)
    (busycoq's five digits are (3,2)=m,(2,2)=0,(3,3)=1,(2,3)=2,(3,4)=3). The d0=3 exit leaves W = (4,3) or (4,4)
    (same value as e); erase works for W unchanged, but decoding bt W in the next right pass triggers a carry-like
    left move (like RP_trig for D3). Next: extend RP with W constructors (copy busycoq's rpass proof) so the
    d0=3 borrow + absorb + fast + low1 chain closes.
- inv/alpha.py (real run, 3e6 macro steps, decode the erased counter at every turn at the base with the generalised
  Er(n,f)): pass inputs include (4,2) x9, (4,3) x6, (4,4) x2, (5,4) x6 and (2,4) x2244 besides the five standard
  digits (some (2,4)/(8,2)/(25,2) hits may be misparses in other phases). So busycoq's 5-digit RP does NOT close for
  this machine: the counter really uses a larger digit alphabet (same value function 2(f-2)-(n-2)).
- inv/wdig2.py: decoding bt(4,3) after any prev digit makes a trig-like left turn: prev kept, (4,3) -> 0, pass restarts
  (like RP_trig). bt(4,4): prev m/1 -> prev+1 and (4,4) -> (4,2); prev 0/2 -> decoded in place (non-standard dec).
=> Next step: a generalised digit theory (digits (n,f), n,f >= 2) with pass rules uniform in n,f, replacing busycoq's
   RP for this machine. This is a larger job than reusing busycoq.

## 2026-12-06 night: generalised digits (inv/gen1.py, inv/alpha2.py, inv/gtest.py)
- Generalised digit (n,f), n,f >= 2: Rl = 1^n 0 1^f 0, Er = 0^(f+1) 111 0^(n-2) 111, bt = 11 0^(f-2) 111 0^(n-2),
  dec = 1^(n-1) 0 1^f 0 1, value 2(f-2)-(n-2). Matches busycoq's five digits exactly.
- erase is uniform: `Rl(n,f) {{A}}> 0^4 -->* {{A}}> 0 Er(n,f)` for all n,f in 2..8 (gen1.py).
- decode is NOT uniform: standard decode1 for (2,2),(2,3),(3,2),(3,3); f >= 4 carries into the previous digit
  (in place after prev 0/2, a left turn after prev m/1, like busycoq's fire/trig); (4,2),(5,2) borrow in place;
  (4,3),(5,3),(n>=4,f>=3) mostly turn left. Full table printed by gen1.py.
- Real runs (alpha2.py, 6e6 macro steps): non-standard digits only ever sit in the lowest 4 positions of the
  counter ((4,2),(4,3),(4,4),(5,4) at positions 1..3; (2,4) at position 0 is probably the low-digit junk).
- gtest.py (random standard counter + one generalised digit in the low window, then increments): ~85% normalise to a
  standard RecT with the right value; some HALT / value mismatches, so the generalised system is only safe in the
  contexts the machine actually produces. The invariant must therefore carry a "low window" of up to 4 digits whose
  allowed contents are a finite set to be determined (e.g. by closure from the reachable odd events).
Plan from here:
  1. Enumerate, by simulation from all reachable odd events, the finite set of low-window states (window digits +
     d0 + which pass phase) and check closure.
  2. In Coq: RP for the standard top part (busycoq), plus finite local rules for the window (rule tactic), with an
     RP_trig-like restart when the window carries/borrows into the top part.
  3. Then the tail, blank end and restart seed, then the round invariant.

## 2026-12-06 21:xx: generalised pass = local rewriting (inv/rulefind.py, inv/closure.py, inv/alpha3.py)
- rulefind.py: decoding input digit x after previous output digit p (both generalised) is one of
   R (in place): `l <* dec p {{C}}> bt x *> [1] -->* l <* dec p' <* dec x' {{C}}>` (value preserving), or
   L (turn left, pass restarts): `l <* dec p {{C}}> bt x *> [1] *> [1;1] *> R -->* l <* [1] {{A}}> 0 Er p' Er' x' R`.
  Examples: standard x after any p: R, unchanged. f(x)>=4 after p in {0,2}: R, p+1, x-4. f(x)>=4 after p in {m,1}: L,
  p+1, x-4. x=(n>=4,2): R borrow, p n+1, x n-2 f+1. x=(n>=4,3): L, x -> (n-2,2), p unchanged.
- Context-free closure of the alphabet under these rules (closure.py) is everything up to the search bound, so
  the invariant must be context-sensitive (a regular language over generalised digits), not just an alphabet.
- alpha3.py (150 random grammar-shaped climb configs, 4.5e7 steps, no halts): pass inputs contain
  (2,4),(2,5),(4,2),(4,3),(4,4),(5,2),(5,3),(5,4) at positions up to 10 from the low end.
Plan (step 1, revised): build an abstract digit-level model (pass = left-to-right rewriting with these local
rules, restarts on L, low-end rules for fast/low1/low3/odd/absorb, exit tables), validate it exactly against the TM
on random configs, then find the invariant language over generalised digits and check closure at the digit level.

## 2026-12-06 21:30: digit-level model (model/model.py, model/validate.py)
model.py composes memoised local rules (each found by finite simulation, checked stable over several left/right
contexts): low_rule(d0, r-prefix) -> in-place RecT or pass start with junk Z; dec_rule(p, x) -> in place (p',x')
or left turn with (p',x') and pass restart; under the lone top: in place, DETACH (top 3 -> trail block EXT) or
non-standard; exit_rule(e, Z) -> RecT (d0', e') or another pass with Er(x) Z'. Digits are generalised pairs (n,f).
validate.py: random counters (standard plus up to 2 generalised digits), events inc (0 0), absorb (1^6),
odd (0 1^6 0^4): model vs real TM on the next RecT. Seeds 1,2: 0 mismatches; every handled case matches exactly
(about 280/300 per seed); the rest are flagged by the model (generalised digit at the top position, or the whole
counter detached), cases that look unreachable.
- inv/tailtr.py: at the tail T = 1^9 0 1^7 the climb changes regime: the counter absorbs 1^6, and afterwards RecTs
  alternate between the upper part (e.g. 2102) with a long encoded right side, and the full counter whose low digits
  keep counting (2102 0 1 0 x). Looks like busycoq's S1 phase (opening/rs_open/low9/e2/e3 rules). Next to study.
- Tail: T = 1^9 0 1^7 is always met at even alignment (gap before it is 6, or 2 after a borrow moved the marker);
  absorb takes 1^6, then one model event on prefix 1^3 0 1^7 0^6 from d0 = 0 (model/vtail.py: model = TM, 12/12;
  needs >= 6 zeros after T, which the grammar gives).
- model/roundsim.py: digit-level climb over a token stream (zeros, markers M, tails T): inc / absorb / odd(borrow) /
  tail. model/rs_val.py: random counters + 1-2 random packets; final state model vs TM: seed 1: 30/30 exact,
  seed 2: 29/30 exact + 1 flagged by the model ((4,2) reaching the top position, "TB+", from a random start).

## 2026-12-06 22:30: invariant search, first pass (model/inv2/)
- Digit carry rules (base 4, digits m..3, value sum d_i 4^i): the pass is local carry normalisation. Standard p and
  x in {m,0,1,2}: identity. x=3: p=0 -> (1,m) in place; p=2 -> (3,m) in place (3 moves up one digit per event);
  p=m/1 -> turn left, p+1, x=m. So a 3 travels up through runs of 2s, always followed by m.
- kclos.py: k-window closure (windows tagged by distance to both ends, P/S) under events. With ALL events at all
  times it is not closed: consecutive odd events (borrows) walk the counter down to short words like 1<42>|1.
  With realistic blocks (inc | inc inc abs | inc odd abs | inc abs trest) K=4,P=4,S=8 nearly converges (~20 iters)
  but leaks to SHORT counters with a non-standard top: 2<44>1|1 + odd. There the TM's TL rule is new
  (TL followed by (4,4)/(2,4) runs into the right end, then an A sweep erases the wall; with a bare wall of
  40 the TM HALTS, 41 not). So short counters + odd markers must be excluded by the invariant.
- realall.py: real TM run, 3e8 jumpsim macro steps, every standard RecT logged with the next right token
  (inv2/real_3e8.pkl.gz, 236k keys). Facts:
  * counter lengths 1..136, ruler peaks; mostly long inc runs (next token = big gap), markers rare.
  * odd events ('Z',1|3,(1,6)) only at counter length >= 6 (e.g. mmm01|1, m0201|3): so odd markers DO arrive
    after detaches (top m), but never at length <= 5.
  * short counters (|2, 22|2, 3m|2, 23m|3 ...) occur only with a big gap or blank next (descent / round end).
  * 3 occurs at every depth (up to 52+ from the low end) and is always followed by m (3-grams 30x,31x,32x,33x,
    3m0,3m1 absent) - matches the carry analysis.
- Consequence: the invariant cannot be a language of counter words alone with free event order; it needs the
  coupling "short counter => the next marker is far" (gap vs counter size), i.e. the round/level structure.
  Next: characterise when a counter can be short (only after detaches in a descent) and which right-side
  tokens can follow; try a combined state (counter window, phase: climb/descent, next-token class).

## 2026-12-06 23:xx: short counters DO meet markers; the top changes type (model/inv2/rspec.py, rlog.py, gaps.py)
- gaps.py (real run): gap sizes are tied to counter states (e.g. 222212|1 gap 20 -> absorb -> 2222201|2 gap 8181).
- rlog.py (random W, gaps 7..60 / up to 1e9, 40 trials x 4 rounds): markers meet counters of <=5 digits only in the seed.
- rspec.py with W = 0^g 1^6 0^7 1^6 T, g scanned 17001..20299: for g >= ~18650 the first marker meets a 5-digit
  counter (mmm2|1, m012|2 odd, 0003|0, 1m1m|2 ...). The TM then switches the top from TLone to TDig D2
  (jumpsim parse tp 'D2'), and every round still restarts with identical L and a grammatical W (3 rounds each).
  So the parametric picture (any gaps >= 7) survives, but the invariant must allow tops TLone and TDig D1/D2/D3,
  exactly busycoq's `top` type (TB forms: TLone [1;1;0;0], D1 [1;1;0;1;1;1;0;0], D2 [1;0;1;1;1;0;0],
  D3 [1;1;0;1;1;1;1;0;0]; RP_top: TDig D2 + leading D3 -> TDig D3 with Dm).
- Model gap: dec_rule('TL', x) for x in {(4,3),(4,4),(2,4),(5,3)} is unparsed / runs into the tail; these are the
  TLone -> TDig transitions. Next: add top types to model.py (p in TL/TD1/TD2/TD3 with busycoq TB forms,
  parse_decX recognising every TB form), validate against tm_event with a base for each top, then redo the
  window closure with the top type as part of the state.

## 2026-12-06 late night: TM-backed closure (model/inv2/full.py, kclos2.py)
- full.py: exact event oracle on the TM for states (top, trail, ws, d0): top TL or TDig(n,f) (any generalised digit),
  trail = tape between the top base and the wall (1-runs capped). ~1 ms per event. parse_full reads
  RecT with either top. TL+(4,4) with a bare wall + odd -> T2[11011101110]1|m: a TDig 2 top whose l0 is
  Rl(2,3) + a lone-top base, i.e. a second level appears.
- rlog2.py (80 random-W trials x 4 rounds, all restart cleanly): TDig D2 tops do occur, always with
  l0 = 1^big 0 11 0 1^big (a buried block in the wall). The real 3e8 run: TLone tops only.
- kclos2.py (tagged 4-windows, events inc / iiA / ioA / iAT + busycoq count_maxQ jumps J_L): trails grow without
  bound (one block per detach, separated by growing 1-runs) and the closure produces many 'wall-eaten' states
  (carry running into a bare wall), e.g. TL[]223<42>2222|1, T<44>[...]22223<42>2222|0. Many are window artefacts
  (non-standard digits far from the low end), so no conclusion about real reachability; but it shows the
  word-window abstraction is far too coarse once tops, trails and jumps are in.
- Conclusion: a parametric invariant must track the top type, the trail/level structure in l0 and the position
  of non-standard digits relative to the low end; this is busycoq's full level machinery (S2T stacks), i.e. the
  same open problem as item 6, not a lone-top-only statement.

## 2026-12-07 ~00:30: exact route, first facts (model/inv2/realW.py, gaps.py)
Real W at the first 8 restarts (packets separated by |, gaps of each packet in order, B(2^x) = big gap):
  1: 10413 8190 2046 510 126 30
  2: 10482 B(2^30.56) B(2^29) B(2^27) ... B(2^21) 524286 131070 32766 8190 2046 510 126 30
  3: 10413 32604 8190 2046 510 126 30 | <packet 2 without its lead>
  4: 10482 33504 B(2^30.76) B(2^62.75) B(2^61) ... B(2^21) 524286 ... 30
  5: 10413 32604 29904 8190 ... 30 | <prev packets>
  6: 10482 33504 B(2^28.70) B(2^32.05) B(2^31) ... 30 | ...
  7: 10413 32604 29904 8190 ... 30 | ... | ...
- Every packet ends with the geometric tail 2*4^k-2 (k = K..2: ..., 8190, 2046, 510, 126, 30), all exact,
  i.e. gaps 2^(2k+1)-2. The packet heads carry a few irregular gaps (10413/10482, 32604/33504, 29904, and
  big ones like 2^30.56, 2^62.75), a ruler of levels as in #428.
- In the climb (gaps.py), between markers the counter low end runs ...223|0 + gap 2*4^k-3 zeros -> marker,
  and the counter gains one digit per marker: e.g. m11mm1mm0m1mm012222223|0, then ...02mm222223|0, ... down to
  ...m0mm23|0 with gap 5 then T. So the exact invariant is: W = packets (lead gaps + geometric tail), counter
  word determined by (packet, position in tail). Next: state and check the packet lemma
  (counter X 2^j 3|0 + 0^(2*4^k-3) 1^6 -> ?) on the model, then the lead-gap lemmas.

## 2026-12-06 23:40 UTC: packet step law (model/inv2/packet.py, exact TM oracle tm_full)
Packet step = gap 0^(2*4^k-3) then marker 1^6 (i.e. 4^k-2 incs, odd borrow, absorb), lone top, bare wall.
For low digit d0 = 0 (every real marker arrival is ...|0) and random standard prefixes X (k = 2,3,4, 18+ cases):
   value(out) = 4*value(in) + 4^(k+1) - 16,   d0(out) = 0,   all digits standard, top stays TLone.
Digit shape: X a 2^j 3|0 style lows become X' ... 2^(k-2) 2 0|0 (e.g. k=4: 222002223|0 -> 22201m2220|0).
With d0 != 0 the same gap gives non-standard digits (<42>, <44>), which the real run never has at a marker.
So the exact invariant can be phrased as: at each marker arrival d0 = 0 and the counter value satisfies a linear
recurrence in the packet's k; the digit word stays standard. Next: same law for the lead gaps (10413/10482,
32604/33504, 29904, big ones) and for T; then a Coq lemma "packet_step k" from IInc^(4^k-2) + borrow + absorb.

## 2026-12-07 02:15 UTC: tail step law (exact oracle)
Tail = 0^6 T 0^6 with T = 1^9 0 1^7, lone top, low digit 0, word ending ...23 (as at every real tail):
   value(out) = 64*value(in) + 208, d0 stays 0, shape X ...23|0 -> X ...0m0m10|0 (8/8 random prefixes, and the
   three real cases m22m100mm23|0, 0mm2102mm23|0, 22m2mm00mm23|0 match the real run exactly).
Caveat: tm_full needs the 6 zeros after T in rpre; with only 5 zeros before T the counter is dismantled
(descent), which is why the real W always has exactly 0^6 before T.
Packet law (above) + tail law give the climb of one packet's geometric tail in closed form. Left: the lead gaps
(10413/10482, 32604/33504, 29904, big ones), which involve detaches/descents.

## 2026-12-07 02:40 UTC: every event is affine in the counter value (exact oracle, generalised digit values)
value = sum val(d_i) 4^i over ws ++ [d0], val(n,f) = 2(f-2)-(n-2) (so m=-1,0,1,2,3, (4,2)=-2, (4,4)=2 ...).
150 random counters (incl. non-standard digits near the low end), lone top, bare wall:
   inc (0 0):         v -> v + 1
   odd (0 1^6 0^4):   v -> v - 2
   absorb (1^6):      v -> 4v        (one more digit)
   tail (0^6 T 0^6):  v -> 64v + 208 (from ...23|0)
   detach (top 3 at TLone overflows): v -> v - 3*4^n (+1 for the inc that caused it), one digit fewer,
                      trail gains the block 110110(111).
So the round is pure arithmetic on (value, length, trail); the proof obligation of the exact route is the
REPRESENTATION side: which digit words occur at each event (busycoq's Inv), and that non-standard digits never
reach the top while the wall is bare. Next: from the real run, extract the digit words at each marker arrival
and find the closed form per (packet, k).

## 2026-12-07 02:55 UTC: PACKET LEMMA in digit form (model/inv2/packet2.py) - supersedes the 23:40 value law
Correction: jumpsim's RecT "gap" omits the cell under the head, so the real zero runs are 2*4^k-2 (= W gaps
30,126,510,...), even, and there is NO borrow inside the geometric tail: (4^k-1) incs then absorb,
value v -> 4v + 4^(k+1) - 4. (The 23:40 law with 2*4^k-3 zeros is a true statement about the TM but not the
real schedule.)
Digit form, matching every START row of the real run (e.g. ...02mm222223|0 -> ...02m0mm22223|0):
   PACKET(k), k >= 2, any standard prefix Q, lone top, bare wall:
     RecT  Q mm 2^k 3 | 0   with right side 0^(2*4^k-2) 1^6 r
       -->* RecT  Q m0 mm 2^(k-1) 3 | 0   with right side r
   oracle check: 26/26 random Q, k = 2..5 (k = 1 differs: there the next symbol is T, not a marker).
   TAIL: Q mm 2 3 | 0  with 0^6 T 0^6 r  -->*  Q m0 m0 m10 | 0  with r   (8/8 + 3 real cases).
So one packet's geometric tail, entered at Q mm 2^K 3|0, ends at Q (m0)^(K-1) m0m0m10|0 ... (to be checked:
real shows ...02m0m0m0m0mm23 -> m0m0m10). Proof shape in Coq: PACKET(k) = busycoq count-up jump
(count_maxQ / IInc^(4^k-1)) from Q mm 2^k 3|0 + absorb; both are existing busycoq lemma forms.
Next: the packet HEAD (lead gaps) must produce the form Q mm 2^K 3|0 (real: ...00 2^5 3|0 and ...012^6 3|0
at the top k's, so the head form is not yet uniform) - analyse k = K, K-1 at packet starts.

## 2026-12-07 03:00 UTC: from the parametric thread
"Any gaps >= 7" is FALSE: real restart + W = 0^21262 1^6 0^353 1^6 0^6 T halts in round 1 (1,872,281 steps,
plain simulation; lone-top/parametric/psim.py, dumpcfg.py, plain.c). Mechanism: the counter overflows and
descends inside a long gap, so the next marker meets a 1-digit counter. Hence the exact route is required:
the invariant must show every marker arrives before overflow or after descent+restart (gap arithmetic).

## 2026-12-07 03:10 UTC: packet heads, general form
Real START rows (after each absorb) always end ...2^j 3|0; END rows (just before a marker) end ...2^(j+1)|2 with
a 2-zero gap left (one inc, then absorb). In the big-gap packet (round 3):
   m102202mmmm22003|0  gap 2*4^12-2  -> m11mm02mmmm220023|0  gap 2*4^11-2 -> m11mm1mmmmm2200223|0 -> ...
   i.e. j grows by one per marker while k drops by one, and the gap's 4^k lands as +1 at digit position k
   inside Q, normalised by the carry rules (0 2 +1 -> 0 3 -> 1 m; m +1 -> 0; 1 +1 -> 2).
General PACKET'(k): Q 2^j 3|0 + 0^(2*4^k-2) 1^6 -> (Q + 4^(k-j-1) at its own scale, carry-normalised) 2^(j+1) 3|0
for k > j+1 (value law 4v + 4^(k+1) - 4 is exact). The mm-form lemma of 02:55 is the special case where the
carry hits "mm". Coq plan: count-up by 4^k-1 = busycoq count_maxQ (low part becomes D2^L D1, carry into Q via RP)
+ absorb; the lead gaps are the same lemma with the counter's own top digits involved (overflow -> detach), which
is where the exact W arithmetic (gap vs counter value) has to be carried as an invariant.
Checked (packet3.py, exact oracle): PACKET'(k) for random standard Q, j = 1..3, k = j+2..j+3: 30/30 give
...2^(j+1) 3|0, d0 = 0, value 4v + 4^(k+1) - 4, all digits standard, lone top, no trail.

## 2026-12-07 03:17 UTC: from the parametric thread (Coq infrastructure)
busycoq's count_maxQ, incKQ, s2_climb, s2_phase, s2_run are generalised over all 36 Section Gen hypotheses incl.
busycoq's exhaust (7 blanks, false here), so they can't be used from TCGen/TCTheory. Use busycoq/mkTCGenD.py ->
TCGenD.v (section without exhaust and merge hypotheses; ~35 s on Coq 8.18, `apt-get install coq` + shims in
mkTCGenD.py) and ExhaustD.v. iinc_sound, rpass, climb_startQ are fine as is. Done there, axiom-free:
busycoq/RoundEnd.v descent_to_restart (full lone counter 2^N 1 on a trail, Z2 N + 8 zeros -> restart RS(W'),
W' exact; matches simulation for 8 rounds), patch merge-train lone-top-round-end.patch, copies lone-top/parametric/coq/.
=> my PACKET/TAIL lemmas should be built on TCGenD's count_maxQ.

## 2026-12-07 03:40 UTC: exact real W (model/inv2/realW2.py)
 r1: 10413 8190 2046 510 126 30
 r2: 10482 1580337171 | 2*4^k-2 for k=14..2
 r3: 10413 32604 8190..30 | 1580293693 2*4^k-2 (k=14..2)
 r4: 10482 33504 1816363812 7777676913827809875 2*4^k-2 (k=31..2)
 r5: 10413 32604 29904 8190..30 | 1816323934 7777676913827809875 2*4^k-2 (k=31..2)
 r6: 10482 33504 435583329 4447593240 2*4^k-2 (k=15..2) | 7777676907897685549 2*4^k-2 (k=31..2)
 r7: 10413 32604 29904 8190..30 | 435543451 4447593240 2*4^k-2 (k=15..2) | 7777676907897685549 ...
Pattern: odd rounds start with 10413 (+32604 +29904 as the ruler deepens), even rounds with 10482 (+33504);
each round consumes the first packet and part of the next packet's lead gap (1580337171 -> 1580293693,
-43478; 1816363812 -> 1816323934, -39878; 435583329 -> 435543451, -39878), and a round whose climb reaches a
big lead gap ends in descent inside it, leaving the remainder as the next lead. Lead gaps are not closed forms
in k; they are produced by RoundEnd's W' (parametric thread, descent_to_restart). The round invariant therefore
has to be stated on W as "packets = lead list + full geometric tail 2*4^k-2 (k=K..2) + T", with lead
constraints that the round map preserves; next step: express the round map on (lead list, K) using
PACKET'(k), TAIL, the value laws and descent_to_restart's W', and test it against r1..r7 exactly.

## 2026-12-07 04:05 UTC: Coq plan for the middle (my thread), division of work
Parametric thread has round_start (RS -> RecT (0inf 1^21) TLone 112110|0) and descent_to_restart (counter 2^N 1
with Z2 N + 8 zeros -> RS(W') with W' exact via S2T/KS) in coq/RoundEnd.v. Remaining = the middle, mine.
Built here (Coq 8.20, /tmp/bc-up/verify): TCGenD.v (mkTCGenD.py, 27 s) and ExhaustD.v compile;
RoundEnd.v fails on 8.20 (top3 argument mismatch), fine on their 8.18 setup.
Middle step per marker, real form (START -> END -> START):
   Q 2^j 3|0  --(4^k - 2 incs)-->  Q' 2^(j+1)|2  --inc-->  Q' 2^(j+1)|3  --absorb (recT_absorb)-->  Q' 2^(j+1) 3|0
   with 2*4^k-2 zeros; Q' = Q + carry (value law). Building blocks in TCGenD: incKQ (bounded count with fixed Q),
   count_maxQ (count to Q ++ D2^L D1), recT_absorb, RP passes for the carry into Q, s2_run for the descent.
   Open: the start word has D3 just above d0 (Inv?), and the carry into Q must be shown not to reach the top
   (gap condition) - in the real run Q's digits near the carry position are m/0/1, never a 2-run up to the top.

## 2026-12-07 04:35 UTC: Coq marker step proved (coq/Middle.v, axiom-free, Coq 8.20 on TCGenD + ExhaustD)
- inc_absorb: RecT l0 tp ws D2 (0 0 1^6 r) -->* RecT l0 tp (ws ++ [D3]) D0 r   (II_fast + recT_absorb).
- marker_step: dtop tp -> count3 Q = 0 -> Inv ws D0 -> 3(wv(ws++[D0]) + K) < 2(4^(|ws|+1) - 1) ->
     (wv(ws++[D0]) + K) mod 4 = 2 ->
     exists ws' N, RecT l0 tp (Q ++ ws) D0 (0^(2K) 0 0 1^6 r) -->* RecT (l0 <* 1^N) tp (Q ++ ws' ++ [D3]) D0 r
       /\ Inv (ws' ++ [D3]) D0 /\ |ws'| = |ws| /\ wv(ws' ++ [D2]) = wv(ws ++ [D0]) + K.
  Uses busycoq's incKQ (existential digits, exact value), so no digit bookkeeping is needed: the invariant
  "Inv (low part) D0, low part value v, no D3 in Q" chains from marker to marker (the output satisfies the
  input's hypothesis with ws := ws' ++ [D3]). Real geometric-tail steps: K = 4^k - 2 (gap 2*4^k - 2 = 2K + 2).
- Build: put Middle.v next to TCGenD.v/ExhaustD.v (parametric/coq/check_roundend.sh builds those), coqc it.
Remaining for the middle: (1) pick |ws| per step so the capacity bound holds and Q is untouched (needs the
value of the low part, i.e. the exact arithmetic of the packet), (2) the tail T step in the same style,
(3) the lead gaps where counting reaches the top (descents: busycoq s2_run / the parametric thread's lemmas).

## 2026-12-07 04:55 UTC: Coq tail event proved (coq/TailT.v, axiom-free, on TCGenD + ExhaustD)
- ttrig_0: l <* Rl D0 <* [1;0] C> TREST r -->* l A> 0^4 ZT r   (TREST = 1^3 0 1^7 0^6, ZT = 1^6 0 0 1^11 0 0)
- tex_e (e = m,0,1,2): l <* dec e C> 1 1 ZT r -->* l <* [1] <* Rl e <* Rl D1 <* Rl D0 <* Rl D0 <* [1;0] C> r
- passZ ported to TCGenD (erases, turnB, rpass with this machine's rules).
- tail0: topok tp -> RP tp [] (t::ts) tx tp' (e::rout) -> tbok tp' -> e <> D3 ->
    RecT l0 tp (t::ts) D0 (TREST r) -->* RecT (l0 <* 111 <* tx) tp' (rev rout ++ [e; D1; D0]) D0 r.
  (one pass, no restart of the trigger; carries inside the pass are busycoq's RP.)
Remaining for the full tail step 0^6 1^6 TREST: 3 incs (incKQ; d0 becomes D3 by value mod 4), recT_absorb, then
tail0 with RP existence (rp_exists) and e <> D3 / tbok tp' (rp_lowest?).
- 05:10 UTC tail_step (TailT.v, axiom-free): dtop tp -> count3 Q = 0 -> scan false Q = Some false -> Inv ws D0 ->
    3(wv(ws++[D0]) + 3) < 2(4^(|ws|+1) - 1) ->
    exists ws' N tx e rout, RecT l0 tp (Q ++ ws) D0 (0^6 1^6 TREST r) -->*
      RecT (l0 <* 1^N <* 111 <* tx) tp (rev rout ++ [e; D1; D0]) D0 r  /\ Inv ws' D3 /\ |ws'| = |ws| /\ value +3,
  where RP tp [] (Q ++ ws' ++ [D3]) tx tp (e :: rout) (rp_exists; e <> D3 by rp_lowest; top unchanged).
  Still to add: Inv/value of the output word (ok_after_pass / rp_meas) so it chains into the next marker_step.

## 2026-12-07 ~05:00 UTC: geometric tail + tail event proved (coq/GeoTail.v, axiom-free; TailT.v extended)
- TailT.tail_step now also gives the output word: Inv (rev rout ++ [e;D1;D0]) D0, |rout| = |Q ++ ws'|, and
  wv((rev rout ++ [e;D1;D0]) ++ [D0]) = 64 * wv((Q ++ ws') ++ [D3]) + 16   (rp_meas / rp_mono / ok_stop).
- GeoTail.GEO n k r = 0^(2(4^k-2)) 0 0 1^6 (k, k-1, ..., k-n+1) then r.  geoV n k v: v -> 4v + 4*4^k - 4 per marker.
- geo_chain: dtop tp -> Inv ws D0 -> n <= k -> 3 v + 4*4^k <= 2(4^(|ws|+1) - 1)  (v = wv(ws++[D0]))  ->
    RecT l0 tp ws D0 (GEO n k r) -->* RecT (l0 <* 1^N) tp ws' D0 r, Inv ws' D0, |ws'| = |ws|+n,
    value geoV n k v, and the same slack inequality with k-n.  (Q = [], i.e. the whole word counts.)
  Slack s = 2(4^(L+1)-1) - 3v; one marker maps s -> 4s - 12*4^k + 18, so s >= 4*4^k is preserved.
- geo_tail: same hypotheses with n < k, then the tail event 0^6 1^6 TREST:
    -->* RecT l0' tp ws'' D0 r, Inv ws'' D0, |ws''| = |ws|+n+3, wv(ws''++[D0]) = 64*geoV n k v + 208.
- Real-run check (model/inv2/capcheck.py -> capana.py, geo.py; 9 restarts): every geometric-tail marker fits
  with the whole word counting; the slack condition holds at the first fitting geometric marker of every packet.
  One wrinkle: in some rounds the first 2*4^k-2 gap (e.g. k=6 on word 2221m00|0) still overflows, i.e. acts as a
  lead gap; the chain then starts one marker later (k=5, word m21m0m3|0 after the overflow).
- Lead gaps = count to the top, overflow, detach (trace model/inv2/ovtrace.py: 2222201|2 + 8181 zeros ->
  mmmmm2|0 with trail 110110 1 on the left). All 36 Section Gen rule hypotheses hold for this machine
  (ExhaustD Ours), so busycoq's climb/VRun/s2_* lemmas (count_maxQ, climb_startQ, vlift, vrun_top, s2_det,
  s2_climb, s2_phase) are available for these. Next: state and prove the lead-gap/overflow event with them.

## 2026-12-07 ~05:10 UTC: lead gaps = overflow + descent levels; value model of a round is exact (model/inv2/vmodel.py)
- coq/LeadDesc.v (axiom-free):
  * lead_partial a I: 2a+9 <= I <= 4^N (N = a+2): RecT l0 TLone 2^N|1 (0^(2I) r) -->*
      RecT (l0 <* 1^9 <* 1^(3(a+1)) <* EXT <* 1^R) TLone L d0 r, Inv L d0, d0 <> m, |L| = N-1,
      3*wv(L++[d0]) = 3I - 5 - 4^N   (i.e. value M(N) + I - 3*4^N, M(n) = (2*4^(n+1)-5)/3 = value of 2^n|1).
    = busycoq's s2_phase cut short (climb_startQ + s2_climb + incKQ instead of count_maxQ).
  * marker_gen: Middle.marker_step for any low digit d0 <> m.
- Value model of the lone-top counter (state: value v of ws++[d0], n = |ws|, all states have v <= M(n)):
    count I: if v+I <= M(n): v+I (incKQ). Else to M(n) (count_maxQ), then whole levels M(n) -4^n incs-> M(n-1)
      (s2_phase), then a partial level: value M(n)+I'-3*4^n at length n-1 (lead_partial; needs I' >= 2n+5).
    even marker (g+1 = 2K+2 zeros, any parity of d0): v -> 4*(count(v, K+1)), n+1  (incs, then recT_absorb).
    odd marker (2K+1 zeros): v -> 4*(count(v,K) - 2), n+1, and the next gap loses 4 zeros (borrow pass).
    tail 0^6 T: v -> 64v + 208, n+3.  Blank after the last T: full descent, exhaust, restart.
  Checked against jumpsim first-visit records of 9 restarts (cap_r9.pkl): every even marker matches exactly
  (incl. markers arriving mid-descent and with d0 = 0, 1, 3); odd markers match up to the incs done on the
  shortened next gap before the record (+2, +4 = 1, 2 incs; consistent with 4 zeros taken by the borrow).
  So a round is pure arithmetic on (v, n) plus the trail bookkeeping for W' (the 1-runs written at each
  detach), apart from side conditions: marker in the first 2n+4 incs after an overflow (not covered by
  lead_partial; does it occur?), odd events' digit conditions (BorrowPass.v), short counters, round end.

## 2026-12-07 05:35 UTC: EXACT ROUND MAP W -> W' at value level (model/inv2/rsim2.py, iter.py, iter2.py)
- rsim2.predict(W): value model above (first gap of W is 6 shorter at RecT 112110|0; tail event takes 3 incs
  inside its 0^6 and the next gap loses 6; odd marker: next gap loses 4). Trail bookkeeping by cell
  conservation: trail grows by consumed cells - cls(word); at every moment the counter sits at M(n) = 2^n|1
  (cls 7n+8) the EXT starts 3n+6 ones later. With c_i = cells consumed (zeros, 6 per marker, 1+4 per odd
  borrow, 29-6 per tail) at the i-th M moment and n_i its length, the W' gaps are
      lead = c_1 - 4 n_1 + 19,  then  (c_{i+1}-c_i) - 4(n_{i+1}-n_i) - 6  for consecutive M moments,
  each followed by 1^6, then 0^6 T, then (if the counter exhausted inside a gap) 0^(rem-8) and the rest of W.
- Checked: predict(W_k) == W_{k+1} exactly (every run, as lists) for k = 1..8 (W9.pkl from jumpsim).
- Iterated 400 rounds (iter.py; gaps reach 1500+ decimal digits): no flags at all (no marker within 2n+4
  incs after an overflow, no exhaustion at the last level short of 6 incs). 250 rounds (iter2.py):
  markers by (parity, value mod 4): even 3/2/0/1 = 5166/1425/468/31, odd 3/2/0/1 = 134/64/36/8;
  smallest counter at a marker n = 5 (even), 6 (odd, d0 = 3/m), 15 (odd, 2), 32 (odd, 0/1);
  smallest remainder at a mid-gap exhaustion 435,543,459 zeros (restart needs only 8 + ~57).
- So the lone-top question is now: (a) Coq for the odd-marker event in the contexts above (BorrowPass.v +
  generalised digits), (b) a closed-form invariant on W that this exact map preserves (structure: lead list +
  geometric blocks 2*4^k-2; levels double like #428: max gap digits 19, 41, 82, ..., 1517).

## 2026-12-07 05:45 UTC: shape of W across rounds (model/inv2/wstruct.py, wvals.py; wstruct_130.txt)
Notation: qa..b = geometric gaps 2*4^k-2 for k=a..b, Ld = a lead gap of d decimal digits, | = tail T.
- Period 2: odd rounds start "10482 33504 ...", even rounds "10413 32604 29904 q6..2 | ..." (the even round
  re-inserts a small packet in front; the next odd round consumes it).
- Nested levels like a multi-digit counter: lead sizes L10, L21, L42, L84, L169, ... (digits double, matching
  q15, q33/34, q69, q139, q278, ...); each level holds a list of leads that grows, carries into the next
  level, e.g. round 123: L9 L10^6 L21^11 L42^5 L84^2 L169 q278..2 | L486 q805..2.
- Level-1 leads have closed forms: in rounds = 1 mod 4 the list is 2^33 - d_j with d_1 = 272,
  d_{j+1} = 16 d_j + 564 (8589934320, 8589929676, ..., 3395708556), and it freezes at 7 entries from round
  ~37 on (the next term would be negative); in rounds = 3 mod 4 it is 2^33 + e_j, e_1 = 1276,
  e_{j+1} = 16 e_j - 564 (8589935868, ..., 9888491148) followed by level-2 leads.
- So the invariant is a nested counter over levels with exact affine recurrences per level (16x, +/-564 at
  level 1). Next: get the level-2 recurrences (L21 lists) and the carry rule between levels, then state the
  family W(params) and prove the map preserves it (pure arithmetic on top of rsim2's exact map).

## 2026-12-07 06:10 UTC: level-2 lists (model/inv2/lv2.py: python3 lv2.py ROUNDS MINDIGITS MAXDIGITS)
- Level 2 has the same shape as level 1, relative to 2^68: in rounds = 3 mod 4 (from ~47 on) the list is
  2^68 - d_j, d_1 = 488, d_{j+1} = 16 d_j + 1212; in the other phase 2^69 + e_j, e_1 = 2356,
  e_{j+1} = 16 e_j - 1212. One new entry every 8 rounds (level 1: every 4 rounds; 564 there).
  Each list is preceded by one irregular entry (e.g. 2^68 + 141425038810064599949 / ...805536988535
  alternating) and freezes when 16^j d_1 would pass 2^(bits): level 1 froze at 7 entries
  (272*16^6 < 2^33 < 272*16^7).
- Picture: a counter of levels j = 1, 2, 3, ... with bit sizes ~33*2^(j-1); level j gains one lead every
  2^(j+1) rounds until full, then the next level starts (digits 10, 21, 42, 84, 169, ...). The constants
  564, 1212 (and level-wise starts 272/1276, 488/2356) are the parameters of a symbolic family.
- Next: derive the per-level constants symbolically from rsim2's map (why 16 d + c: one more descent level
  per entry), then state W(levels) and check its round map against iter.py; then the safety facts needed
  (no exhaustion near markers, markers at n >= 5, no T-region) follow from the family.

## 2026-12-07 07:15 UTC: level 3 and the per-level constants (lv2.py 300 38 48, ~9 min)
- Level 3 (from round ~183): lists 2^140 - d_i with d_1 = 920, d_{i+1} = 16 d_i + 2508, and 2^141 + e_i with
  e_1 = 4516, e_{i+1} = 16 e_i - 2508; one entry per 16 rounds; each list preceded by one irregular entry.
- Constants for levels j = 1, 2, 3 (all fit exactly):
    d_1(j) = 56 + 216 * 2^(j-1)      (272, 488, 920)
    e_1(j) = 196 + 1080 * 2^(j-1)    (1276, 2356, 4516)  = 5 d_1(j) - 84
    c(j)   = -84 + 648 * 2^(j-1)     (564, 1212, 2508)   = 3 d_1(j) - 252
  bases 2^33 (both phases) / 2^68, 2^69 / 2^140, 2^141; entry i of level j appears every 2^(j+1) rounds.
- Conjectured family: W = period-2 head + for each level j a packet [irregular lead, 2^(b_j) -/+ (geometric
  list in i), ..., geometric tail q..2, T]. To prove: compute these from rsim2's map symbolically (each new
  entry = one more full descent level in the round that writes it, hence 16x; the constant from the fixed
  cell costs per level). Level 4 needs ~500+ rounds of iter (slow in pure Python; would need longrun).

## 2026-12-07 07:25 UTC: how a round writes the levels (model/inv2/rdesc.py: M-moments per round)
- Rounds alternate: "10482 33504 ..." rounds are short (overflow at n = 6 twice, exhaust inside L9: M-moments
  6 6 6..1); "10413 ..." rounds climb: M-moments 7 7, then n = 15 or 16 once per L10 lead, then 33/34 once
  per L21 lead, 69 per L42, ..., and finally a full descent from the top level (e.g. round 108:
  7 7 16^7 34^9 69^4 139..1). Each lead of a level = one overflow at that level's n, one partial descent
  level, the marker brings n back. W' gaps are the blocks between consecutive M-moments, so the level lists
  of W' come from the repeated overflows, and the q-tail from the final full descent.
- Derivation for a run of leads g_1, g_2, ... at counter length n (even gaps, value s after each absorb):
    overflow needs s_{i-1} + g_i/2 >= M(n) (and the partial level needs I' = g_i/2 - (M(n)-s_{i-1}) in
    [2n+5, 4^n]); then s_i = 4 (M(n) + I' - 3*4^n) = 4 s_{i-1} + 2 g_i - 12*4^n, and the W' block between
    the i-th and (i+1)-th overflow is b_i = g_i + 2 s_{i-1} - 2 s_i = 24*4^n - 3 g_i - 6 s_{i-1}.
  Affine in (g, s): the 16x recurrences and the constants 564, 1212, 2508 should follow from composing this
  with the level structure (n = 16, 34, 69/70, ...). Next: do that composition symbolically (sympy or by
  hand), with the odd-gap variant (borrow -2, next gap -4), and check against lv2.py.
- 07:25 addendum, verified (model/inv2/chk.py on rsim3.py, rounds 1..119): all 727 markers with exactly one
  overflow and n restored satisfy s_i = 4 s_{i-1} + 2 Z - 12*4^n (Z even) and
  s_i = 4 s_{i-1} + 2(Z-1) - 12*4^n - 8 (Z odd). In the form s = M(n) - y, g = 2*4^n - x:
      y_i = 4 y_{i-1} + 2 x_i + 5,     W' block b_i = 2*4^n - x'_i with x'_i = -(3 x_i + 6 y_{i-1} + 10)
  (even case). Sign flip of x' = the alternating phases. With x_i = A*16^i + B the y_i are
  alpha*16^i + beta*4^i + gamma, so level lists keep an exponential-polynomial shape.

## 2026-12-07 07:30 UTC: level lists inside the climbing rounds (model/inv2/lvl.py ROUNDS r1 r2 ...)
- Two kinds of climbing rounds alternate (rounds = 0 and 2 mod 4). Type A processes the level-1 list at
  n = 16 with y_0 = 73: x = 276, 4916, 79220, ... (= the 2^33 - d list, first entry 4 more because of the
  preceding odd/tail carry), y = 73, 849, 13233, ... (y_i = 4y + 2x + 5 exactly); its blocks give the
  2^33 + e list (x'_1 = -(3*276 + 6*73 + 10) = -1276 = -e_1). Type B processes the e-list at n = 15 with
  y_0 = 217771737 then y ~ 4^16 - 183, ... (gaps ~ 8*4^15: each lead is one overflow at n = 15).
  Level 2 is processed at n = 34 (type A, y_0 = 145, x = 492, 9020, ...) and n = 33 (type B).
- So level lists are fixed points of the two-round composition A then B, except that each pass appends
  one entry (from the next level's overflow) until the list is full. A proof = this composition in closed
  form per level (n_A = 16, 34, 69/70, ..., n_B = n_A - 1), plus how a new level is born (rounds 2^k - 1).

## 2026-12-07 07:40 UTC: LEVEL PASS LEMMA (pen-and-paper, checked numerically)
Type A pass at counter length n over leads g_i = 2*4^n - x_i with x_{i+1} = 16 x_i + c (one overflow per
lead): y_i = 4 y_{i-1} + 2 x_i + 5, new gap 2*4^n + e_i with e_i = 3 x_i + 6 y_{i-1} + 10.
 Invariant: if y_{i-1} = (x_i + k)/6 with k = (c - 30)/3, then y_i = (x_{i+1} + k)/6 (both = (16x_i+4k+30)/6).
 Hence e_i = 4 x_i + k + 10 and e_{i+1} = 16 e_i + 4c - 15k - 150 = 16 e_i - c.  (sign of c flips)
 Level 1: c = 564, k = 178: e_1 = 4*272 + 188 = 1276, matching; the first lead is 4 longer (x_1 = 276)
 and y_0 = 73 satisfies 4*73 + 2*276 + 5 = 849 = (4916 + 178)/6, so the invariant starts at i = 2.
 Python check: the type-A pass maps the 7-entry d-list exactly onto the 7-entry e-list.
Type B pass at n' = n - 1 over leads g = 8*4^n' + e: with y = 4^(n'+1) + w, w_i = 4 w_{i-1} - 2 e_i + 5 and
 the new gap is 8*4^n' - (3 e_i - 6 w_{i-1} - 10): the same lemma with signs mirrored, giving back 16d + c.
So the bulk of every level list is handled by a two-line induction; what remains for the proof is the
boundary data: each level's first (irregular) entry, the entry states y_0 (from the previous level's
end via GeoTail's 64v+208 law and the q-tail), the appended entry per pass, the full-list condition,
the birth of a new level, the short rounds, and the inequalities (exactly one overflow per lead,
partial level in [2n+5, 4^n], exhaustion far from markers).

## 2026-12-07 07:50 UTC: boundary data, first findings (NMIN/NMAX env filters in lvl.py)
- Type B (level 1, n = 15, round 102): leads 2^33 + e_i; blocks b_i = g_i - 2 y_{i-1} + 2 y_i give 2^33 - d_i
  (e.g. lead 2: 8589935868 - 2*4294967113 + 2*4294964017 = 8589929676 = 2^33 - 4916). The first lead of the
  packet (the L9 lead, x = 1711940080) is the irregular one and starts the pass with y = 4^16 - 183.
- Level 2 type B (n = 33, rounds 104, 112, 120): y_0 = 218286471992444907225 every time (irregular first
  lead x = -288998991395213401688), then the e-list; the list gains one entry per 8 rounds and the new entry
  is exactly the next term of e_{i+1} = 16 e_i - 1212 (round 112: 2^69 + 610744349572 = e_9).
- So per pass, the block after the last lead of a level (it spans that level's q-tail, T and the run-up to
  the next level's first overflow) equals the next recurrence term: an identity to prove from GeoTail's
  law (64v + 208 after the q-chain) - this is the "appended entry". A level is full when that next term
  no longer fits (level 1: d_8 > 2^33), and from then on the pass just reproduces the list.
- To do: prove the appended-entry identity symbolically for general n; the irregular first leads and their
  y_0 (constant per level and type); the level birth; the short rounds; then the inequalities.
- 07:55 plan for the boundary identities: hand algebra is error-prone (length bookkeeping: overflow at n,
  partial to n-1, absorb back to n; q-tail k = n-1..2 adds n-2; T adds 3). Build a symbolic version of
  rsim2 where every quantity is an exact polynomial in X = 4^n (Fraction coefficients), lengths are n + c,
  the q-tail uses the closed form of geoV (v -> 4^N v + 4^(N+K)(16/15)(1 - 16^-N) - (4^(N+1)-4)/3 with
  K = n-1, N = n-2), and comparisons are decided for all large n by leading coefficients (and checked
  separately for the actual small n). Run it on one level packet with symbolic n and list entries given by
  the closed forms; read off the appended entry, the next level's y_0 and the irregular first entries.
  q-chain law (exact): v_N = 4^N v + sum_{j<N} 4^(N-1-j)(4*4^(K-j) - 4).

## 2026-12-07 08:00 UTC: one climbing round event by event (model/inv2/seg.py 107 = the round writing W_109)
Correction to 07:50 ("appended entry"): the level packet in W is
   [irregular lead R_j] [list of m_j leads] [q-chain 2*4^k-2, k = n_j - 1 .. 2] [T]
and in a climbing round of type A: R_j fits without overflow (length n_j - 1 -> n_j; level 1: L9 at
15 -> 16 leaving y = 73; level 2: L21 at 33 -> 34 leaving y = 145), then each list lead overflows once at
n_j (7 at n = 16, 9 at n = 34), then the q-chain (it starts with the gap 2*4^(n_j-1)-2, which also fits) and
T lift the counter to n_{j+1} - 1 (16 + 14 + 3 = 33), and the next packet follows.
W' blocks = gaps between consecutive overflows, so W'_level-j list = [block from the last overflow of level
j-1 to the first overflow of level j] + [m_j - 1 inner blocks] (+ the final full descent gives the q-tail).
So the transition block is the next round's irregular lead, and the identities to prove are:
 (i) level pass lemma (done, 07:40);
 (ii) transition: block(last overflow at n_j -> first at n_{j+1}) = the irregular lead R_{j+1}' whose
      processing in the next round leaves the constant y_0 (73, 145, ...) - a fixed-point identity;
 (iii) list lengths m_j: where the +1 per pass for non-full levels comes from (type A vs B differ), and the
      full condition;  (iv) inequalities.

## 2026-12-07 08:10 UTC: the rounds form a binary counter (model/inv2/cnt.py A B: packets and overflows)
 k   packets (non-q leads)   overflows (n: count) while processing W_k
 100 [20, 2]                 6:2
 101 [3, 18, 2]              7:2 15:7
 102 [10, 11, 2]             6:2
 103 [3, 8, 11, 2]           7:2 16:7 33:8
 104 [18, 3, 2]              6:2
 105 [3, 16, 3, 2]           7:2 15:7
 106 [10, 9, 3, 2]           6:2
 107 [3, 8, 9, 3, 2]         7:2 16:7 34:9 69:4
 108 [23, 1]                 6:2
 ...
 115 [3, 8, 10, 5, 1]        7:2 16:7 34:10 69:3
- Even k: short round. Odd k: the climb reaches level v2(k+1) - 1 (k = 101: level 1 only at n = 15 (type B);
  103, 111: levels 1-2 (16, 33); 107, 115: levels 1-3 (16, 34, 69); presumably 127: deeper), then the full
  descent from the top level merges the packets above it (107 -> 108: [3,8,9,3,2] -> [23,1]).
- Types: at level j the climb is at n_j (type A: 16, 34, 69/70, ...) or n_j - 1 (type B: 15, 33, ...)
  depending on the higher bits of k. Each pass rewrites the level list via the level pass lemma (sign flip)
  and level j's list grows by one per pass until full (level 1 full at 7: 7 overflows at 15 or 16 always).
- So the invariant is a nested binary counter, like busycoq's #428 levels: state = (k, lists per level in
  closed form). Remaining work for a proof: the transition identities between levels, the merge at the
  full descent, and the inequalities, all for general level j (n_j ~ 2 n_{j-1} + 2).

## 2026-12-07 08:20 UTC: transition A, symbolic (model/inv2/sym.py: Laurent polynomials in X = 4^n, symbol Y)
After the last overflow of a level at length n (value M(n) - Y), the fitting q-chain k = n-1..2 and T give
   v_T = 176/15 X^2 - 4 X Y - 12 X + 304/15        (length 2n+1)
(exact; checked: n = 16, Y = 13851269553 gives v_T = M(33) - 218286471992444907225 as in round 107).
The next packet's irregular lead R must then bring the counter to M(2n+2) - y0 (y0 = 145 at level 2); it is
odd in the real run: R = -32/15 X^2 + 8 X Y + 24 X - 1708/15 + 5 (checked: 436572943984889814385, round 107),
and the odd marker takes 4 zeros from the next gap. Y itself is (x_{m+1} + k)/6 by the level pass lemma.
Remaining for the transition: the W' block written across it (symbolic, same engine) and the fixed-point
check that this block, one pass later, is exactly the R needed.
- 08:30: W' block across the type-A transition (last overflow at n -> first overflow at 2n+2), symbolic:
    block_A = -32/15 X^2 + 8 X Y + 80/3 X - Y/2 + 5519/30 + 12      (sym.py; = 436572943989417426036 for
  n = 16, Y = 13851269553, equal to rsim2's block in round 107: tb.py). Cell count used: rest of the last
  lead 2I' + 6, q-chain sum (2*4^k + 4), T 23, R + 6 + 4 borrowed, 2 y0 of the next lead, minus 4(n+2).
  Still to pin down: which later lead this block becomes (index bookkeeping across the merge in the
  following short round) and the matching type-B formulas; then the fixed-point identity.
- 09:00 (track.py): the level-2 irregular lead runs through a period-8 cycle of 4 values,
    B0 = block_A(Y = 13851269553) = 436572943989417426036, B0 - 4527611414, B0 - 231, B0 - 4527611645,
  at gap index 9, 17, 26, 34 of W_108.. (index shifts = packets in front). It is constant across passes
  because level 1 is full, so Y (the state after level 1's last overflow) is the same every pass. For a level
  above a still-growing level, Y changes with the list length, so its irregular lead does too: the family
  parameters are (list length m_j, phase) per level, and the irregular leads are explicit functions of the
  level below (block_A(Y) for type A; type B analogue still to compute; the -231 and -4527611414 steps are
  the other two transitions of the cycle).
- 09:45: the cycle explained. W entries change only when a round writes them as blocks or exhausts inside
  them. Rounds 109/113 (type B, level 1 only at n = 15) exhaust inside the level-2 irregular lead: it loses
  u_B + 8 = 2*y_m^B + Z2(15) + 8 = 2*832149937 + 2863311532 + 8 = 4527611414 zeros, where y_m^B = 832149937
  is the state after type B's last overflow at 15 (lvl.py round 102) and Z2(15) the full descent
  (busycoq s2_run). Rounds 111/115 (types A1-B2 and A1-A2-A3) rewrite it as a block across the transition
  out of level 1: type A at 16 -> 34 gives block_A(Y) = B0; the 16 -> 33 variant gives B0 - 231.
  So each irregular lead's orbit is: written by a climbing round as a transition block (formula in Y of the
  level below), then shortened by exhaustions of the shallower climbing rounds (2 y_m + Z2(n) + 8 each).

## 2026-12-07 10:50 UTC: packet dump W_100..W_132 (model/inv2/pk.py, packets_100_132.txt)
Each W_k is a list of packets [irregular leads R..., level list 2^b +/- (16x +/- c recurrence), more R...]
q_top..2, with the level lists in sign-alternating phases exactly as the level pass lemma predicts
(W_102 vs W_104 for level 2: 2^69 + 2356, ... <-> 2^69 - 488, ...). Packets merge after a deep climb
(W_108: levels 1-3 in one packet, q139..2).
Status of the exact family: the bulk (level lists) and the transition blocks are explained and
formula-checked; a generator of W_k from k alone still needs the formulas for every irregular entry
(R5/R9 head entries, the R10s after level-1 lists, level-3 entries like 2^139 + 4.79e32 in their partial
phase) and the merge rule. That is several more hours of the same kind of work.
Alternative suggested by the parametric thread: SAFE only needs crude bounds (n >= 5 at markers, partial
descent I in [2n+5, 4^n], K >= 2n+5 after odd markers, exhaust margin >= 8), with huge observed margins
(min slack 4076, min remainder 435,543,459). A coarse invariant (bounds per level on y and on the
deviations x of leads from 2*4^n) may be enough and much easier than the exact family.

## 2026-12-07 11:00 UTC: overflow margins are exact small constants (model/inv2/marg2.py, 160 rounds)
 n    min(4^n - I')                  min(I' - 2n - 5)
 6    3617                           12
 7    121                            3587
 15   208037483                      12
 16   211                            208037417
 33   184671894234937508             12
 34   391                            66955916380042638005
 69   2.3e28                         3.5e40
 139  3.3e80                         1.2e83
So the lower side condition is met with margin exactly 12 at n = 6, 15, 33 (one particular overflow per
level), and the upper one with 211 / 391 at n = 16 / 34: coarse interval bounds cannot work; the proof
needs the exact values for these extreme entries (which the transition / pass formulas give). Good news:
the margins are constants, so they are exact identities to prove, not asymptotics.
- 11:20 (ext.py): the tight margins are exactly the FIRST overflow of a run, i.e. right after a transition:
    lower side, type B first overflow (n = 6, 15, 33): I' = 2n + 17 exactly (margin 12), every time;
    upper side, type A first overflow: 4^n - I' = x_1/2 + y_0 = 276/2 + 73 = 211 (n = 16),
      492/2 + 145 = 391 (n = 34): = 180*2^(j-1) + 31 if the level-j constants keep their linear pattern
      (d_1 = 56 + 216*2^(j-1), y_0 = 72*2^(j-1) + 1).
  Later entries of a run have huge margins. So SAFE reduces to (a) the pass lemma (bulk), (b) exact
  transition identities for the first overflow of each run (symbolic engine sym.py), (c) the full-list cut.
  Caveat: level 3 runs at n = 69 in round 107 (not 2n+2 = 70), so the levels are not perfectly self-similar
  while the level below is still filling; (b) must be stated with the lower level's list length as parameter.

## 2026-12-08 ~06:00 FIRST-OVERFLOW IDENTITIES (firsts.py, 395 rounds; data model/inv2/firsts_400.txt)
Levels: type A at n = 7,16,34,70 (n' = 2n+2), type B at n = 6,15,33,69 (n' = 2n+3).
Every run (repeat) of a level, every round, 395 rounds, no exception:
- Type B first overflow: I' = 2n+17 exactly (margin I'-(2n+5) = 12). Holds for every B run (n=6,15,33,69; 15/15/15/14 runs).
- Type A first overflow: y0 = M(n)-v = 4n+9, x1 = 2*4^n - Z = 12n+84, so 4^n - I' = x1/2 + y0 = 10n+51
  (121, 211, 391, 751). Holds for every A run with runlen>=2 (n=7,16,34,70).
- Origin of y0 = 4n+9 (chkA.py, 359/359 instances): the step just before the A run is the LAST step at the B level n-1,
  with an ODD gap whose inc count is exactly y0_B - (n-1). So v -> M(n-1)-(n-1), odd marker -> 4(M(n-1)-(n-1)-2)
  = M(n) - (4n+9). So A's constant reduces to: last B gap Z = 2*y0_B - 2n_B + 1.
- runlen=1 entries (first pass of a newly born level) have huge margins both sides (>= 1e8 at n=15); not tight.
Remaining for a proof: derive (a) last-B-gap = 2y0_B - 2n_B + 1, (b) B first I' = 2n+17, (c) A x1 = 12n+84 from the
transition blocks of the previous round (cell conservation: block = dcells - 4dn). All three are "gap = 2*deficit + O(n)"
coincidences, where the O(n) term comes from the 4*dn per-level cell cost.
