# Parametric route for the lone-top round of 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA (thread "Prove the lone-top round for any gaps")

## 2026-12-07 03:00 UTC: the "any gaps >= 7" conjecture is FALSE

Restart config (the one every round of the real run starts from, L0 = left side at the first restart from blank):
`L0 C> 0 | 0^12 1^6 0^6 1^9 0 1^7 W` (psim.py: `first_restart()`, then R = SEED + W).

Counterexamples (W = one packet, gaps g1 g2, then the tail 0^6 1^9 0 1^7, then blank), confirmed by PLAIN simulation
(plain.c, no acceleration; configs written by dumpcfg.py):
- W = 0^21262 1^6 0^353 1^6 0^6 1^9 0 1^7: halts in the FIRST round, after 1,872,281 steps (cex_round1.cfg).
- W = 0^21260 1^6 0^361 1^6 (tail): halts after 1,872,675 steps.
- W = 0^21260 1^6 0^353 1^6 (tail): the first round returns to the restart with the same left side, but the new
  stack contains gaps 2 and 1 (debris 0^2 1^7 0 1^6 0 1^3 0 1^9 0^2 1^11); the second round halts after 3,989,965
  steps in all (cex1.cfg).
- scan2.py: with g1 = 21260, g2 in 7..360 already gives 4 halts and many non-standard restarts; g1 in 21200..21330
  with g2 = 353 gives 6 halts.

Mechanism (trace1.py "[21262, 353, 'T']"): g1 is too long for the climbing counter (TL:112110|0 at the gap start), so
the counter overflows and DESCENDS inside the gap (walls 8192, 2048, 512, ...). The gap ends while the descent is at
2 digits; the counter starts a new mini-climb from a 2-digit counter, absorbs the marker, descends again, and the next
marker (g2) arrives when the counter has 1 digit with 2 zeros left: `RecT TL [] D3 (0 0 1^6 ...)` -> C>1 0 1 -> halt.
This is the same failure as gaps 4 and 6 at the very start of a round: a marker reaching a counter of 1-2 digits.

Random W (fuzz1.py, 300 trials, gaps 7..1e40) never hits this: the bad gaps form narrow windows (the marker must land
inside a descent, near its end). nest.py finds them by probing: simulate a huge gap, then put the marker where the
descending counter has <= 5 digits.

Consequence: no invariant of the form "every gap >= 7" can exist. A round lemma must constrain each gap relative to
the counter it meets: a marker may only arrive while the counter climbs (before overflow), or after the descent has
finished and the round has restarted. Those are conditions on counter values, i.e. arithmetic (the exact route), at
least as inequalities.

## Tools (this folder)
- psim.py: RLE simulator + busycoq count_maxQ jumps (from jumpsim.py) with a LAZY right side (`need` callback when
  the head reaches the last explicit cell), `first_restart()`, `run_round()`, `parseW()`.
- fuzz1.py (random lazy W), nest.py (adversarial: markers placed inside descents), bfs1.py (exhaustive small gaps,
  too wide past depth 2), scan1.py / scan2.py (one / two gap scans), repro.py, trace1.py, dumpcfg.py + plain.c (check
  a W by plain simulation: `gcc -O2 -o /tmp/plain plain.c; python3 dumpcfg.py "[g1, g2, 'T']" > x.cfg; /tmp/plain x.cfg 5e10`).

## 2026-12-07 03:30 UTC: a weaker condition (nest2.py, 150 adversarial stacks per K, 3 rounds each)
Adversary may put each marker anywhere the probed counter has >= K digits, including inside descents, or after the
round's restart. K = 4: 1 failure in 150 (new stack with a gap of 1); K = 5 and K = 6: no failure in 150 each.
So "every marker of W meets a counter of at least 5 digits" looks sufficient empirically, but it is a condition on
the run (counter values), not on W alone, and the machine's own new packets do meet 4- and 5-digit counters in
later rounds (arrival counts in nest2_K*.txt), so it is not a clean closed invariant either.
The real run is not "climb only": counters overflow and lose a digit inside gaps all the time
(digit counts 3 4 7 8 7 8 7 8 9 ... per round, phases.py), so markers do meet descending counters there.

## Round end, parametric part (for the Coq work)
At the end of every real round (endL.py): RecT (S2T ks 0inf <* [1;1]) TLone [] D3 r with the FIRST S2T block being
the peak wall (1^w 0 11 0 directly on blank tape, w = 10467 / 10536 so far), r blank or a long remaining gap.
After exhaust (8 blanks) and busycoq's sweep, A erases the wall and reaches blank tape; from there the run is the
same as from the blank start (ritual.py): 0inf A> 0^M r reaches the restart L0 C> 0 | 0^12 1^6 0^6 T 0^(M-56) r
in 1211 macro steps for every M >= 57 (M = 51 halts, smaller M give other tapes). So the next round's first gap
is about w - 54, and a whole round end is a fixed finite computation plus busycoq's generic s2_run and sweep.

## 2026-12-07 03:15 UTC: end of every round proved in Coq (coq/RoundEnd.v, axiom-free)
- TCGenD.v (coq/mkTCGenD.py from busycoq PR_TranslatedCounter.v): Section Gen without busycoq's exhaust/MF/mg0/mrec/mgc.
  In busycoq's own file s2_run, count_maxQ, incKQ, s2_climb ... are generalised over ALL 36 hypotheses (incl. the
  7-blank exhaust, false here), so they are unusable for this machine from TCGen.vo; recompiled in TCGenD (35 s,
  Coq 8.18 from apt + 3 shims) they need only the 31 rules of Exhaust.v (ExhaustD.v = Exhaust.v importing TCGenD).
- RoundEnd.v: s2end_ours (exhaust 8 blanks + sweep), ritual (0inf A> 0^56 r -->* RS r, 2028 steps by computation),
  round_end, peak_to_restart (bare wall), descent_to_restart (wall on a trail S2T on blank tape):
  RecT (S2T (ks0 ++ [kl]) 0inf <* [1;1] <* [1]^^x) TLone (repeat D2 N) D1 (0^(Z2 N) 0^8 r)
    -->* RS (0^(kl-52) 1^6 S3B (KS N x ++ ks0) 0^6 1^9 0 1^7 r)
  RS r = L0 C> 0^13 1^6 0^6 1^9 0 1^7 r = RecT (0inf <* [1;1;1]) TLone [D1;D0] D2 (...).
- chkdesc.py: the theorem's W' equals the simulated W' in all of the first 8 rounds (each ends with N=1, x=18).
- Merge-train patch: merge-train/incoming/lone-top-round-end.patch (also py/psim.py, py/anygaps_cex.py,
  py/roundend_check.py, README section, recent.d).
Build here: busycoq BB6 worktree at /home/user/bb6 (git worktree of the busycoq repo, branch BB6), sh check_roundend.sh /home/user/bb6.

## round_start (7 Dec, later)
RoundEnd.v now also proves `round_start`: RS(0^6 r) -->* RecT (0inf <* 1^21) TLone [D1;D1;D2;D1;D1;D0] D0 r
in 1218 steps (vm_compute). check_roundend.sh: 5x "Closed under the global context", 45 s.
Patch merge-train/incoming/lone-top-round-end.patch regenerated (same single commit, amended).
Remaining for a full round in Coq: the middle (counter passing markers), which needs a gap condition (any-gaps>=7 is false).

## 2026-12-07 ~09:00 UTC: the gap condition, in the form a proof needs (margins.py, on model/inv2/rsim2.py)
A purely static gap condition does not exist in a useful form (any-gaps>=7 false; the failing gaps are windows that
depend on the counter's value). The right condition is a per-round predicate SAFE(W) on the value-level run of
rsim2 (counter value v, digits n; each marker 0^Z 1^6 = Z//2 increments then v*=4, n+=1):
  (a) the counter has n >= 5 digits whenever it reaches a marker   [cex: n = 1..3 there]
  (b) an overflow inside a gap descends exactly one digit and leaves I >= 2n+5 increments (no T-region)
  (c) the round ends by exhaust (n reaches 1) in a gap with >= 8 cells left, or on blank tape
Over 400 rounds of the exact map from the real start: (a) min n = 5; (b) depth always 1, min slack I-(2n+5) = 4076;
(c) min remaining = 435,543,459 (7 rounds end on blank tape). The cex stacks violate (c) (remaining 3, 3, 7).
So the margins are huge: the invariant family only needs crude bounds, not exact values, to give SAFE.
Marker cases seen (parity of Z, n, v mod 4): even/odd x all residues, n >= 5.
Coq middle lemmas needed: increments without overflow over 0^(2k) (incKQ/count_maxQ), odd-gap step, marker
absorb (recT_absorb), and one-digit partial descent then resume counting (the hard one).

## 2026-12-07 ~10:00 UTC: odd markers, the composite that is clean (comp.py, rect.py)
- Ported to my TCGenD build (bb6/verify): Middle.v, LeadDesc.v (incKQo/s2c need the 13 extra hypothesis args of my
  TCGenD: top3 era1 mark absorb opening seed rs_open low9 trig_mg trig_1g e2_0 e2_2 e3_0), TC_Borrow.v, BorrowPass.v
  (pz definition added). All compile, closed.
- Odd step alone is not always a clean RecT (d0=3 with even e, d0=0 with odd e leave the non-standard digit W42/W43/W44
  in the 2nd-lowest slot, see lone-top/NOTES.md 2026-12-06 night). But the COMPOSITE
     RecT ws d0 (0 1^6 0^4 0^(2K) r) -->* RecT ws' d0' r,  value(ws'++[d0']) = 4(v-2)+K, |ws'| = |ws|+1
  is clean for K >= 8 in every one of 1325 random standard counters (top digit 1/2, length 3..9, all d0):
  K = 4 fails in 18 (d0=0, low digit m/3), K = 6 in 1 of 5 rechecked, K = 8 in none.
- So the Coq target: a window state machine at the low end (W digit + low digits), local rules by `rule`, with
  standard RP passes over the rest (rpass/erases/turnB/back, as in borrow12). Caveat: an odd marker right before T
  (gap 6 -> 2 zeros) has no room for 8 increments; that case needs its own composite with the tail.

## 2026-12-07 ~10:40 UTC: the non-standard digit travels (lr.py = local-window simulator, exits.py)
Path for d0=3, e in {0,2} (the real-run case): otrig_3, passZ, ex_Zb3_e -> `X <* [1] <* W <* Rl D1 <* [1;0] C> 1^6`
(W = (4,3) for e=0, (4,4) for e=2). absorb + fast (window-local) give RecT-like X W 1 1 | (d0 D1). The low1
increment erases the window locally and enters X at `X SA> 0000 Z` with
   Z43 = 0111001110111011101111111,  Z44 = 00111001110111011101111111.
passZ over X, then the exit at `dec p C> 11 Z` (p = low digit of the pass output):
   W43: every p -> 'pass' with p kept and Z' = 1^6 0111 0111 0111 1^7 (a second pass, like busycoq's II_trans)
   W44: p=0 -> done, digits ... (4,3) 2 1 | 2 ; p=2 -> done ... (4,4) 2 1 | 2  (the odd digit MOVES UP one slot)
        p=m -> pass with p := 0 ; p=1 -> pass with p := 2 ; p=3 -> unclassified
So the non-standard digit is a travelling carry (like busycoq's 3 that climbs through 2s): proving the odd step in
general needs the digit alphabet extended to (n,f) pairs and RP extended (lone-top/NOTES.md 06 night), not a
finite window. comp.py: composite clean for K>=8 in all random counters; long runs above can need more.

## 2026-12-07 ~11:00 UTC: extended digits in the real run (psim, 9 min from the first restart, 360,843 C-at-0 moments)
Non-standard (a,b) tokens (Rl = 1^a 0 1^b 0, nearest-first) by slot from the low end (0 = d0 slot):
   (4,3) value 0: 158x, slots 2 and 4;   (4,4) value 2: 4x, slots 2 and 3
   (5,2) 95x, (6,4) 20x, (5,3) 8x, (6,3) 2x: only in slot 0, i.e. transient low-end states, not counter digits.
So the counter alphabet needed is busycoq's five plus two primed digits 0' = (4,3) and 2' = (4,4) (and (4,2) = -2'
if d0=0 odd steps with odd e ever occur; none seen here). Coq plan: extend dg with D0', D2' (Rl/bt/dec/Er for them,
local rules by `rule`), add RP constructors for decoding a primed digit (wdig2: bt(4,3) -> trig-like restart with
prev kept and 0' -> 0; bt(4,4): prev m/1 -> prev+1 and 4,4 -> (4,2); prev 0/2 -> moves up), re-prove rp_meas /
rp_exists / rp_mono for the extended type, then the odd composite by value.

## 2026-12-07 ~11:20 UTC: local rules of the primed digits (lr.py / exits.py, window simulation, stable over tails)
Encoding (n,f): Rl = 1^n 0 1^f 0, Er = 0^(f+1) 111 0^(n-2) 111, bt = 11 0^(f-2) 111 0^(n-2); value 2(f-2)-(n-2).
  0' = (4,3), 2' = (4,4), (-2)' = (4,2).
- erase: `l <* Rl W {{A}}> 0000 r -->* l {{A}}> [0] *> Er W *> r` holds for 0' and 2' (same shape as erase1).
- decode in a rightward pass, `dec p {{C}}> bt W [1] ...`:
    0', any p (m,0,1,2,3): left pass restarts with p unchanged (trig-like), 0' becomes standard 0 in the rest.
    2', p in {m,1}: restart with p+1 (m->0, 1->2), 2' becomes (-2)' = (4,2)    [value kept: +4 and -4]
    2', p in {0,2}: decoded in place, p becomes p' and 2' becomes 2           [the prime moves up one slot]
    2', p = 3: a longer left move (unclassified yet).
  Still to do: (-2)' decode rules, p = 3, and the right-end exits; then RP with constructors for these.

## 2026-12-07 09:40 UTC: decode table of the primed digits, proved (coq/TC_Primed.v, 15 lemmas by `rule`, 2 s)
`dec p {{C}}> bt w [1]` (p = previous, already decoded digit), w primed; the next digit is then decoded as usual:
   0'  : any p -> restart (left pass) with p kept, 0' becomes 0
   2'  : p=m -> restart, p:=0, 2' -> (-2)';  p=1 -> restart, p:=2, 2' -> (-2)';  p=3 -> restart, p:=4=(2,4), 2' -> (-2)'
         p=0 -> through, p:=0', 2' -> 2;      p=2 -> through, p:=2', 2' -> 2
   (-2)': through, w -> 2, p -> p-1 (m -> (-2)', 0 -> m, 1 -> 0', 2 -> 1, 3 -> 2')
dec forms seen: dec(-2') = 1110 1101, dec 0' = 1110 11101, dec 2' = 1110 111101 (nearest-first).
So a prime is a pending +-1 carry that moves up one slot per pass and resolves on a restart. Alphabet for the
extended RP: m 0 1 2 3, 0' 2' (-2)', and 4 = (2,4) (from 2' under a 3; alpha.py saw (2,4) often).
Next: rules for decoding standard digits after a primed/4 prev (fire/trig analogues), then RP' with these
constructors and rp_meas' (value preserved) by copying busycoq's proofs.

## 2026-12-07 09:45 UTC: TC_Primed.v now 39 rules (genprim.py + genprim2.py), all `rule`, compile in a few s
- erase rules for 0', 2', (-2)', 4=(2,4): `l <* Rl X {{A}}> 0000 r -->* l {{A}}> [0] *> Er X *> r`, Er(n,f) formula.
- decode of 4 after p: p in {0,2} through, p+1 and 4 -> 0 (like fire of a 3); p in {m,1,3} restart with p+1 (like trig).
- a standard digit after a primed prev: m,0,1,2 decoded in place, prev unchanged; 3 -> restart with prev+1 (de-primed:
  (-2)'+1 = m, 0'+1 = 1, 2'+1 = 3), i.e. primed prevs act like busycoq's trig class (m,1).
RP' design: digit type dg' = dg + {P0, P2, PM, F4}; constructors = busycoq's RP ones (fire for prev in {0,2}, trig for
prev in {m,1} plus primes) + decode-primed constructors (table at 09:40) + decode-4 (fire/trig). Value wv preserved by
every constructor (checked above case by case). Then rp_meas', rp_exists' (termination: primes/3s move up), passZ'.

## 2026-12-07 ~09:55 UTC: extended pass proved: coq/RPX.v (+ coq/RPXr.v, 31 rules by genrpx.py), axiom-free
dx = Sd dg | P0 | P2 | PM | F4 with btx/decx/Rlx/Erx/Er'x; tables thru p c = (p',c') (in-place) and rst p c = (e,n)
(restart: prev becomes e, the current slot becomes n in {m,0,(-2)'}); inductive RPX = busycoq's RP with RP_fire/RP_trig
generalised to these tables. rpassx (busycoq's rpass for RPX): Closed under the global context.
Build in bb6/verify: coqc RPXr.v; coqc RPX.v (needs TCGenD, ExhaustD). Next: value lemma (wvx preserved; top cases),
existence (termination), then the odd composite through RPX passes.
- RPX.v also: RPN (RPX without the top constructors), rpn_rpx, wvx (values m..3, 0'=0, 2'=2, (-2)'=-2, 4=4) and
  rpn_meas: an RPN pass keeps the top, the length and the value, and writes only ones (tx = 1^k). Closed.
  Next: existence of RPN passes (termination + no top case) under an extended `ok` scan, then the odd composite.
- Existence design (RPN, like busycoq rp_exists): measure (T = |rout|+|ds| for restart passes, weighted bad count of ds
  with weights 3:1, 0':1, 2':2, (-2)':1, 4:1 (rs replaces c by n of smaller weight; thru drops c), |ds|).
  Stuck pairs (no rule): c=3 after 3/4/top; c=2' after primed/4/top; c=(-2)',0' after primed/4/top; c=4 after primed/4/top.
  Candidate invariant okx: at most one of {0',2',(-2)',4} in the word, never at the top, and busycoq's scan for 3s
  with 4 treated like 3 and primes transparent? To be checked by brute force over short words (python) before Coq.
- rpn.py = python model of RPN (deterministic: can / thru / rs / stuck). Brute force over words of length <= 6, top 1/2,
  at most one of {0',2',(-2)',4}: with busycoq's scan applied to the word mapped 0'->0, 2'->3, (-2)'->0, 4->3,
  the ONLY stuck words are `1 (-2)' ...` (the prime reaches the top as 0'); and outputs of successful passes satisfy the
  same scan (0 failures). So candidate okx = scan(map w) ok /\ <= 1 non-standard /\ not (top 1 directly above (-2)').
  Next: confirm with longer words + with the increment/odd/absorb ops, then Coq: okx, rpn_exists by the measure above.

## 2026-12-07 ~10:30 UTC: extended passes always finish (coq/RPXE.v, closed)
Invariant = a 6-state automaton over the extended digits (synth.py: largest locally closed stuck-free word set up to
length 6; Nerode classes -> dfa.py; dfa.py checks exact local closure via a state-inclusion relation). States:
S0 start (top must be 1 or 2), Q0 = "1 m*" at the top, Q1 = no stopper (busycoq s=false), Q2 = stopper (s=true),
Q3 = just after a 3, Q4/Q5 = a non-standard digit already seen (at most one) with/without stopper.
RPXE.v: okd w (automaton accepts), okd_step (every thru/rs step inside any word keeps okd), okd_rsprefix,
rpn_mono (a pass keeps okd of rev rout ++ Y), rpn_exists (an RPN pass exists from any okd state; measure:
restart length T, weight 3:1 0':1 2':2 (-2)':1 4:1, |ds|). Both Closed under the global context.
Build order in bb6/verify: TC_Primed (optional), RPXr, RPX, RPXE.

## 2026-12-07 ~11:10 UTC: increments with extended digits (coq/IncX.v, coq/IncX2.v, closed)
IncX.v: RecTX (busycoq RecT over dx words), the four increment shapes (fast, low1, low3, low-restart via lowrs:
m->0, 1->2, 0'->1, 2'->3, (-2)'->m with IncXr trig rules), invariant InvX ws d0 = okd (ws ++ [lowc d0]) and rpn_G
(a pass from [] ends in an all-2 word or a "good" automaton state Q0/Q2/Q4).
IncX2.v: clsx (cell count) with rpn_cls (|tx| + clsx out = clsx in, restarts write 111), IIncX + iincx_sound,
iincx_exists (InvX, d0 <> m, value+1 < capx (S n) = value of 2^(n+1) => one increment exists, keeps InvX, length,
value +1, N + clsx' = clsx + 2), incKX (k increments for 2k zeros under the cap). All Closed under the global context.
Build: coqc IncXr.v IncX.v IncX2.v after RPXE. incx.py = the python brute force this mirrors.
Next: odd-gap marker step (borrow + absorb with extended digits), then assemble a round.

## 2026-12-07 ~12:30 UTC: odd-gap borrow with extended digits (coq/BorXr.v, OddX.v, OddX2.v, closed)
- Leading m (and 0) digits under the lone top: the real counter has them after every descent (lv(m^k w) = lv w).
  synthm.py (words may start m/0/1/2) + nerode.py -> 8-state automaton = old 6 states + S0 -m-> Q0, S0 -0-> Z0,
  Z0 ("0 2*"), Z3 ("0 2* 3"); dfa2.py: exactly closed. RPXE.v switched to it; RPXE, IncX, IncX2 recompile unchanged
  except goodq += Z0 and a more generic can_good proof. incx2.py: increments keep InvX under the cap (all words <= 6).
- Borrow table (genbor.py, window simulation, 35 rules in BorXr.v, all `rule`), p = low digit of the first pass output:
  d0=0: (p -> bor0 p = p-1 primed: m->(-2)', 0->m, 1->0', 2->1, 3->2'), d0' = 2      [one pass]
  d0=1/2: restart with p unchanged, second pass, low digit q kept, d0' = m / 0          [two passes]
  d0=3: p in {0,2}: p -> 0'/2', d0' = 1; p in {m,1,3}: restart with p+1 (0, 2, 4), second pass, q -> bor0 q, d0' = 1.
- OddX.v: BorX inductive (5 shapes) and borx_sound: RecTX l0 ws d0 (0 1^6 0000 r) -->* RecTX (l0 1^N) ws' d0' (1^6 r).
- OddX2.v: borx_exists: standard nonempty ws, InvX, d0 <> m, nondeg => BorX exists with InvX (ws' ++ [d0']) D0
  (i.e. after the marker absorb), same length, value - 2, N + cells' = cells + 5. Closed.
  nondeg excludes exactly the words where the new prime would sit under a "(m|1|0 2* 3) m*" or "0 2*" prefix:
  d0=0: 3 wv(ws) + 4^n <> 1 and 6 wv(ws) <> 4^n + 2;  d0=3: 6 wv(ws) <> 4^n - 4  (runq_val: values of Q0/Z0/Z3 words).
  borx.py: these are the only failures among all standard words of length <= 7.
- Real run (oddreal.py, 400 rounds, 395 odd markers): after every odd marker the next gap has >= 4093 increments and
  >= 682 n of them, so the prime made by the borrow is long gone before the next marker (clear.py: random counters clear
  within 8 increments). Next: Coq lemma that a full pass moves the prime up at least one slot (longest standard suffix
  grows), hence K >= 2n+1 increments give a standard word again; then the odd-gap step composes with incKX.

## 2026-12-07 ~13:15 UTC: the prime clears, marker steps (coq/Climb.v, coq/MarkX.v, closed)
- Climb.v: rpn_climb (every non-standard digit in a pass output sits strictly above some non-standard digit of the
  input, or above-or-at one that was already processed; no automaton needed), phi w = 1 + index from the top of the
  last non-standard digit (0 iff standard, phi0_std), pass_phi (a full pass lowers phi or clears it),
  pot ws d0 = 2 phi + [d0 in {0,2}], iincx_pot (every increment lowers pot or clears), and
  incKX2 = incKX plus (phi ws = 0 -> phi ws' = 0) and (pot ws d0 <= k -> phi ws' = 0). Since pot <= 2n+1,
  2n+1 increments after an odd marker give a standard word again (the real run has >= 682 n).
- MarkX.v: recTX_absorb, even_mark (value x4, +6 cells), odd_mark (borrow + absorb: standard ws, InvX, d0 <> m,
  nondeg => RecTX ws d0 (0 1^6 0000 r) -->* RecTX (l0 1^N) ws' D0 r with InvX, one more digit, value 4(v-2),
  N + cells' = cells + 11).
Build order (bb6/verify): RPXr RPX RPXE IncXr IncX IncX2 TC_Borrow BorXr OddX OddX2 Climb MarkX.
Next: bridge RecTX (standard words) <-> busycoq RecT/Inv so the descent lemmas (LeadDesc, s2_climb) plug in,
then the per-gap step (incKX2 + marker) and the round assembly against the arithmetic invariant.

## 2026-12-07 ~13:45 UTC: odd gap in busycoq RecT terms (coq/Bridge.v, coq/GapStep.v, closed); build_x.sh
- Bridge.v: RecTX (map Sd ws) = RecT ws; the 8-state automaton on standard words is busycoq's scan
  (okd (map Sd w) <-> ok false w, invx_inv); odd_gap: standard RecT ws d0 at (0 1^6 0000 0^(2K) r) with
  K >= 2n+5 and no overflow (4(v-2)+K < cap) => standard RecT ws2 d2 r, Inv, n+1 digits, value 4(v-2)+K,
  N + cells' = cells + 11 + 2K.
- GapStep.v: even_gap (0^(2I) 1^6: value 4(v+I)) and odd_gap_full (0^(2I) 0 1^6 0000 0^(2K): value 4(v+I-2)+K),
  with NDv (non-degeneracy on the value V = v+I: V mod 4 = 0 -> 3(V/4)+4^n <> 1, 6(V/4) <> 4^n+2;
  V mod 4 = 3 -> 6(V/4) <> 4^n-4).
- Real run, 400 rounds (oddreal.py / oddev_real.pkl): all 395 odd markers are non-degenerate; M(n)-v at odd markers
  is 6, 15, 33, 69 or huge, and the room before the next overflow, 4(M(n)-v)+13, always exceeds 2n+5 (min margin 20),
  so odd_gap_full applies with K = 2n+5 and the rest of the next gap is ordinary busycoq counting.
Build: build_x.sh (needs TCGenD, ExhaustD, TC_Borrow in verify/).

## 2026-12-07 ~14:20 UTC: overflow gap and tail with cells (coq/Overflow.v, coq/TailC.v, closed)
- Overflow.v: lead_cells (LeadDesc.lead_partial + exact cells: 9 + 3(a+1) + 9 + R + cls' = 7a + 22 + 2I),
  trail_ext (S2T ks <* 11 <* 1^x <* 1^y <* EXT <* 1^R = S2T ((x+y+3)::ks) <* 11 <* 1^R),
  overflow_gap: RecT (S2T ks 0inf <* 11 <* 1^x) TLone ws d0 (0^(2c) 0^(2I) r), v + c = M(a+2) exactly,
  2a+9 <= I <= 4^(a+2) => RecT (S2T ((x + N + 3a + 15)::ks) 0inf <* 11 <* 1^R) TLone L d1 r, a+1 digits,
  3 v' = 3I - 5 - 4^(a+2), N + 7a + 22 = cls(ws d0) + 2c, and the lead cell equation.
- TailC.v = lone-top/coq/TailT.v (other thread) with the 13 extra hypothesis args and cells:
  tail_step also gives tx = 1^k and N + 3 + |tx| + cls(new) = cls(Q ++ ws ++ [0]) + 29.
- Messaged the exact-arithmetic thread with the interface (side conditions per gap type).
Next: the round relation (start, gaps, tail, overflow, final descent + round_end) and its soundness.

## 2026-12-07 ~14:50 UTC: the whole round (coq/Round.v, closed) and its check against the real run
- Abstract state (ks, T, v, n): trail blocks ks (newest first), T = x + cls(ws ++ [d0]) (free ones under the wall plus
  counter cells), counter value v, n digits above the low digit. Concrete digits are existential (P x ws d0 T v n).
- Inductive Run ks T v n seg ks' T' v' n' (seg = the packet so far), constructors with abstract side conditions:
  R_inc k (0^(2k), cap), R_even (1^6, cap: v -> 4v, T+6), R_odd K (0 1^6 0000 0^(2K): n >= 1, cap, NDv, K >= 2n+5,
  cap of 4(v-2)+K at n+1; T+11+2K), R_over a c I (0^(2c) 0^(2I), n = a+2, v+c = M(n), 2a+9 <= I <= 4^(a+2):
  push block T+2c-(4a+7), T := 4a+1+2I, 3v' = 3I-5-4^(a+2), n := a+1), R_tail (0^6 1^6 TREST: v = 0 mod 4,
  cap of v+3: v -> 64(v+3)+16, n+3, T+29).
- run_sound: Run s seg s' and P for s => RecT (S2T ks 0inf <* 11 <* 1^x) TLone ws d0 (seg *> r) -->* the same for s'.
- round: Run ([],70,5712,6) seg (ks0++[kl],T,v,n), 1 <= n, 52 <= kl, v + c = M(n) =>
  RS(0^6 seg 0^(2c) 0^(Z2 n) 0^8 r) -->* RS(0^(kl-52) 1^6 S3B(KS n (T+2c-(7n+8)) ++ ks0) 0^6 TX r).
- runchk.py: real rounds 1-8 (W9.pkl) are Run derivations with every side condition, and round's packet equals the
  real next packet exactly. runiter.py: iterating round's packet, 400 rounds are Run derivations
  (10897 inc, 14096 even, 395 odd, 3594 overflow, 395 tail steps; every condition holds).
Remaining for non-halting: prove for all rounds that the derivation exists, i.e. the arithmetic family
(exact-arithmetic thread) gives a Run derivation of each packet and the next packet has the same shape.
