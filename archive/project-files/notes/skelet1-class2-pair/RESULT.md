# Item 42 (leads-50, 5 Dec 2026): Skelet-1-like class 2 pair

Machines: 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- (table T from A) and 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---
(T from D, mirrored and renamed).

- T differs from busycoq Sk1Class2_v2 TM10 (1RB0LE_..., proved non-halting) only in A1 (0LC vs 0LE).
- Same digit counter as TM10 (d1 u v / d0 u v). TM10's carry M_spec holds for T when every passed digit has u >= 2;
  proved in Lean for every digit list with exact step count 32 + 8a + 8b + sum(8u+4v) + 4v_stop
  (holdouts/1RB0LC_.../lean/Counter.lean, theorem H83065.carry).
- A passed digit with u = 1 is a *wall* in T: the carry turns back and the digits below overflow.
- py/counter.py: closed-form jumps between special sweeps, exact (matches ksim.c to 2e9 steps, step counts too).
  15 min runs: no halt to 2.6e1067 steps (from A), 2.2e691 (from D).
- v4's TM12 method (halting certificate) does not apply: no halt in reach. v2's INV-style invariant is the route,
  but it must survive walls; not found yet. From A, J and the top 6 digits freeze after ~1e15 steps and the next
  digits change once every 256 overflows (counter of counters).

## Follow-up: toward a wall-tolerant invariant (5 Dec 2026)

Scratch scripts: /home/user/work (container-local; the key ones are reproduced in the description below).

1. **One sweep never halts.** From a K-configuration `J d_{n-1}..d_0 (10)^a 000 (10)^b B>` with any digits
   (k in {0,1}, u in 0..5, v in 1..5, up to 7 digits, a,b in 0..6, J = "1001" or blank), the machine always
   reaches the next K-configuration without halting: 9,600 exhaustive small cases plus 40,000 random ones.
2. **Many sweeps can halt.** Run for 10^7 steps from 3,000 random digit configurations, 506 (17%) halt.
   82% of those halts happen in the leftmost tenth of the tape, i.e. at the top of the counter, after overflows
   have built a top region that no longer parses as digits (example: blank J, digit d0(1,3), a=2, b=4 halts at
   step 10,749 after 33 sweeps; the top became "10 0 1 1").
3. **Halting mechanism.** The only halt is F reading 1, reached as D reads 1 (0LE), E reads 1 (1LF), F reads 1.
   So the machine halts exactly when D, moving left, meets 111. Every halting random arbitrary-tape start
   (32,185 of 200,000) contains 111; every proper digit string avoids 111.
4. **Consequence.** A proof needs an invariant that controls the top of the tape, not just the digits: the
   per-segment fuel conditions of TM10's INV plus an exact description of the top region, which in the real runs
   is chaotic for the first ~60 specials and only freezes later (from A, the top six digits are fixed after
   ~10^15 steps). This is a substantially bigger job than TM10's Coq proof, and was parked here.

## Invariant project, round 2 (7 Dec 2026)

Scripts: /mnt/project-files/notes/skelet1-class2-pair/work/ (tm10.py direct simulator, absm.py abstract model,
absrle.py exact RLE oracle built on counter.py, absrun2.py trajectory runner with fallback parse).

Findings:
1. **T agrees with TM10 except at walls.** Using TM10's digits (d1 u v = (10)^u (01)^v, d0 u v = (10)^u 00 (01)^v),
   TM10's M_spec (carry, including drops) and O_spec (overflow at L0) hold for T in every case with digit sizes 0..3,
   except when a passed 1-digit has u = 1 (a wall).
2. **Wall rule (validated):** X · d1 1 V · map1(os) with a, b  ->  ins(X) · Oout'(os ++ [(0, V-1)], a) with a' = b+3, b' = 1,
   where Oout' is TM10's Oout without its top element d0 0 1, and ins(X) inserts one 0 before the last cell of X:
   a digit (k,u,v>=1) becomes (k,u,v-1) followed by the marker M = "001"; a marker M becomes d0 0 1; an empty X
   (top of tape) becomes d1 1 1 (= L0 = 1001).
3. **Marker rules (validated):** a carry that reaches M with d0 u v (v>=1) above flips it to d1 (u+1) v, removes M and
   resets the segment below as TM10's Oout (an empty segment gives the wall d1 1 a). With a wall above
   (P · d1 1 V · M) the carry stops: ins(P) · d0 V 0 · map0(os), a+1, b+2. Overflow at the true top makes TM10's Oout
   with its top element d0 0 U turned into the wall d1 1 U. A stop at d0 u 0 behaves like an overflow at the top.
4. **Picture:** the tape is a stack of TM10-like counters split by markers and walls. A segment's overflow either
   carries into the segment above (marker over a 0-digit) or spends one unit of fuel of the digit above and leaves a
   new marker (wall). Fuel therefore has to be tracked per segment, with segments merging and splitting.
5. **Status:** the abstract model reproduces A's real run exactly for its first 95 special sweeps and D's for 4.
   Both then hit further boundary cases (a lone "1" after a (10)^u block, d1 1 0 next to a marker) that the TM10-style
   digit grammar cannot express. A canonical representation would have to be the run-length token word itself
   (separators 0^p 1^q between (10)^n blocks: in the real runs only 1, 0, 000, 01, 00, 001, 0001 occur).
6. **Estimate:** finishing needs the complete boundary rule set in that representation, then a hierarchical fuel
   invariant (TM10's Rof/PA/PB per segment), then Lean proofs of every rule. That is several days of work with a real
   chance of failure; parked pending a decision.

## Round 3 (7 Dec 2026): steady state fully modelled

New tools in work/: tparse.py (exact parser from counter.py's run-length tokens to items, works with huge counts),
steady.py (replays counter.drive and checks every special sweep against absm.step), dsteady.py, fullA.py, topevo.py.

Item grammar (MSB first, no implicit top): digits (k,u,v) = (10)^u [00 if k=0] (01)^v; 'M' = 001; ('Y',n) = (10)^n 1;
'I' = 1. L0 = d1 1 1.

Rules now in absm.py (all exact, validated by the RLE oracle):
- carry / drop / drop-a: TM10's M_spec (drop when the stop digit has v=1).
- wall: P · d1 1 V · map1(os) -> ins(P) · Oout'(os ++ [(0,V-1)], a), a'=b+3, b'=1. ins: digit v>=1 -> (v-1) then M;
  M -> d0 0 1; Y_n -> d1 n 1; empty -> d1 1 1.
- O-M0: d0 u v · M · map1(os) -> d1 (u+1) v · Oout(os,a) (empty os: d1 1 a), b'=1.
- O-M1: map1-run · d1 u v · M · map1(os): the digit next to M becomes d0 u v (no fuel spent), the carry continues up
  as in TM10 and stops at a 0-digit d0 x y (y>=2) -> d1 (x+1)(y-1); below M as in O-M0.
- O-Z: d0 u 0 · map1(os) -> Y_(u-1) · Oout(os,a) with its top d0 0 U turned into the wall d1 1 U, b'=1.
- WM, O-top, wall-top for the early phase.

Validation along the real runs (every special sweep, exact token equality):
- A, specials 2000..~8000: only wall, drop, O-M0, O-M1 occur; zero mismatches.
- D, specials 2000..~11500: only carry, O-Z, wall-Y, drop occur; zero mismatches.
- Early phase (specials 1..2000): all but 14 (A) / 12 (D) specials are covered; the rest involve 'I' and
  "d1 1 0 · M" at the top, and an O-M1 carry stopping at a wall.

Steady-state picture (A): TOP junk "d1 1 0 · M · d1 113 1 · Y355 · d0 0 159", then U = a TM10 counter of 16 digits
whose top is the wall d1 1 2621, then the boundary, then S = a TM10 counter of ~260 digits. Each U increment takes two
S overflows: the first hits a wall at S's top (U's lowest digit spends one fuel and a marker appears), the second hits
the marker (U increments, S resets). D is the same with the boundary "d0 u 0 / Y_(u-1)" instead of the marker.
U overflows into the TOP junk only every ~2^17 S overflows; how the junk evolves is the next open question.

## Round 4 (7 Dec 2026): rule set complete from the first checkpoint
- New rule WM1 (an O-M1 carry that runs into a wall): P·d1(1,V)·U·X·M·map1(os) → ins(P)·d0(V-1,u1)·d0(v1-1,u2)…·d0(vn-1,X.u)·d0(X.v,0)·map0(os), a+1, b+2 (U, X are d1 digits with u≥2, v≥1). Checked 300/300 random configurations against the exact RLE oracle (f4.py).
- Top-of-tape canonical forms: at the true top, I ≡ d0(0,1) and d1(1,0)·M ≡ d0(0,1)·d0(0,1) (leading zeros are blank). toks() now strips leading zeros; normalize() applies these.
- steady.py from special 1: A 3,992 specials, D 6,543 specials, every one matches absm.step, zero exceptions.
- Top evolution: direct simulation runs at about 40 specials/s; one overflow of the inner counter U needs about 2^18 specials (about 2 h). Per-sweep abstract runs are useless at the real scale (a ≈ 2^444 by special 5000).
- Synthetic small-number runs (synth.py) from the A top junk: the top region is slowly eaten; walls stack into nested levels (Y113 d1(1,351) d1(1,143) d1(1,50) …), each level a TM10-style counter whose wall fuel drops by 1 per overflow of the level below. 3M sweeps, no rule gap.
- fastabs.py: accelerated abstract simulator (fast_forward the bottom digit run with counter.py's closed form, then absm.step for the special sweep). Matches sweep-by-sweep absm on 300 random configs x 30 specials (fastchk.py).
- fsynth.py from the A top junk with a small inner part: after ~130 specials it settles into the same shape as the real run (top frozen at "Y113 d1(1,350) M d0(142,0) …", lower levels churning); 68,712 specials, no rule gap.
- Structural fact: two overflows of the bottom segment give the segment above exactly one TM10 increment (wall then O-M0/O-M1, same u/v changes as TM10's carry). When the carry runs through a whole level into its wall, WM1 applies: the old wall becomes an ordinary 0-digit, the level above gets one M (one unit of its LSB fuel), and the next O-M rebuilds everything below with Oout (fresh fuel a). So the tape is a stack of TM10 counters, each fed by the overflows of the one below.

### Structure seen in the real run (A, special 5000, trace2.py)
Items: TOP junk | W(1,~2^12) C1 (16 digits, mixed) | top digit d0(0,V)/W(1,V) with V≈2^21 | C2 (~440 digits, a≈2^444).
- The "wall" is just the top digit of a TM10 counter: TM10's top digit always has ub=1, i.e. d0(0,V) or d1(1,V). A carry stopping at d0(0,V) makes W(1,V-1); a carry passing W(1,V) is where T differs from TM10 (A1): the pass is deferred as an M above (ins(P), costing P's LSB one unit of fuel) and the region below is rebuilt like a TM10 top overflow (Oout'), with the wall's V-1 kept as the new top digit's fuel. The next overflow from below delivers the M (O-M0/O-M1), again rebuilding below with fresh fuel a.
- Fuel bookkeeping per digit is exactly TM10's (each touch costs 1 of v); only lower regions get rebuilt more often than in TM10.
- TM10's INV (PA/PB from Sk1Class2_v2.v) does NOT hold verbatim on the bottom segment: inv10.py shows it fails on the parity of the top 2-3 digits and on the top-digit clause (TM10 wants d0 0 1 / ub≥2 there, T has W(1,~2^21)). An invariant for T has to be custom.
- Random small configurations (rnd.py) reach situations the rule set does not cover (d0(u,0) as a blocker, d0(u,0)·M, …); the oracle shows they do not halt (ni.py), they just need more rules. These never occur on the real trajectories so far.
- Fuel check per level (A, special 5000): with r = Rof of the digits above inside the same level, every digit of C1 (16 digits) and C2 (441 digits) satisfies TM10's fuel clause v ≥ Rd+1, with margins of 2^12 and more. So no digit drops before its level overflows. What remains open is the epoch after a level overflow, where Oout/Oz/WM1 turn old u values into new fuel (TM10 handles this with the ub ≥ 2^(p+k) clauses of PB).

### Plan for the invariant (next sessions)
1. Treat every maximal run [top digit with ub=1] + digits as a level; M above a level = one pending carry into the level above.
2. Candidate INV: global a, b as in TM10 with n = total digit count; per level, TM10's fuel clause plus a u-size clause strong enough that a rebuild (Oout, Oout', WM1) yields digits satisfying the fuel clause again; Y/M/I bookkeeping for the top junk.
3. Test the candidate on (i) all specials of the real runs of both machines, (ii) synthetic small-number runs that go through many level overflows (fsynth.py), and shrink it until it is inductive; only then formalize.

## Round 5 (7 Dec 2026): looking for the invariant
- TM10's INV checked on the bottom level at every special (botinv.py): fails almost everywhere for both machines, even dropping the top-digit clause (A: 4590/4619 specials fail all three PA/PB alternatives). Not a near-miss: the invariant for T must be built anew.
- Level boundaries come in two mirrored kinds (dshow.py):
  * A-type: top digit with u∈{0,1}, v large: d0(0,V) ↔ W=d1(1,V) (A's steady state, V≈2^21).
  * D-type: digit with v∈{0,1}, u large: d0(U,0) →O-Z→ Y_U … →wall-Y→ d1(U,1) →carry→ d0(U,0) (D's steady state, U≈2^22; also d0(30,0) higher up).
  Oz/Oout swap the roles of u and v, so the two kinds alternate between epochs. A level splitter must cut at both kinds (my first splitter only cut at the A-type, which is why fuelchk.py showed spurious fuel deficits for D).
- Next: splitter that cuts at both kinds; then per-level fuel and u-size statistics; then candidate invariant.
- KEY FINDING (rhalt.py, random configurations run with the exact oracle, ~33k samples, ~400 halts): every halt goes through an interior "I" (a lone 1 between 000 blocks), and the I comes from "d1(1,0) M", i.e. a wall whose fuel V reached 0 while a deferred carry M sits below it. So: **T halts exactly when an interior wall runs out of fuel.** At the very top, d1(1,0)·M is harmless (leading zeros) and that is precisely A's top junk.
- Digit fuel exhaustion elsewhere is not fatal in T (unlike TM10): passing d1(u,1) gives d0(u,0), which is handled by O-Z/wall-Y and becomes a D-type boundary. This is why TM10's INV fails yet T keeps running.
- So the invariant to find is about wall fuel only: wall ℓ is touched twice per increment of level ℓ-1 (wall pass + M delivery) and is replaced when level ℓ-1 overflows (its V-1 is folded into Oz and a new top digit d0(0,u+1) appears). Needed: V_ℓ ≥ 2·(increments left before level ℓ-1 overflows) + 1, and the u that becomes the next wall's fuel must be large enough. Real A at special 5000: wall2 V≈2^21 vs level-1 size 16 digits (needs ≈2^17), OK; wall1 V≈2^12 under the top junk.
- Wall fuel on the real runs (wallfuel.py, A 4,955 specials, D ~same): crude slack V − 2·Rof(plain digits directly above) never drops below 1 for any interior A-type wall. Minimum V seen is 1 (a W(1,1) with an M *above* it, harmless; only M *below* a W(1,0) is fatal).
- Correction to the bookkeeping: a wall is touched by overflows of the level *below* it (its own digits), not above. Each wall pass (wall rule) folds V−1 into Oz as the u of the new top digit; the next O-M turns that u back into a fresh top digit d0(0,·) with fuel ≈ V−1 (trace2.py: W(1,~2^21) persists). So V drops by about 1 per increment delivered to the level above, and is renewed only when the level above overflows and rebuilds everything below it. Needed per wall: V ≥ (increments the level above can still take before it overflows) + 1. That is the inequality to make inductive; the renewal value comes from the u of the old top digits (they grow by 1 per two touches, TM10-style).

## Round 6 (7 Dec 2026): what exactly is fatal
- vtest2.py: synthetic TOP·W(1,big)·C1·W(1,V)·C2 configurations. With V ≥ 2·Rof(C1)+2 the wall never runs out before C1 overflows (0 failures in ~400 runs); with V ≤ 2·Rof(C1)+1 about a third hit "O-M1 stop d0(0,1)". So the touch count is exactly 2 per C1 increment, and the threshold is sharp.
- BUT running out of wall fuel is NOT fatal by itself: vcheck2.py runs such a state with the exact oracle for 400 sweeps without halting (the "O-M1 stop d0(0,1)" case is just a missing rule).
- The fatal event is narrower: ins(P) applied to an interior wall W(1,1) (P ends in W(1,1) and something is above it). It produces d1(1,0)·M = interior I, which halts. That requires an *empty level* (a wall directly above another wall/M), with the upper wall down to fuel 1.
- insmon.py on the real runs (A 19k specials, D 37k specials from the first checkpoint): ins on an interior wall happens 21 times (A) and once (D); smallest V then is 3 (A, context "d0(0,1) Y7 W(1,3)") and 31 (D). At the very top it happens with V=1 (harmless, gives A's top junk "d1(1,0) M").
- So the invariant should say: every interior wall that sits directly on another wall or an M (empty level) has fuel ≥ 2 more than the number of times it can be hit before its level is renewed; walls on non-empty levels need V ≥ 2·Rof(level above)+2 only to avoid the (non-fatal) exhaustion path, unless that path itself can lead to an empty level. Next: find where empty levels come from and bound their fuel.
- insmon2.py: every interior ins-on-wall event on the real runs happens in the first ~230 specials (A) / ~40 (D), while the top region forms; none in the next ~19k specials. They occur in "towers" of stacked walls with no digits between, e.g. `d1(1,1) d1(1,115) d1(1,360) d1(1,170)`, smallest fuel 3. So the only live danger is the slow evolution of the top tower (A's top junk `d1(1,0) M d1(113,1) Y355 d0(0,159)` and the wall below it), which direct simulation cannot reach (one top event per ≥2^17 specials). The proof therefore needs an analytic model of the tower: each tower wall is touched once per overflow of everything below it, and everything below is renewed with astronomically larger fuel each time.

## Round 7 (7 Dec 2026): accelerating the top-region evolution
- empty.py / wmin.py: after the early phase, walls directly under walls/M occur only at the very top (canonical d0(0,1) d0(0,1)); below the top junk every wall has fuel ≥ 1.7M (A) / 126M (D) at index ≥ 8. The deep tape is "fresh"; the only small numbers are in the top junk (A: d1(113,1) Y355 d0(0,159) W(1,2621) and C1; D: d0(0,26) M d1(32,5) d1(57,3) …).
- Tried to simulate only the top region with a stand-in for the low part:
  * Replace everything below the first item with both u,v ≥ 2^25 by stand-in digits (trimval.py). With n copies of d0(H,H), or one copy plus capping, it reproduces **all** 231 (A) / 103 (D) top-region changes of the exact run over 3,000–8,000 checkpoints.
  * But each variant goes wrong later in an identifiable way, so none is trustworthy beyond the validated horizon:
    - one stand-in digit → `a` stays tiny (a is reset to b+3 at each overflow and only grows by the counting time K), giving fake small fuels and a fake "fatal" event at step 4,472,156 (trimfatal.py shows a≈2^7 there);
    - n stand-in digits → faithful but as slow as the real run;
    - capping the bottom run at 60 digits (trim2.py) → reaches an NI ("ins on v=0" next to a W(1,1)) at step 32,990, with W(1,1) deep inside the tape, which the real run never shows; probably an artifact of deleting middle digits (breaks Rof parity).
- Conclusion: brute-force acceleration does not settle the top evolution. The remaining route is the analytic one: prove the "fresh low region" invariant (all walls/D-boundaries below the top junk keep huge fuel, a ≥ 2^(digits)), then treat the top junk as a finite object receiving one increment per overflow of the low region, and follow it by hand/symbolically.
- fresh.py (items from index 8 down, every 600 checkpoints from 300 to 9,000): A: digit count n grows ~0.09 per checkpoint, a ≈ 2^(n−10); minimum wall fuel 2^21, minimum u 2^10, minimum v 2^13–2^14, constant over the run. D: a ≈ 2^(n−14); min D-boundary u 2^22, min wall 2^27, min u 2^9, min v 2^8. The minima are set by the middle level C1 (frozen while it counts) and never move; the bottom level is far fresher. So a single global "everything ≥ X" bound is the wrong shape: the invariant has to be per level, comparing each level's fuel with the number of increments that level can still receive before the level above it renews it.

## Round 8 (7 Dec 2026): EVIDENCE THAT 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- HALTS
- symval.py: the accelerator "keep everything above the first item with u,v ≥ 2^TB, replace the rest by one digit d1(H,H), keep a,b ≥ H (parity kept)" reproduces all 14,545 changes of the top 21 items over 20,000 checkpoints of the exact abstract run from checkpoint 5000 (A).
- symrun2.py A from checkpoint 5000: after 4,468,397 accelerated steps the abstract model applies ins to an interior wall W(1,1) (context `… d1(590091,736995) d1(721434,967108) W(1,1) d0(0,2816111) …`), i.e. creates an interior I.
- fatchk2.py: from the state just before that step, the **exact RLE oracle** (direct TM macro-simulation, no abstract rules) halts after 3,069 sweeps. So that configuration really halts.
- Robustness (symrun3.py): same fatal event with the same context for (TB, H) = (22, 2^700), (35, 2^2000) from checkpoint 7000, (50, 2^1000); step count 4,466,944–4,468,400 (differs only by start point/threshold bookkeeping).
- Not yet a proof. The gap: the accelerator's replacement of the huge low region. Needed lemma: items above the cut evolve identically whatever the (huge) values inside the cut region are, as long as they stay above the threshold. Every individual rule is validated against the oracle; fast_forward is counter.py's closed form.
- Pre-fatal state saved: halt-evidence/symrun_A_prefatal.pkl ((it,a,b,n,hist)).
- D (1RB0RE…'s partner run, i.e. T from D): the same accelerator stopped at an unmodelled case "M below d0(516091,0)" after 5,353,943 steps; needs a new rule (check with oracle) before continuing.
- fastabs.fstep_fb: like fstep, but an unmodelled special sweep is done by the exact RLE oracle (then parsed), so the accelerator no longer stops at rule gaps.
- D (T from D, i.e. 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- mirrored) with symrun4.py (TB=30, H=2^700): my "fatal" detector fired after 11,580,229 steps (`d0(0,1) d0(0,1) Y4 W(1,1)` → `… Y4 d1(1,0) M …`). But continuing (symcont.py) the head reached that I after 16,385 more accelerated steps and the exact oracle did NOT halt: just under the top (`d0(0,1) d0(0,1) Y4 I`) the I is absorbed. So the detector is only a hint; a halt counts only when the exact oracle halts. D: no halt found yet; ran to the 20-minute limit after that.
- A's evidence stands: there the exact oracle did halt (3,069 sweeps from the pre-fatal state).
- H-independence (hindep.py, A from checkpoint 5000, TB=30): running the accelerator with stand-in size H=2^700 and H=2^1500 gives the identical trajectory for all 4,468,397 steps: same rule at every step, and every value below 2^600 identical at every step (rolling SHA-256 of the projected state agrees at every 500,000-step mark and at the end, 42a8e37ace905035). So the path to the halting configuration does not depend on how big the replaced low region is, only that it is huge.
- D accelerator (long-run job 1RB0RE_…top-ffwd, TB=30, H=2^700): 6 exact-oracle fallbacks, no halt in ~2×10^8 accelerated steps. The small top junk of D was used up: by ~1.4×10^8 steps the top items were ~10^5, by ~1.7×10^8 every item was ≥ 2^30 and the trim replaced the whole tape with stand-ins, so the job was stopped (no information left). So D gets through its small-number top region without a halt.
- Caveat that applies to both machines: the trim hides everything below the cut. Small numbers also arise deep in the tape (drops re-paired by Oz; A's fatal context has values like 2, 1 created that way at ~10^6 scale). An event deep below the cut cannot make A *not* halt unless it changes what the low region delivers upward without halting, so A's conclusion stands modulo the trim lemma. D's status is open: it would need the same analysis at the deeper levels, which the current accelerator cannot see.

## Round 9 (7 Dec 2026): independent re-run with exact simulation for every sweep
- Long-run job `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---oracle-ffwd` (orjob.py, 4.7 h of compute): same start (checkpoint 5000), same trim (TB=30, H=2^700), but every special sweep done by the exact RLE oracle (direct TM macro-simulation, then parse + normalize); no derived rule is used. Runs of plain carries still use counter.fast_forward (closed form, proved in Lean for the carry).
- Result: **the exact simulation halts in accelerated step 4,468,398**, one step after the rule run's deferral onto interior d1(1,1) at step 4,468,397. The configuration it halts from has the same items as the rule run: `… d1(590091,736995) d1(721434,967108) I d0(2816111,84826) …` (state in jobs/…oracle-ffwd/gen/00000056-54629d17/state.pkl).
- So the derived rules are no longer a gap for this computation: 4.47M special sweeps were each checked by exact simulation. The remaining unproven step is the trim (replacement of the huge low region by one stand-in digit).
- Packaged for the repo as holdouts/1RB0LC…/py/abs/halt_evidence.py (`rules` and `oracle` modes, start rebuilt from blank tape).

## Round 10 (7 Dec 2026): the stand-in size as a symbol
- work/symh/linh.py: integers as polynomials in a symbolic even H; every comparison is decided by the leading coefficient, and the largest ratio (other coefficients / leading) is recorded. work/symh/symrun.py runs the rule accelerator (absm rules + counter.fast_forward, trim TB=30) with the stand-in d1(H,H) and a, b reset to H + parity, H symbolic.
- Result (work/symh/full.txt, 14 min): all 4,468,397 sweeps go through with degree ≤ 1 polynomials (every value is c or H + c), 30.4M comparisons, largest ratio 6,979,321,855 < 2^33, and the same deferral onto interior d1(1,1) at sweep 4,468,397 with the same items. So, given the rules, the accelerated trajectory is **the same for every even H > 7·10^9**: H-independence is now exhaustive, not sampled at two values.
- cutprobe.py (first 300k sweeps): what the stand-in does in one accelerated sweep is periodic: it turns into d0(H-1,H+2^k-1) d1(H-2^(k+1)+2, H+…) etc., with offsets ≤ 2^17; items with one H-derived component (d0(~2^28, H+c)) appear just above the cut and are cut again when both components are huge.
- The remaining gap is now only the faithfulness of the cut itself: that the real low region (everything from the first item with both values ≥ 2^30 down, which may contain small values and walls deeper down) always overflows into the items above exactly as the stand-in does, or halts. Since the goal is halting, a low-region event that halts earlier is harmless; what must be excluded is a low-region event that changes what reaches the items above without halting.
- Untrimmed vs trimmed (/tmp/ratio.py, kept as work/ratio.py): from checkpoint 5000 the first 3,000 changes of the top 21 items take 3,001 trimmed sweeps and 4,121 untrimmed abstract sweeps, and the two sequences of top states are identical. So the untrimmed abstract run needs only ~1.4x as many special sweeps; what makes it slow is size: the bottom digit run grows by ~0.09 digits per sweep (462 items at checkpoint 5000, 1,865 after 15,000 more sweeps; ~100 sweeps/s in Python). To the fatal event that is ~6M sweeps over up to ~6·10^5 items.
- Plan: a fast untrimmed abstract simulator (C + GMP, or lazy per-digit updates so fast_forward is not O(digits)), run to the fatal event as a long-run job. If the untrimmed run reaches the same deferral, the trim drops out of the argument entirely and the evidence rests only on the rules (each of which can be oracle-checked on the fly near the top, where the rules act).
- Layout of the untrimmed state (checkpoint 5000, 462 items): 4 structured items at the top, then ONE bottom run of 458 plain digits whose values grow with depth, roughly 2^i at depth i (d1(1,2^21) d1(131074,2^22) … d1(2^30,2^25) … d0(2^444,2^443)). Every fstep is an overflow of the whole run (K ≈ 2^441) or a wall a few digits below the top; the overflow rebuilds the entire run (Oout/Oz), so the untrimmed step is inherently O(run length).
- abscheck.py (work/symh): just below the trim cut the real run still has values between 2^20 and 2^40, so "everything below the cut is huge" is false; with T = 2^40 the abstraction does not commute at step 1. The lemma therefore needs a growth condition in the style of TM10's INV (fuel at depth i at least ~2^(i-c)), shown to be preserved by the overflow rebuild, plus a proof that under it no special sweep happens strictly inside the low region. That is the next piece of work.
- symrun_off.py / off.txt (work/symh, full 4,468,397 sweeps): every symbolic value in the items is H + c with |c| ≤ 16,383 (most negative c = −2,049), and a, b are H + c with |c| ≤ 131,072 = 2^17. So the stand-in never moves more than 2^17 from its size. Consequence for the lemma: any real huge value ≥ 2^30 that takes the place of a symbolic one would be decided identically in every comparison, as long as the real value is ≥ 2^18 + the small constants it is compared with. What remains is the low-region part: (1) special sweeps strictly inside the low region (where.py: all of them are drops near the bottom of the tape, 1,088 of 4,000 untrimmed sweeps; never anything else) leave the items above the cut unchanged, which is immediate from the drop rule's locality; (2) when the low region overflows into the items above, what it delivers matches the stand-in up to huge values, which needs a growth invariant for the low region (values at depth i ≥ ~2^(i-c)), preserved by the overflow rebuild and by drops.

## Round 11 (7 Dec 2026, evening): shape of the low region
- growth.py: "values grow with depth" is the wrong invariant. The bottom run's last few digits (next to the head) are fresh digits with huge u and tiny v (v = 2..5); those are where drops happen.
- dropdepth.py (12,000 untrimmed sweeps from checkpoint 5000): every special sweep inside the low region is a drop, and drops happen at least 199 digits below the trim cut (one at 199 at sweep 510, all others ≥ 300, most 400–1,500, i.e. at the bottom of the run). The 3 digits just under the cut never have a value below 2^28.
- So the lemma splits into:
  (L1) locality: a drop at depth ≥ 2 below the cut changes nothing above the cut (immediate from the drop rule: it touches the dropped digit, the next lower digit and the trailing run below);
  (L2) delivery: when the low run overflows (all its digits passed), the rules rebuild it with Oout/Oz, and the items above the cut see only the top two digits of the run (their u, v enter as u+1, v-1 etc.), plus a ≥ H-like value; if those two digits are both ≥ 2^28 and the stand-in offsets stay < 2^17 (Round 10), the result above the cut is the same as with the stand-in;
  (L3) maintenance: the top digits of the low run stay ≥ 2^28 between overflows, and no drop climbs to within 2 digits of the cut. This is the TM10-style fuel argument: a digit at depth d is passed about once per 2^d carries, and the overflow rebuild gives the top digits fuel taken from a (huge).
- Next: write (L1)–(L3) as precise statements on the rule level, prove L1/L2 by reading absm.step case by case, and look for the fuel bound behind L3.

## Round 12 (8 Dec): trim depth independence
- halt_evidence.py rules with TB = 38, 44 and 50 reaches the same deferral, with the same configuration after it, at
  accelerated step 4,468,399–4,468,400. TB = 30 reaches it at 4,468,397. So the halting path does not depend on
  where the trim cut is, for cuts from 2^30 to 2^50.
- With TB ≥ 44, every untracked digit above the drop zone keeps a positive margin under the provable rounding
  bound. See LEMMA.md, "8 Dec 11:00".
