# Lean non-halting proof of 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- : state (5 Dec 2026, thread "Prove 1RB0RA_1LC0LE never halts in Lean")

## Done (in repo branch claude/project-thread-4fsxlf, lean/Carry.lean, lean/CarryRules.lean, py/gen_carry.py)
- carry_run: a carry into ANY list of levels. Right pass (rp0/rp1, levels (c+6,0)/(c+6,1)), tick (tG, tO, tQ),
  left pass = 3-signal transducer (Sig C / Bv n / Bz n; lstep table in Carry.lean), induction over the list.
- py/lean_carry_model.py: Python copy of the Lean model == carry.py on 999,981 of 1,000,000 carries (19 = tape end).

## Key facts found
- Every phase end is: front's right pass -> carry into L1::D (L1 is crossed exactly like any level: Z0/Z1 forms
  with c = z+2) -> the front finishes L1 according to the returned signal. (symtm: `cfg p (lv x 2 (lz (z+8) D))`
  touches D in state A with L1 in Z0 form.)  So the front/L1 interface is: pre-lemma per front-end type, then
  post-lemma per signal (C, Bv n, Bz n).
- Invariant for crossing: levels with b<=1 need a>=6.  "Big" (a + b - b%2 >= 6) is preserved by ticks and by every
  lstep output given Bv n>=5, Bz n>=6, and Q(m) m>=4.
- Tape end: with Big as the cut, the minimal non-Big suffix takes 8 bit-states in a 1M-carry run (tails4.py).
  Z0/Z1 (symbolic c) + tail runs (tailclose.py) close over the 8 states, EXCEPT tail 3 + Z0 with c = 0,1, which
  produces (4,0)/(5,0) and the closure then explodes (unreachable over-approximation).  Data (tails5.py): the level
  adjacent to the tail is (6,0) or (6,1) almost always, and tail 3 with a b=0 neighbour occurs once (a=16).
  => need a relational invariant (tail id, exact small adjacent level) or a stricter cut that keeps small
  near-tail levels concrete.  Next step: abstract interpreter over (window of small levels near the tail, tail id)
  using the lemma table, to get a finite closed set.
- Scripts: lp6/lp7.py (transducer discovery), tailclose*.py, tails*.py, dpat/dmin/dstats.py in this folder.

## Remaining for a full proof
1. Tape end closure (above) + Lean lemmas (symtm, symbolic c).
2. Front pre/post lemmas for N phases (y mod 3, b of L1 handled by the carry now).
3. The y = 1 regime and E phases (cleanC2 is the start; small-front phase by p mod 3, secondary bouncer, copying
   phase; E(k,y) phases) as induction lemmas; each phase end again calls carry_run.
4. Closed-set assembly: Inv = front form x Big levels x tail; each phase maps Inv to Inv in >= 1 step.

## 5 Dec, later: tape end done (patch merge-train/incoming/1rb0ra-tail-lean.patch, local commit cc4032e on c07dd1c)
- Cut THR=8: big = a+b-b%2 >= 8, Q(m) big iff m>=6. 32 tape-end words close under 66 runs (py/tail_closure.py,
  data/tails.json). Lean: TailRules (generated), TailEnd (tail_step), Deep (`deep`: carry into BigL ++ tl i).
- Lean perf trap: `app [] (rep (c+9) w L) =?= rep (c+9) w L` is exponential in the offset. gen_tail.py's fix():
  state crossings for variable k first, then instantiate.
- Good now takes R (Good s R); C with Fs=[] needs R to start with 1.
- Next: front pre/post lemmas around the carry (L1 crossed like a big level, a = z+8); check that the start reaches
  "BigL D ++ tl i" (seeds first seen by carry ~487).

## 5 Dec, later still: clean phases with carries done (patch 1rb0ra-front-lean.patch, rebased on main dbee221)
- Front.lean: nEnd/nPhase (DeepT kept by clean phase ends; bare tails 27,28,30), start_deep. gen_front.py.
- E regime exploration (~/w/etrace.py, copy below): E(2,61) phase = front sweeps W^x 11 V^y with 1111 before;
  when V hits 2 the next "1011 W10 11 V^m" block is absorbed (W84 100 W12 11 V6 -> W102 11 V2 ...), so the front's
  V-run continues through both blocks; then phase end at L1 (tick), then a long stretch with no D-visit at the left
  end (steps 188k..715k: secondary bouncer + copying) gives E(-1, 240) with L1 ticked twice.
- E(2,61) (y-k = 2 mod 3 -> E(-1,240)) stage list (~/w/etrace3.py, left-end visits, shape changes only):
  1. sweeps 1111 W^x 11 V^y (+4 W, -3 V), the E blocks "1011 W10 11 V^m" are absorbed when V hits 2
     (W80 11 V2 1011 W10 11 V8 -> W84 100 W12 11 V6 -> W102 11 V2 1011 ...)
  2. 188328: phase end = carry into L1 (tick 1): "110101111 V258 W32 11 V19"
  3. 188381..190834: setup ("1101111100 W2 11 V256", ..., "B> 0 V2 W6 V2 W20 11 V238")
  4. copy rounds: "B> 0 W^2j V2 W6 V2 W^a 11 V^(b+2)" -> "B> 0 W^(2j+2) V2 W6 V2 W^(a+2) 11 V^b" (two visits/round)
     until V runs out: "0 W238 V2 W6 V2 W258 11 W32 11 V19"
  5. then the long level (258,0) is CROSSED by a carry into L1 (tick 2) and reset to (6,253): carry semantics ->
     use `deep` with Ls = (258,0) :: L1 :: ...; front stuff finishes per signal.
  6. 715641: E(-1,240) "V242 1011 W24 11 V244 W34 11 V17"
  => Architecture: every E/y=1 phase = front stages (sweep inductions, copy-round induction) + 1 or 2 carries into
     the deep levels (deep), with post-lemmas per signal.

## PLAN for the E regime (5 Dec)
Reduction found:
- E(k,y) = cfg 0 (lv 0 y (B10 (4k) (B10 (y+12k+22) T))), B_w m R = 1011 (110)^w 11 (100)^m R (w = 10; E(-1): one B24).
- E sweep: `phase` + block absorption: cfg 0 (lv (x+2) 1 (B10 (m+9) R)) -> 2 sweeps -> cfg 0 (lv (x+24) (m+2) R)
  (symtm e2.py; r = 0, 2 similar; small blocks 4k = 0, 4, 8 need concrete lemmas; B24 variants for E(-1)).
- E phase end at L1 = nEnd with p = 0: r = 0, 2 -> cfg 2 (...) = N(2, .) ; r = 1 -> cfgOne 0 X.
- cfgOne p X -> oneCounter -> Y(q, X', T) := cfg 0 (lv 0 q (twin X' T)), q = p + 1 (q = 1 after an E phase).
- Y machinery (to do): small front phase on q (q mod 3) + special end against twin (2,0)(4,X+2); setup; copy rounds
  "B> 0 W^2j V2 W6 V2 W^a 11 V^(b+2)" -> "... W^(2j+2) ... W^(a+2) 11 V^b"; when V runs out the long level (A,0)
  is crossed by a carry into L1: use `deep` with Ls = (A,0) :: Ls (A >= 8 big). Signal back is Bz A (L1 absorbed)
  or Bv (A-1); two post-lemmas give E(k', y') with the long level's image as the E block, Fs behind.
- Then closed set: N-forms and E-forms with DeepT; each phase >= 1 step; start_deep.
- Copy stage, exact (cell sim ~/w/sim.py, simE.py; symtm ~/w/e2.py e3.py round.py):
  Cp(n, R) := 0^inf C> 0 1 0 (110)^n 100 100 (110)^6 100 100 R.
  copyRound (symtm OK, 16a+16n+214 steps): Cp(n, enc (a+1) (b+2) T) -> Cp(n+2, enc (a+3) b T).
  copyExit: Cp(n, R) -> left "0^inf 1 0 (010)^n 0 1 0 0 0 1 0 0 1 0 1 (001)^5 0 0 0 1 0 0 1 0", R, state A
    (13n+135 steps) for ANY R  => carry into enc a b T with b in {0,1}: deep with Ls = (a,b) :: Ls.
  Post from that left part: C -> Cp(n+2, ..) visits then a SECOND carry into F in state A (16n+201);
    Bv/Bz -> "010 W^(n+2) V2 W5 1011111 1011 011 (100)^m F" then more rounds (NeedSplit (100)^m) - E block forming
    (concrete: "W240 V2 W5 101111 W6 11 V253" -> "W241 101111 W6 100 W12 11 V248" -> "V242 1011 W24 11 V244").

## KEY SIMPLIFICATION (5 Dec): closed set of families, no exact front-map formulas needed
- Copy rounds = carries: Cp(n, R) -> copyExit (A at R) -> deep -> C: Cp(n+2, F) (loop, fine for non-halting);
  Bv/Bz: Cq(n+2, encs (finL σ ++ Fs) (tl j)), Cq(n, R) := C> 0 1 0 (110)^n 100 100 (110)^5 1011 11 R.
  Cq(n+2, enc 6 (m+9) F) -> cfg 0 (lv 0 (n+2) (B24 m F)) (24n+1387); enc 2 (m+9) -> B20 (24n+1099).
- y1 (symtm OK, 2290 steps): Y(1, x+14, T) -> Cp(0, enc 20 x T).  Y(q,X,T) := cfg 0 (lv 0 q (twin X T)).
- Families: N cfg p (lv 0 y T) y>=6; Fr(p,x,y,blocks,T) front with E blocks B_w m (w in 10,20,24);
  One(p, X>=6); Y(q,..); Cp; Cq. Each -> another in >= 1 step. Absorb lemmas per (w, r) + small m concrete:
  fit linear (x', y') from concrete sims, then symtm-prove.
