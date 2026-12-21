# Long P2 carry (thread "Work out the carry after a long P2", leads-50-20261207 item 9)

Done (patch merge-train/incoming/122751-long-p2-carry.patch): lean/LongP2Rules.lean (44 rules, py/longp2.py) +
lean/LongP2.lean `halts_needs_overflowing_long_p2`: a halt needs a long P2 whose +3 carries out of H.

Facts found
- Long P2 = C at a reading 0, then 3 rounds; each round: D-call into the left counter (trivial, a-5 = 0), C-call(s).
  Oracle (oracle.py/oracle2.py): safe iff every D-call returns B and every C-call returns B or E.
- Each C-call = +1 to low (1000/1010, LSD at the right); each low wrap = 3 A-calls into H = H+3.
- At every logged long P2, low = 0..010 (m>=2), "0" (m=1) or empty. 19 no-wrap, 10 H-absorbed, 27 past H.
- Left tape = units (right to left) 1101 | L0 (1000/1010) | 0110 | L1 (0100/0101) | L2 (0010/1010, lowest digit ends in 1:
  0011/1011) | L3 (0001/0101) | 1101 | ... ; the oldest unit at the left end is 1 L1 0110 L0 1101.
- Beyond H the simple "+3 per wrap" law with plain binary levels does NOT match exactly (chaincheck.py: mismatches at
  depth >= 4). Suspect: L2's leading 1010 is sometimes a separator, sometimes a digit; parse ambiguity (0101 is both an
  L1 and an L3 digit, 1010 both L0 and L2). Example 159056...: L2 "1010 1010 1011" +9 -> "1010 0010 0011", L3 +9.
  Next: decode L2/L3 + unit boundary by crossing sequences (ycross.py), not by regex.

Data: p2lines.txt (400-cell contexts, old job); full left tapes: job 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA----longp2-fullctx
(state.pkl log, lines 'P2 ... ctx=<whole left tape>|<8 cells>').

## Update 04:40Z
- SOLVED the parse: units are L3 · 1010 · L2 · L1 · 0110 · L0 · 1101 (the 1010 is a separator; with L2's lowest
  digit's last cell = 1; block is 1011 when L2 empty). With this, "+3 at L0, 3 per wrap up, empty level passes 3x"
  matches ALL 56 long P2s exactly (repo py/longp2_levels.py, results/longp2_levels.txt). Carry up to 12 levels; min
  levels to spare 1 (at 9.9e8), >=4 after 1e29.
- Full contexts: p2full_5.4e279.txt (also gz in repo results). Patch refreshed in merge-train/incoming.
- Next: Lean rules for one call into L1/L2/L3 + unit boundary (compositional: "level gets +1 via 3 calls?" -- check
  crossing protocol per boundary with ycross.py: low|H = (LA RB)x3 per wrap; H|L2 = groups LA RD LD RB LC RD LA RB).

## Update 04:55Z: whole chain in Lean
- Digit-level call protocols (calltree3.py): Q0 (d0 digits 1000/1010, M 0110): D->B trivial then C->E (or C->B, C->E);
  Q1 (d1 0100/0101, X1 = 1): A->B or group A->D D->B C->D A->B; Q2 (d2 0001/0101, X2 = 101, L3 digits, P = 1101):
  A or D -> C. L2 is shifted one cell: ... L1 | X1=1 | L2 digits 0001/0101 | X2=101 | L3 ...
- repo py/chain.py -> lean/ChainRules.lean (10 region rules + window), lean/Chain.lean: chain_n, long_p2_chain,
  halts_needs_unabsorbed_long_p2. py/chain_check.py: chainShape holds at all 56; carry stops by region 31, >= 9 spare.
- Patch merge-train/incoming/122751-long-p2-chain.patch (on main 9f50a95b; #855 landed the PRE-refresh long-p2-carry
  patch, so this one also restores longp2_levels.py + data).
- Next: bound on how full the chain is at a long P2 (the sweep after an overflow).

## Update 09:45Z: chain fullness (thread "Bound the counter chain at long P2s")
- With the oldest unit (001 L1 0110 L0 1101 / 0010 L0 1101) the chain covers the whole left tape but 1-4 cells.
  Threshold at the window to reach the left end >= 1.47e6 (grows ~t/100); counter empty-but-last-digits at 40/56,
  exactly half full at 16/56 (py/chain_check.py --full, results/chain_full.txt). Local unit margins are thin (18 vs 46)
  but older units absorb.
- Job ...-longp2-fullctx-450 (seeded at 5.41e279) STOPPED: accelerator wall right after 5.41e279 (jumps of 1.7e7
  steps, 150 s each). That is why no111-far / fullctx ended there too. Extending needs blockjump work.
- Open: global invariant (tape left of every long P2 is a chain; long P2 only in post-overflow sweep).

## Update 12:00Z: accelerator past the 5.41e279 wall
- Fix in py/blockjump/sideacc.py (retry last found width first, stop at first clean width, BUDGET_MAX 4e7, maxlev 4000)
  and run.py (escalate cap 10^20000, sci() printing). Forcing one width on all later levels broke the left side at 8.2e475:
  don't. All 14 jump ends from blank to 2.9e11 match C (tapeat).
- Job ...-longp2-far2 (lrjob111full.py) at 2.05e604, 6,753 jumps, lo=-2066, no halt, still running.
- 118 long P2s to 2.56e600: chainShape + machine agree at all; counter empty 88 / exactly half full 30; min calls to
  left end still 1,472,895. Every P2 (319 windows) after the first jump comes <45,000 steps after a jump end with lo-2
  (an overflow): py/p2_timing.py. Patch 122751-chain-fullness.patch refreshed (2 commits on b9fd5029).
- Open: global invariant proof (chain shape left of every long P2; long P2 only in post-overflow sweep) -- Lean not started.

## Update 14:35Z
- far2 job past 3e1311 (gen 43). Through gen 40 (2.14e1253): 256 long P2s, all chainShape + machine agree, empty 186 /
  half full 70, min calls still 1,472,895; every P2 within 131,744 steps after an overflow. Patch refreshed (same name).
- chain_check --full is slow now (~10 min for 256); P2 log per gen ~110 MB state.pkl.

## Update 15:20Z: overflow anatomy (job far2 STOPPED, coordinator: no more runs)
- Checkpoint T lines are just before an overflow. /tmp/g C sims (now repo c/sweeptrace.c, tolongp2.c, crossings.c).
- Between overflows: every excursion left of the engine boundary is a protocol call (2e604: Q0 D->B,C->B,C->E x3.1M;
  2.1e1253: Q2 A->C x1.6M). Overflow = call runs left to the end, returns right resetting digits; long P2 at the engine
  right after (2e604 case).
- Left end: Q0 into blank returns E leaving '01' (nearest-first) -> absorbed. Q0 into '01': C-call returns D, end -> 1010,
  digits right of it shifted one cell (protocol break). Q2 into blank returns B (break). py/endcalls.py.
- NEXT: generate region rules for the D-return / B-return through each region (like py/chain.py) and show the head gets
  back to the engine with a chain again. Then remaining = engine (only protocol calls; epoch change).
- Patch 122751-chain-fullness.patch now 3 commits.
- 15:40Z: py/fullchain_halt.py: at the real long P2 (2e604) with all digits 1 and end '10' the machine HALTS (25,276
  steps); blank end, or thresholds 2/3/6: no halt in 3e6. All 3 checkpoints seen (2e604, ~e700, 2e1253) were blank-end
  (type I) overflows. Patch now 4 commits.
- 16:00Z: lean/Overflow.lean (kernel): chain_gen (carry past far end), end_q0 (wz Z -> wo Z), long_p2_blank_end,
  end_break (C-call into wo(wz Z) returns D, 9 steps), break_digits (through k d0 ones, 12 steps each), halt_one_end
  (1101 + 1010^k + 10 halts, 28+12k). Patch now 5 commits. Next: chain shape as counting-phase invariant needs engine.

## 14 Dec (thread "Prove the long-P2 chain lemma", brainstorm-50-dec14 item 4)
- Patch merge-train/incoming/122751-top-run-reset.patch: lean/Reset.lean (kernel) reset_d0/d1/d2/d2_gen + zeros_room:
  top run of k digits 1 -> k zeros of break protocol, absorbs any n < 2^k calls. py/toprun.py, py/toprun_after.py,
  py/transient/lp2_after.py + results.
- Facts: top run (far-end digit run) all 1s at each of 471 preov tapes, k >= i+11 (552 at the end); after each
  overflow back as zeros (0010 rotations), >= k-2. Long P2 comes 39..17,314 steps after the cascade returns to engine.
- Region-level break exploration (scratch /tmp, not kept): per (word, pending exchange, new protocol of behind) the
  re-typing is consistent with the 19-row table; multipliers with pending calls add a few calls into the re-typed
  chain behind them; some (M, d1 one, P with behind breaking into Q0d) make calls foreign to the new protocol.
- Open: (a) cascade composition for every chain (break table x pending index, nested end overflows) so every overflow
  provably ends in a reset top run; (b) bound on calls passed to the top run before the next long P2 (needs the
  right-side slip/transient theorem).

## 14 Dec, later: abstract interpreter (longp2/ai/)
- ai3.py + close2.py (with ai.py, imports via sys.path /tmp/w/ai and /tmp/w/ai3: copy files there to run).
  Objects = nondeterministic transducers seen from the chain's front. Pre-break: front calls limited to the row's
  protocol, digit values havocked. Post-break: exact for K=3 front calls, then collapsed to protocol QS (off-protocol
  calls dropped). Far end: blank, concrete while answering the caller's protocol, then NEXT after its first
  abnormal answer (Tr=0); NEXT counts as fine inside protocol simulation.
- `python3 close2.py 0 40`: closes after 15 levels, 2017 objects, no HALT/ERR. kinds.py: 76 break edges, 33
  distinct post-break objects. Tr=1 blows up (4 GB, >25 min).
- endvisits.py: in all 471 overflows the far end is visited exactly once until the head is back at the start
  (so Tr=0 matches the run). The README's "613 sweeps" are just those regions' carry calls (the overflow itself).
- Gap: objects abstract values away (no room); need tape-level tracking of re-typed words.
- realcheck.py: parse the pre-overflow tape (engine boundary .. blank) as table rows (DP, front protocol Q0/Q0d/Q1/Q2),
  compose the objects along it, and check the real engine-boundary transcript (cascade + 20000 steps) is accepted:
  465/465 ok (7 no start). Earlier mapping via wf_tokens kinds failed: the chain front behaves Q0d (re-typed).
- shape.py: per-window re-typing does NOT hold (half the post states' words do not parse as rows in their own
  window): re-typing shifts region boundaries; tape-level shape needs a global re-parse.

## 14 Dec, late: family + Lean design
- Patch 122751-cascade-automaton queued (cascade_auto.py, README "The cascade as a finite automaton"). First patch
  (Reset.lean) landed in merge train 79 (origin/main dfc49b65). Branch reset onto origin/main.
- Bug fixed before queuing: closure() normed the base object twice (int states -> may() True -> K-window collapsed);
  correct family numbers: (t0|t1)* t0 t2: 24 objects, NEXT visible; (t0|t1)* t0 t0 t2: 6 objects, 130 states, no NEXT.
- Run's chain in Q0 reading = '10' (t2 digit 1 = Overflow.lean `wo`) + d0 ones (dones) + more t0/t1 ('110') rows.
  reset_d0 (Reset.lean) is the top run of that reading.
- /tmp/w/fam/randfam.py: random family chains, Q0 +1s from the front until one is abnormal; after it the WHOLE tape
  parses as a TWF table chain (388/388) with front protocol Q0d (break C->D, 322), Q2 (C->F 35, C->C 31).
- Lean plan (tape level, not behaviour objects): Ovf1_k(L) := Call L D L B ∧ Call L C L' a_k ∧ Post_k L'
  with Post_k = TWF table chain of protocol p_k with room ≥ 2. Induction over rows from the far end, for chains of
  room 0 ("next +1 overflows"); a t1 front needs its behind at room i-1 (i = 1..3): Pn (i-1) by tchain_n, then the
  behind's own Ovf1, then t1's remaining 3-i calls into the broken behind (Q0d: plain +1s; Q2: D-call fine, C-call
  is off-protocol but every Q2 row answers C locally with D). Next: Python symbolic executor that produces this
  finite kind table with explicit rows, then generate Lean.
- /tmp/w/fam/t1top.py (copied to longp2/ai/): top run (dones k + '10' end) with t1 '110' fronts: the overflowing +1 is
  always the first; post tape re-types as t6 zeros (from t0 ones) and t16 t7 / t15 t7 pairs straddling the '110'
  block and its front neighbour; far end '10' -> '1010'. Continuation calls of a t1 after the break are clean +1s of
  the new protocol (Q0d: D->B,C->D; Q2: D->C, A->C). So the tape-level Lean statement needs kinds
  (answer a, pending cells u at the boundary, protocol p of the chain under u); re-typing straddles boundaries.
- Lean induction claim (tape level): for rows rs (any values) with room 0 in front of dones k (wo (wz Z)) (k>=2):
  Call D->B, Call C->a, post = u ++ tencs rs' (brks k (wd0t Z)) with TWF rs' of protocol p and room >= 2.
  t1 front: behind room r in {0,1,2} (Pn Q0 r via tchain_n, IH on the incremented chain), then 2-r clean +1s.

## 14 Dec, evening: the overflow of a whole chain in Lean (thread "Prove the long-P2 chain lemma")
- Patch merge-train/incoming/122751-chain-overflow.patch (1 commit on main aaae710c; earlier cascade-automaton
  patch landed in train 81): lean/Break.lean (15 lemmas from py/transient/break_lean.py: symbolic simulation with
  abstract tapes, rcases over Q0 alternatives) + lean/Ovf.lean (PR rows = TReg + junction j, pencs/pabsorb/
  pchain_n, casc with Bool checks, theorem ovf). Axioms propext, Classical.choice, Quot.sound.
- Break table kinds: behind answered D (Q0d), F (Q2), C (Q2); regions 1010 (j=0), 110 with j=0,1,2 normal calls.
  Only (D, 110, j=0) needs the first row behind (t6 b or t7). Absorbed: (F,110,0) junction; (C,110,0/1), (F,110,1) -> 000.
- Run: 464/464 overflows match casc cell for cell (420 break D to the engine, 44 absorbed: 36 -> 000, 8 junction at
  `1000 110 110`). Random: casc never fails when k >= 4*(#110)+2 (20,000 chains); run's smallest margin 3.
- Scratch in chain-ovf/ (btable.py explore.py realval.py realkinds.py junction.py; need /tmp/w paths edited).
- Next: (1) Lean lemma k >= c*(#110)+c' -> casc has a result (room); (2) the chain shape at each overflow as an
  invariant of the counting phase (rows t0/t1 over a top run) -- links Engine.lean's counting to ovf.
- 07:54Z: lean/Room.lean added to the same patch: casc_room / ovf_long (casc succeeds when k >= 4*nT + 2;
  invariant Inv: okOut + capOK rows (2^e - 1), 2^(e+2)-1 after F/C, D-rows head t6/t7; pabsorb additive/monotone).
  Remaining for the long-P2 lemma: chain shape at each overflow (t0/t1 rows over a top run with k >= 4t+2) as an
  invariant of the counting phase (Engine.lean counting -> ovf_long input), and the calls between overflows.
- 09:20Z: lean/Reread.lean (rr_cells, refill, cycle_abs) + py/transient/refill.py, front.py added to the same patch.
  Engine end, 459 pairs: 124 exact (refilled re-read chain + one digit), 12 last 4-19 cells differ, 24 abs same length,
  173 engine end moved left (chain gained rows), 126 moved right. => front is an exchange with the other two counters.
  Top run: k >= li+10, dk in {0,2} for 430/458, t <= 25 (rows up to 423); margin >= 51 from li 50. Bound needs t bounded,
  i.e. the same exchange. Next: model the left/middle counter boundary (where rows move between counters).
- 10:05Z CORRECTION: preov lines are mid-carry; pre_of/find_start cuts the chain at the head, not the engine. True engine
  = busiest C cell after the transient (c/engpos.c, results/engpos_5.4e279.txt): fixed through counting (phases 0-9 run
  to the next overflow), moves -45..+61 per overflow (0,±2,+6,+9 most), net +2869 over 470. 205 of 223 moves right by >2
  take in whole right-counter words (base-3 digits 010/110/100, x2 blocks 1010). Open: rule for how many words.
  Scratch: /tmp/w/eng (drift.c, eng1.c, mv*.py; mv4all.txt has k, #d0 digits, move, #words, right tokens).
