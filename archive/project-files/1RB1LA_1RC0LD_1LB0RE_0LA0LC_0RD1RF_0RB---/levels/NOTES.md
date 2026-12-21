# 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- level rules (thread "Decode the nested multi-level counter", 8 Dec 2026)

Patch queued: merge-train/incoming/nested-counter-levels.patch (README "Level rules", lean/Rules.lean 15 rules,
py/levels/ simulator + validation + perturbation). Read the README section first.

Picture: snapshot = head E on blank right of tape, once per round. Objects: D = 0 t^2 1 0 1 0 (drift +6 cells/round
when active), marker t^a 1|0 t^b (-1.5 cells/round), fast marker 1 0 (-6 cells/round), generator (6 phases), end
(+3 cells/round). Sweeps turn at the rightmost marker (wall); left of it frozen.

Next (for a decision):
1. Remaining merges: marker reaching the generator (each of 6 phases, both marker parities), fast marker reaching
   the generator, marker/fast marker reaching a frozen passage (passage phases 1..8), frozen "1 1" forms.
   scratch/cdisc.py runs any token string concretely ("1 0 t 1 0 1 0 t^40 D t^5 0 t^2 1 t^20 D t^200" 26);
   scratch/minoff2.py finds minimal offsets and proves a rule with symtm.
2. Many active defects: Lean induction over the active list (one-unit crossing lemmas for each sweep: C-left over
   t^x D is uniform; E-right over D' moves the D 6 cells right).
3. Then the reachable wall forms are finite templates; check none reaches B> 0 1 1 1 (halt_shape).

## 9 Dec 2026 (thread "Prove the nested counter's many-defect case")
DONE: many-defect case. Patch merge-train/incoming/nested-counter-many-defects.patch (lean/Many.lean: left_mid,
right_mid, round_lift / mid_lift with a Gadget = forall R, <G, 1::R, D> -> <0::G', R, D>; lean/ManyRules.lean from
py/many.py: 12 rules *_many; births via py/many_pieces.py, which runs the right end symbolically with the middle as
a context Y and "teleports" through it with mid_lift). Mid ws G = G D t^(w1+2) ... D (list head nearest the end).
Working copy also at /mnt/project-files/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/levels/wip/ (see below).
Next: merges (marker reaching generator / frozen passage / fast marker reaching generator), then templates.

## 9 Dec (later): round patterns, closure attempt
- py/levels/classify.py: 25-min exact run (6,856,900 rounds, 1.22e14 steps, 6,459 snapshots) -> 41 symbolic round patterns (data/round_patterns.json); py/roundlib.py proves all 41 in Lean (lean/RoundLib.lean, ALL CHECKED ~13 s). Queued as merge-train/incoming/nested-counter-round-patterns.patch (after nested-counter-many-defects.patch); commit 69dcf9d1 on claude/project-thread-u5tu2l.
- Closure attempt wip/absx.py (states anch,W,mid,E; runs exact <B or "big"; frozen part L in BOT.C*; expand on TouchContext): does NOT close. Allowing a birth at any moment produces frozen markers close together, so C explodes. Next idea: relational/budget abstraction tying reservoir size (3z+1) to runs crossed (2y-7), so births are spaced as in the real run.

## 9 Dec 21:40 UTC: both patches landed (train 43, #876). Started the template/budget step.
- wip/shapes2.py (2-min levelsim, prints sampled snapshots). Tape at 2.5e13: `1 0 t^12 D [t^13 D]^n1 t^20 D [t^51 D]^n2 t^206 D [t^241 D]^n3 t^206 D t^38 D t^869 D [t^5941 D]^n4 <marker> [t^29691 D]^.. t^598196 D t^R`.
  Levels L_k = 13, 51, 241, 1191, 5941, 29691 (L_{k+1} = 5L_k - 14) stored as blocks [t^L_k D]^n_k; between blocks are
  remainder runs (t^20, t^206, t^206 D t^38 D t^869, t^1016 D t^176 D t^4331, t^598196) left by markers that stopped
  mid-level. A template set must describe these remainders; whether they stay in a finite family (or behave
  Collatz-like) is the key open question. Next: log every remainder group created over the run and look for a law.

## 10 Dec: generations (wip/remainders.py, 10-min levelsim, to ~1e14)
Frozen tape (left of marker) as level blocks [t^L D]^n and leftover runs between them:
 gen A (3.6e12..3.1e13): 12 | L13 | 20 | L51 | 206 | L241 | 206 38 869 | L5941
 gen B (3.1e13..)      : 12 | L13 | 44 | L51 | 86 | L241 | 1016 | L1191 | 1016 176 4331 | L29691
Gen B = gen A with every run y mapped to 5y-14 (20->86, 206->1016, 38->176, 869->4331, levels L->5L-14), plus a new
prefix (12, L13, 44) at the generator. So one full pass of the marker over the frozen tape renormalizes it one level up.
A proof plan: induction on generations with the map y -> 5y-14 on all frozen runs (and block counts n_k: still to check),
which replaces the finite template set. Next: log counts n_k per generation and the exact generation boundaries.
Counts also shift up: gen A [13]x11435,[51]x80,[241]x43,[5941]x12 -> gen B [51]x~11429,[241]x80,[1191]x43,[29691]x14 (the 5941 count changes 12->14: check how).

## 14 Dec: generation starts (wip/generations.py, 12-min levelsim to 1.2e14)
Snapshots where a full sweep is about to restart at the generator:
 G1 3.648e12: t^10 D [13 D]^11430  20 D [51 D]^80    206 D [241 D]^43  206 D 38 D 869 D [5941 D]^14 119642 D 742191 D t^29
 G2 9.661e13: t^10 D [13 D]^262178 44 D [51 D]^11435 86 D [241 D]^80 1016 D [1191 D]^43 1016 D 176 D 4331 D [29691 D]^14 598196 D t^31
G1 -> G2: every block level L -> 5L-14 with the same count (80, 43, 14), except the 13-blocks: 11430 -> 11435 blocks of 51
(+5); every leftover y -> 5y-14 (20->86, 206->1016, 38->176, 869->4331, 119642->598196); the trailing 742191 D is used
up as reservoir; a new prefix [13 D]^262178 44 D appears. Step ratio G2/G1 ~ 26.5; new 13-count ratio 262178/11430 ~ 22.9.
To pin down: the law for the new 13-count (it comes from the reservoir), the +5, and the 44. Then a one-generation
statement (Lean) built from the passage/merge rules, and induction over generations.

## 14 Dec (later): the two phases of a generation (wip/genstarts.py)
Phase 1 (filling): tape `t^10 D [t^13 D]^k <frozen> t^R`. Every 6 rounds the generator adds one 13-block and R drops by 6,
until R < 6. Examples: R=68609 (3.04e12) -> k up to 11434 at R=5; R=1573099 (3.12e13) -> 262183 at R=1; R=407 -> 67 at R=5;
R=477 -> 79 at R=3. Then the marker sweep turns k blocks of 13 into k+1 blocks of 51 (11434 -> 11435, 79 -> 80, 67 -> 68).
So the new count is floor(R/6) (+1 after the sweep). Exact R mod 6 at the end matters for how the sweep starts.
Phase 2 (sweep): all frozen runs y -> 5y-14, counts kept, and the last big run becomes the new reservoir:
`t^119642 D t^742191 D t^5` -> `t^598196 D t^1573099`. Law for the new R is open (1573099 vs 742191: ratio 2.12;
early generations look different). Next: log R and the end during the sweep to get R' as a function of the tape.

## 14 Dec: the reservoir after a sweep (wip/sweeptail.py)
Sweep of generation G1 (tape ... t^119642 D t^Y D, Y=742191, reservoir used up):
- The marker first eats the last run Y from the right end: 2 rounds per t, the end grows 3 t per t eaten, so when Y is
  gone the end is 3Y+7 = 2226580 (exact).
- Then the marker walks left through every frozen run y (each becomes 5y-14), and the end shrinks by 2y-7 per run
  crossed (one per round). Sum over the 11,577 frozen runs of G1 (incl. the 11,434 13-blocks) of (2y-7) = 653,441.
- New reservoir R' = 3Y+7 - sum(2y-7) - 40 = 1,573,099 (the 40 is the generator end; constant to be confirmed on
  another generation).
So a generation is: k = floor(R/6) new 13-blocks; then R' = 3Y - sum over frozen runs (2y-7) - 33, all runs -> 5y-14,
and the runs' last one Y' = 5*(second-to-last)-14 ... The machine can only do something new (possibly halt) when the
budget 3Y - sum(2y-7) goes negative mid-sweep. Next: write the generation map exactly, iterate it as a recurrence
(cheap: no simulation), check it reproduces G1->G2, and see if the budget ratio stays bounded away from 0.

## 14 Dec: when the reservoir runs out mid-sweep (longrun job ...-gensweep, levelsim to 1.04e15, no halt)
events: /mnt/project-files/jobs/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB----gensweep/gen/<newest>/events.txt
- G2 sweep budget ran out at 1.506e14 inside the 51-blocks (2913 of 11435 left uncrossed): reservoir t^419 there; the
  marker freezes as `t^27 1 t^96` between [51 D]^2908 and [241 D]^8526 (8521 + 5 = crossed blocks become 241s).
- Then a new marker starts at the RIGHT end: `[t^148441 D]^14 t^8 0 t^445301 ...`: it eats the 148441-blocks one by one
  (each eaten block turns into reservoir ~3y), produces level-742191 blocks and later 3710941 (=5*742191-14) blocks,
  and freezes again (`t^18593 1 t^649216` at 8.3e14). So the process is recursive: every marker eats from the right,
  gets 3y per eaten run, pays 2y-7 per run crossed (which becomes 5y-14), and freezes where its budget ends; the next
  marker starts at the right end. Levels now up to 3710941 (L9).
Next: a run-level macro simulator with exactly these moves (eat, cross, freeze, fill, merge with a frozen marker),
checked against levelsim event by event; each move is a round rule already proved (or provable) in Lean. Then the
question is purely arithmetic: does a marker ever reach the generator/frozen marker in a halting configuration.

## 14 Dec 10:30: right-end cycle (events 1.5e14..1.04e15)
- A right-end marker `t^8 0` with reservoir R crosses blocks y leftward: each becomes 5y-14 and R drops by ~2y
  (148441 -> 742191, cost ~296.9k). Out of fuel inside a block: partial crossing `t^a 0 t^(5b-c)` with a+b ~ y
  (74215 + 371108/5 ~ 148437).
- Then the rightmost block Y is eaten as new fuel (R ~ 3Y: 742191 -> 2226551) and a new `t^8 0` starts just right of
  the frozen marker; the frozen marker flips 0 -> 1 (`t^74207 1 t^371146`), the new marker crosses 371146 -> 1855668,
  merges with the frozen one (`t^13 1 0`), finishes that block (-> 2746294/2746342 ~ 3.7x), and goes on left.
- Same cycle one level up: 148441-blocks -> 742191 -> 3710941 (L9), fuel from eating 2746342 -> 8239004 etc.
Continuing the run to 1e18: longrun job ...-gensweep2 (seeded from gensweep's last state).

## 14 Dec 11:15: gensweep2 stopped at 4.2e16 steps (no halt); state in jobs/...-gensweep2/gen/<newest>/state.pkl
Tape at 4.2e16: `1 0 t^6 1 0 1 0 [13 D]^262184 44 D [51 D]^8 1 t^231 D [241 D]^2898 782 D [1191 D]^8526 2066 D [5941 D]^28
34844 D [29691 D]^50 126566 D [148441 D]^43 126566 D 21566 D 540941 D [3710941 D]^5 70225207 D t^12828834`
A marker sweeping left through the 51-blocks with fuel 12.8M: enough to reach the generator, so the next full
generation follows. Self-similar: the leftover groups keep y -> 5y-14 across every cycle (206 -> 1016 -> 5066 -> 25316
-> 126566; 38 -> ... -> 21566; 869 -> ... -> 540941); counts 43, 8526 (=8521+5), 2898 persist up the levels.
levelsim is now slow (about 1 round per round during long sweeps: 280k rounds / 10 min), so going further needs the
run-level macro simulator (moves: cross block y for 2y-7 -> 5y-14; eat last block Y -> fuel 3Y+7; fill 13-blocks
floor(R/6); freeze/partial crossing; merge with frozen marker). That is the next step.

## 14 Dec: lifted simulator wip/lsim.py (longrun job ...-lsim)
Snapshot as G D t^a_k ... D t^a_1 D t^e; a round = gadget on G (simulated on the top of G only) + round_lift's
exact step formula for the active part (never touched). Cycle jumps on the top of G (trusted, as levelsim).
Validation: matches plain levelsim on every snapshot of the first 60,000 rounds (435 compared at 3000), and 120 of the
131 logged tapes of the levelsim runs (gensweep, gensweep2) up to 4.2e16 steps (the other 11 skipped by jumps), 0 bad.
Speed: 4.2e16 in about 15 minutes from blank tape (levelsim: 4 h). Running on toward 1e20.

## 14 Dec 15:30: lsim with block jumps; run stopped at 5.77e17 (no halt) — memory is the limit now
- Block jumps (wip/lsim.py block_jump): skip m identical periods where the window on top of G is the same, G loses the
  same b items below the window, A gains the same runs. Checked: same tapes as without block jumps at 4 rounds over 2M
  rounds from 4.4e17, and 83/83 levelsim tapes to 2.4e16 from blank. A is now run-length encoded (wip copy; the job ran
  the earlier version).
- Job ...-lsim reached 5.77e17 (tape `1 0 t^6 1 0 1 0 [13 D]x4269244 t^21 D t^11 D [51 D]x1307748 ...`, filling) then
  crashed at 4.9 GB RSS (the old version logs the full tape; the concrete fallback expands every active D).
- To go further: (1) store G compressed too (deep part as [t^a D]^n groups, raw rle stack only on top); (2) replace the
  concrete fallback by an end gadget: simulate only the last few active runs + end, and when the head reaches the mid
  region in D reading 1 with 010010 on its right, teleport with mid_lift (costL + g + costR) — exactly lean/Many.lean's
  mid_lift. Then no round ever touches more than the two ends.

## 15 Dec: lsim2 (wip/lsim2.py), compressed + right-end teleport — exact but not yet faster
- G keeps frozen/active runs as U groups ['U', a, cnt] = (D t^a)^cnt, expanded 2048 copies at a time near the top.
- The lifted end is any short token list after the last D (not only t^e). Rounds that are not a plain lifted round run
  the last few active runs + end concretely and teleport through the rest with mid_lift when the head is in D on the
  cell right of the mid region with 010010 on its right (several teleports per round allowed). Exact on the first
  60,000 rounds (every snapshot vs levelsim) and 51/51 logged tapes to 1.8e14.
- Found: in some rounds (births, end of a filling phase) the left sweep crosses the active runs in state C
  (cells become 001 001 ...), not D. Lean's mid_lift covers only the D sweep. Those rounds now run concretely with A
  expanded; at the end of G2's filling (273,762 active runs) that single round takes minutes, and the code then
  stalls in top_round retries. Fix needed: a C-sweep lifting lemma (Lean, like left_mid/right_mid), or an exact
  "cross identical copies" macro in the simulator for repeated blocks in either direction.
- Fixed in lsim2: block_jump margin used 4*P*(-de) instead of 4*(-de) (made block jumps never fire in long sweeps).
  The same bug is in wip/lsim.py (the version that reached 5.8e17).

## 16 Dec: lsim3 (wip/lsim3.py) — 1.04e29 steps, no halt
- Exact repeated-block macro: tape entries may be groups ['U', a, n] = (D t^a)^n or ['*', items, n] (n copies of a
  raw block). When the head reads a group, one copy is simulated alone; if the head leaves it on the far side in the
  state it entered, all n copies are crossed at once (exact: identical copies, same entry state). Results are turned
  back into U groups (also rotated copies t^x D t^y). This handles the state-A left sweep and state-C right sweep of
  birth rounds (3a+23 and 5a+35 steps per block), which mid_lift does not cover.
- No needless expansions (gadget and lift work with groups; cycle jumps allow groups in the window with their counts
  as variables; block jumps allow group counts below the window to change linearly).
- Checks: every snapshot of the first 60,000 rounds vs levelsim; 115/115 logged levelsim tapes it landed on, up to
  4.2e16 steps; same tapes with and without block jumps at 5 checkpoints over 1.5M rounds from 4.3e16.
- Run from blank tape: 1.04e29 steps (2.56e14 rounds) in about 3 minutes, no halt; then a phase where the jumps don't
  fire (kA grows by ~3 per 30 s). State: wip/lsim3_state_1e29.pkl. Tape there:
  1 0 t^3 1 1 [D t^13]x2646940969231 ... [D t^7247924804691]x12 D t^10147094755316 D t^40814168543411
  (levels up to 7.2e12; beyond 4.2e16 the run rests on the trusted cycle/block jumps).

## 16 Dec (later): lsim3 past 1e29
- The crawl after 1.04e29 was a bug, not tape behaviour: macro() and gadget() capped the copy simulation at 1e7
  machine *steps*; crossing one copy of D t^7247924804691 in state C takes 2.17e13 steps, so the macro gave up and
  every copy was stepped raw. Caps are now on loop iterations. lsim3.py 60000 still 0 mismatches vs levelsim.
- From the 1.04e29 state: 5 min wall → 2.89e74 steps, round 1.09e37, no halt. Level blocks keep the L→5L−14
  ladder (13, 51, 241, …, up to ~8.6e28 wide blocks) with counts up to 2.4e35. State: wip/lsim3_state_2e74.pkl
  (driver wip/go2.py: `python3 go2.py SECONDS in.pkl out.pkl`). Beyond 4.2e16 rests on trusted cycle/block jumps.
- 9 more min → 3.53e75 steps (round 3.9e37), no halt; state wip/lsim3_state_3e75.pkl. Progress is now linear again
  (~8e33 rounds of the filling phase per 30 s against counts ~1e35): the next level needs one more layer of
  acceleration (jumps over block jumps). Stopped here; better spent on the generation map in closed form.
