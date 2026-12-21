# Front moves and macro screen (8 Dec 2026, thread "Prove counter-of-counters rules")

Repo branch claude/project-thread-sw5rvp, 1 local commit (queued as merge-train/incoming/counter-of-counters-groups.patch):
Pass.lean (pass_sound), Front.lean (core_sound, front_W, front_run), py/group_pass.py, py/group_macro.py.

## Old tape after an overflow (874,896,317)
Overflow 1: leftmost g=1.4, pre = all other groups -> gs=[1.1], Y = '0100100101' + CvL(old)[4:].
Overflow 2 (immediately, 1.1 leftmost): gs=[], Y = '00101010010' + CvL(old) (full), old = groups in reading order.
cv(p,q) = (01)^p + (010010)^(q/3) if q%3==0 else (01)^p 0 (010010)^(q//3) 010.

## Front state = h + D(g) + CvL(rest), D(g) = cv(g)[4:]  (p>=2)
h0='0101010' (steady: with g=W -> +W, next), h1='0'.  RA move results (fm.py), independent of the groups
(only touches the final 11 of the nearest group):
- h0+D(W) -> +W, h0, eat     - h0+D(2.3) -> +2.3 2.1 (19 st), h1, eat   (as listed in fm.py output)
- h0+D(2.5) -> +W 5.1, h1, eat - h0+D(4.3) -> +2.3, then '0010010'+cv(next) (kept)
- '0010010'+cv(g) -> +4.1, h1+D(g), eat ...
- h1+D(W) -> no groups, '0101010100010'+..., h1+D(4.3) -> '0101001001001010010', h1+D(3.3) -> '01010001001010010'
Eend moves (E-turn at a front group p.1) handle the rest; see exc2.out for the full event list of the excursion.
Parametric (p general) runs need case splits / crossing lemmas (symtm NeedSplit on (01)^p).

## Screens
- screen.py seed 2: 600 random small counters (alphabet 2.1 2.3 2.5 3.4 4.3, W runs 0..3), 3000 macro passes,
  2..9+ overflows each: no halt, no stuck.  (471 s)
- screen2.py seed 3: 150 tapes x 8000 passes, up to 11 overflows, no halt/stuck; 66 group types, max p 11, q 12
  (census_seed3.txt): group values grow with nesting, so a closed set must be parametric in p.
- fid.py: macro model vs plain cell simulation on random tapes: seed 1 (5 tapes, 1995 frames), seed 7 (40 tapes,
  15,960 B-at-right frames) all found in order.

## Next
Closed set: regular language over groups (digits between W runs) for normal frames + excursion frames
(gs, h, old groups); check closure in Python with core (rational transduction) + end-move table + overflow;
then Lean.  Halting odds: heuristic from screens.

## Later on 8 Dec
- lean/Counter.lean (in queued patch): Good invariant, pass_total, no_halt_until_overflow. ALL CHECKED.
- Overflow = two local moves (any R): `0^inf 01 (111111)^i 11111111 B> 001 R` -> `0^inf 01 11 B> 001 (010010)^(i+1) R`
  (30i+30 steps); `0^inf 01 11 B> 001 R` -> `0^inf B> 001 00101 R` (7). Then bounce = EE(1,blank).
- explore2.py (cell NFA + symbolic runs, no nesting): from the post-overflow front, closes in 15 states / 154 edges,
  no halt, all new groups strong (one-level excursion over ANY old tape of good passing groups).
- explore3.py (token chunks + nested overflows): blows up. Nested overflow = overflow while the front is still in
  the old tape, so the next old tape embeds an unfinished front word u (NEST). Tiny nested words (e.g. '0') make
  every move branch over chains of them. Normal-end states (u = (01)^k blank) are now terminal (back to Frame).
  Ideas: (1) prove nested overflows impossible?? (race: new counter with j digits vs W run ~2^j before next old
  digit, unclear); (2) represent nested words as a token class so a nested remainder is itself tokens: check
  whether u R for reachable (u, ss) is always  `0` + token-suffix ... ; (3) cap depth and look at which moves read
  across a nested boundary.
- 13:40: explore3 with DEPTH 4 and 5 did not finish in 15 min (no output). Branching per touch: S has 2 token
  chunks + all nested words; each branch restarts the symbolic run from scratch.
  Plan: (a) incremental runs: keep the symtm Config at the TouchContext point and resume it after appending a
  chunk (copy config) instead of rerunning; (b) profile which states blow up; (c) treat nested words as few
  shapes (N1 0 Z6^+ ->S, N2 0 (01)^v ->T4, N3 00010 Z6^v ->S, N4 0 ->tail) and forbid two nested words in a row
  unless justified (pre may be empty only if gs had one group).
- 14:10: explore4.py (run-aware chains, epsilon copies) still stalls in round 2. Cause: nested word u='0' with
  after-set containing S lets '0' repeat at token boundaries (0 0 0 ...), no pruning; removing it alone did not
  help (still > 8 min). Random screen (screen3.py seed 5, 200 tapes x 3000 passes): overflows 487 normal,
  152 NESTED (mid-excursion), 527 follow-ups (1.1 right after 1.(3i+4)). So nesting is real and common.
  Next idea: learn the nested front words from the macro screen (decompose Y at NESTED overflows into
  prefix + converted groups), generalize to a small grammar, then check closure with explore2-style runs
  restricted to that grammar (nested words only after >= 1 token, bounded nesting depth first).
- 14:25: screen4.py: front-word heads at NESTED overflows are mostly known front states (h0+D(g), h1+D(g)) and
  Z6-prefixed words right after an overflow. explore5.py fixes 5 nested chunk shapes (not two in a row): no
  blow-up in branching any more, but EE(P) states appear with P = 15 and growing, at front words
  `0 (01)^v blank` (end of the old tape preceded by a lone 0). Needed next: EE with symbolic P (left (01)^P as a
  repeat) or a proof that P stays bounded there; and `0 (01)^n blank` should probably count as a normal end.
- 14:40: explore5 with symbolic large P (PBIG=9): 39 states but 80k bad: (a) RA with u='00101' (over-approx
  artifact: RA right after an overflow is not reachable, the bounce is); (b) RA moves over '0' + tokens read
  without bound: the C-state sweep restores converted tokens one by one (as ret_list does in a normal pass), so
  a cell-level move is the wrong unit there. Conclusion: the excursion explorer has to work on tokens, using the
  proved one-group lemmas (carry_one, ret_one, ...) as macro moves and running symtm only for the local front
  moves. That is the next design (abstract interpreter over token sequences with a front pointer).
- 15:00: explore6.py = explore4 with incremental symbolic runs (snapshot before each move, resume after
  appending the read cells) -- round 1 identical (22 states, 5 nested words); round 2 still stalls: the move
  RA (0,)@S reads 40+ cells into chains of embedded fronts ('0' then '00010 Z6..' then ...), branching 2x per
  cell. Analysis: a nested overflow can happen at ANY front state (the counter is independent of the front:
  leftmost group goes 1.2 -> 1.3 -> 1.4 each time a carry reaches the left end, the 3rd time overflows), so
  every front word can get frozen, and a frozen '0' at a boundary can in principle chain. The head then sweeps
  right through chains of frozen words. Needed: understand a frozen front in group terms (what it converts back
  to when the inner front reaches it) or a crossing rule for sweeps over frozen units. Possibly simpler first:
  restrict to nesting depth 1 (frozen words never adjacent) and get a closed set for that case.
- 16:30 (frozen.py 5 120 3000): 25 kinds of arrival of an inner front at a frozen outer front word. Most are
  h0+D(g) words eaten by 4 cells ('0|0101...'), or '0010010'-words eaten by 10; several frozen words are the fresh
  post-overflow word itself (eaten to the blank). Y never contains '11' or '0000' (ygram2.py; 6-grams listed there),
  k-grams for k>=8 keep growing slowly (ygram.py).
- 16:50 ctl/pctl.py, pctl2.py: generic CTL with counting automata (window K + leading periodic-run lengths for
  periods 2/3/6, exact up to C then mod 6). The left automaton closes (430-630 states) but the right side grows
  without end and halts leak (trace.py prints a spurious path). Generic automata are not enough; the right
  language needs the front/frozen-word structure.
- 17:30 RIGHT-TAPE GRAMMAR (chunks.py, hset.py; 60 tapes x 2000 passes, 0 mismatches): with orig = Y right after
  the last overflow = PC . Y_ovf (PC = overflow prefix + converted counter), every frame has
  Y = h . suffix(orig), h in H = {'', 01, 0101010, 0, 0101, 010101010, 01010}, and recursively
  Y = h . PCsuf . (F . PC)* . E  or  h . Fsuf . PC . (F . PC)* . E,  F in {01, 0101, 0101010, 010101010, 0}
  (the frozen front words; '01'/'0101' are mostly the normal end (01)^k growing). F is never directly followed by F.
  Moves read at most ~15 cells except whole Z6 runs (reach.py), so far sweeps in explorers were over-approx artifacts.
- 17:45 ctl/gctl.py: CTL search with states (window K, residual set of a tape grammar for the cells beyond);
  g1.py: grammar = 0^inf counter(groups with run counts) R-region(no 11, no 0000); right far part must be R-region.
  K=6/9, from blank or from step 2e5: violations (11 pushed past the right window) after 35-145 rounds; windows
  lose the left/right correlation. Not closing; the explorer route (frames + proven pass) looks better.
- 18:30 explore7.py = explore2 + product with a checked "no 11 / no 0000" automaton on the old tape (reframe() and
  chain_ok() check that the invariant survives each move and each freeze; nothing assumed). Round 1: 22 frames,
  5 nested words, 1 chain violation: frozen u = 0 0 0 1 0 Z6^v landing at Zend (PC end z=1 + '000' = 4 zeros:
  this u is never frozen in reality? check), 45 'bad-groups' = stops where the nearest pushed group is p.0
  ((01)^k with no 11): stop2 stops at B-with-001 moments that the macro model does not count as CS frames. Fix
  stop2 to require q>=1 for the nearest pushed group (continue the run otherwise). Round 2 stalls as before.
  NEXT: (1) fix stop2; (2) profile round 2 (which move blows up), print per-move timing (now on stderr).
- 19:30 explore7.py progress (all scripts copied to front/: sweep.py z4.py chunks.py hset.py reach.py frozen.py):
  * Branching blow-up cause: sweeps. With an extra frozen '0' (Y = 0 0 tokens...) the RA move sweeps right through
    ALL tokens to the blank (sweep.py: '00'+tokens -> 47-53 steps, normal end), so path enumeration explodes.
    Fix in explore7: SW frames = memo points at every touch of the unknown right part: (TM state, left window =
    cells since the last-but-one complete group, blank flag), u=(), ss. Groups dropped from the window are checked
    strong. Chain repeats entered only symbolically (add_chain2 registers RUNSTART). 'ST' start = token required.
  * With ZMAX=3 and windows of the last group only: NEST stabilises at 7 frozen words after 3 rounds (~250 frames),
    remaining problems: 'touch L' (window too small -> now 2 groups), long (11) windows (widening), a reframe
    violation at the second start (fixed by ST), and chain_ok violation for frozen '0' landing mid-token at T4
    (h1 + D(W) frozen after a PC end with z=1 would give 0000; z4.py: 450k frames of 150 tapes never show 0000,
    so either h1+D(W) is never frozen or it is rare; ZMAX env var allows testing 4).
  * Current blocker: windows accumulate (11)^r repeats from Z6 runs ((11)^r105 1 (11)^r107+1 ...): need to merge
    adjacent repeats while keeping q mod 3 (use (111111)^n + remainder, split the Z6 count mod 3 when needed).
- 20:30 explore7.py now reaches a fixpoint: ZMAX=3, 13 frozen words, ~2000 frames, 5 rounds in < 10 min. Fixes:
  norm_window (runs of 1s merged and split by length mod 6, (01)-runs by count mod 3; repeats need >= 1 copy,
  zero-copy is a separate branch: zero-min repeats hung symtm at C level), per-move 20 s alarm, 'start' lines on
  stderr. Remaining bad/viol (counts at fixpoint: bad 1388, viol 1826), all look like over-approximation:
  (a) 'touch L' at SW windows (0,) / (0,1): window keeps only one group when only one boundary is found;
  (b) 'touch R' at depth 30 reading explicit (01)^k tails: widen explicit 01-runs in u during reading / let try_sw
      accept compressible long windows;
  (c) reframe violations from u = 0 (01)^v with v >= 0: the v = 0 variant puts '0' before a rest that may start
      with 3 zeros. Either split v = 0 / v >= 1 at the source or carry z through repeats exactly.
  NEXT: fix (a)-(c), then look at what is left; goal = 0 bad, 0 viol, no halt.
- 21:40 explore7 round 1 now CLEAN except 3 freeze checks: 854 frames, bad 0, no halt. Changes: stop3 rejects a
  CS stop whose nearest pushed cells end '01' (q = 0), next_kinds2 (OVF only if every visible pushed group passes;
  C-turn / E-turn / leftmost-1.(3k+1) handled as in core), window run merging with min count capped at 2.
  The 3 violations are freezes that would put 0000 on the old tape: frozen '0' before a rest at T4 (h1 + D(W)),
  frozen '00010' / '00010 Z6^v' after a PC end. Their sources (/tmp/e7c.py) are SW sweeps that pushed one big group
  (01)^6..7 (11)^8..12 and then stopped with front word '0'. Suspect over-approximation from frozen-'0' chains
  (FF chains '0' '0' let an RA move sweep all tokens, sweep.py). NEXT: diagnostic = record the real front words
  and pushed groups at CS frames in macro runs and compare with explorer frames; or try ZMAX=4 to see if it closes.
- 19:50 UTC (9 Dec log time is UTC from here). ZMAX=4: round 1 fully clean (854 frames, 12 frozen words, 0 bad,
  0 viol). Round 2 (run7.py, local, 261 s after fixes): 734 frames, 31 frozen words, bad 960, viol 24, 12 timeouts
  (e7_zmax4_round2.txt). Fixes on the way: try_sw unrolls trailing repeats to find two explicit group boundaries
  ('11|0'), window run compression capped (explicit <= 11 ones / <= 5 pairs + repeat), rotate_reps, TimeoutError is
  re-raised in run_move2 (it was swallowed by 'except Exception', so later branches ran without an alarm),
  max_moves 20000. Long job 'explore7-fixpoint' stopped (old code).
  ROUND 2 SHOWS A 'halt': EE(3,ctx) with front word u = 1 0 0 1 0 (Y starting with 1 right after 001 => D reads 11).
  Real Y always starts with 0, so u = 1... must come from over-approximation (ZMAX=4 admits 0000 words, new frozen
  words with 0000) or a missing check: reframe must also reject uo starting with 1. NEXT: add that check (sound:
  Y after 001 starting with 1 is exactly a halt), trace which move produces it; compare ZMAX=3 round 2.
- 20:15 UTC: with the 'Y must not start with 1' check and the new try_sw, ZMAX=3: round 1 = 102 frames, bad 3,
  viol 4; round 2 = 544 frames, 29 frozen words, bad 1722, viol 706 (ck3/round2.txt copied to e7_zmax3_round2.txt).
  The second round (frozen chains in the old-tape NFA) floods the explorer with junk: chains land in sets of NFA
  states that admit far more than the real continuations. Conclusion: chains landing in raw `ss` sets is too coarse.
  Design for next session: give each frozen word its own copy of the token NFA ("layer" states), i.e. the old-tape
  language as Y = h . PCsuf . (F . PC)* . E with F from a finite list and PC a fresh token language, instead of
  landing chains into whatever states the frame happened to have.
- 21:05 UTC: BASEONLY test (land frozen chains only in plain token states): round 2 identical (544 frames, bad
  1722, viol 706), so chain-in-chain landings are not the cause. Round-2 frozen words include long front-written
  prefixes such as (01)^{v+3} 0 (101010)^w 1 (01)^x ... (normal-end (01)^e growth glued to front words), and the
  'touch L' windows (0,)/(0,1) still occur. Next ideas: (1) treat the normal end (01)^e as its own token class E so
  front words never absorb it; (2) in try_sw fall back to branching instead of a one-group window; (3) check the
  round-2 frames against real macro runs (record real (kind, Y prefix) pairs) before fixing more. Paused here.
- 22:30 UTC: ETAIL (tape end (01)^e _ split off as token state ET): round 1 CLEAN with ZMAX=4: 6,056 frames, 10 frozen
  words, 0 bad, 0 viol (job explore7-etail, gen 0). With ZMAX=3 the same 3 freeze checks fail (0000). Round 2 was
  dominated by 20 s timeouts on SW frames with huge windows; try_sw now finds group boundaries through repeats
  (lastcells/firstcell), takes the second-nearest boundary or gives up (branch), whole-window fallback only when
  no boundary and <= 40 items. New round 1: 947 frames clean; round 2 still has timeouts on SW windows like
  (01)^4 (010111)^r 0101 11 with ss {Zend}/{B1}: try_sw then returns None and the move branches to depth 30.
  NEXT: when try_sw fails because strong_ok rejects the cut, cut at the nearest boundary instead of branching;
  log why try_sw fails on those frames. Banked to merge train: counter-of-counters-old-tape.patch.
- 23:55 UTC: (1) zero-minimum repeats inside SW windows hung symtm (the 22:30 timeouts, e.g. (01)^4 (010111)^r 0101 11
  with r >= 0): norm_window now passes every window through split0. Round 1 still clean (971 frames).
  (2) Round 2 still floods: 45k-90k SW frames in 9 min, few EE/RA/OVF (e.g. 32 EE vs 9.9k SW). SW frames feed on
  themselves: from an SW frame the move branches char by char into Y (depth <= 30), every prefix yields a new
  2-group window, so windows of every length up to 40 appear (4850 distinct windows in 7834 SW frames). Tried, all
  still flood: ONEX/PAIRX/ONEMIN (coarser explicit runs), SW1 (one-group windows: fixpoint in 7 rounds but 'touch L'
  bads and 600 viols, unsound shortcut), LAYER=1 (frozen chains land in token start S, the screened layer language),
  SWMERGE=1 (one SW frame per window, ss unioned). Flags kept in explore7.py, all default off.
  Diagnosis: the char-by-char branching into Y is the wrong granularity. NEXT: branch into Y by tokens (P01 runs via
  prep/RUNSTART, Z6 blocks) so the window's right part stays symbolic, and cut windows at the boundary nearest the
  head with the earlier group abstracted to its class (p in {1,2,3+r}, q in {0,1,2+r mod 3}).
- 00:00 UTC (9 Dec): ABS=1 (try_sw keeps only the nearest group exactly; everything left of the nearest boundary
  becomes one abstract strong group (01)^{2|2+a} (11)^{1|1+b}; NeedSplit on a window variable splits the window into
  two SW frames). Round 2 now finishes: 33k frames, 103 s, 0 timeouts, but 153 bad / 503 viol.
  Traced one round-2 'halt' (parent tracking, PARENT dict) to an UNSOUND cover in norm_window: residue blocks emitted
  the bare explicit run [0,1]*c0 even when c0 < the run's minimum (e.g. (01)^3 standing for (01)^{>=12}), giving
  q = 0 windows. Fixed: the bare block is emitted only if c0 >= minimum (ones and pairs). After the fix rounds 1-4:
  1515 / 33307 / 47031 / 62220 frames, bad 0 / 153 / 205 / 523, viol 0 / 503 / 12601 / 14030 (no fixpoint in 9 min).
  NEXT: trace the remaining round-2 halts and the viol classes with tr.py-style parent chains (script pattern:
  rerun rounds in-process with PYTHONHASHSEED=0, pick the shortest bad, walk PARENT).
- 00:25 UTC (9 Dec): ABSC=1: the group left of the nearest boundary is replaced by class representatives
  (p in {2,3,4,>=5 mod 3}, q in {1,2,3,>=4 mod 3}) instead of one generic strong group (that generic group admitted
  q=1 next to the head and caused spurious halts). LAYER=1 fixed: chains now land in S_BASE, a copy of the token
  start WITHOUT chain entries (landing in S let a frozen word follow another directly; the screen says that never
  happens). Result, LAYER=1 ABS=1 ABSC=1 ZMAX=4 ETAIL=1: FIXPOINT after round 2, 23,944 frames, 15 frozen words,
  0 bad (no halts, no errors, no timeouts), 152 viol (e7_layer_abs_zmax4_fixpoint.txt). ZMAX=3: fixpoint, 0 bad,
  366 viol (e7_layer_abs_zmax3_fixpoint.txt). Rounds take 16 s.
  Remaining viols (ZMAX=4): reframe rejects where a frame reads inside a frozen word '0 0 0 1 0' that starts right
  after a Zend token end (z=1, so 0000), e.g. SW B (..11 (01)^4) u=(0) -> uo=(01)^3 then '1' would follow (11).
  Chains start at both S and Zend; the real context before '00010' is probably only S ending in 1 (screen: inner
  zero runs <= 3). NEXT: check in old_tape_screen data which token end precedes each frozen word; start each chain
  only from those ends; rerun.
- 00:35 UTC (9 Dec, referred to as 01:15 in one check-in): screen tally (ots_ctx.py, seed 3, 60 tapes x 2000 passes): every frozen word F is preceded by a
  Z6 token end ('010010' 3786x, '0010' 42x), never by S. CHAINZ=1 (chains start at Zend only): FIXPOINT,
  17,071 frames, 15 frozen words, 0 bad, 79 viol, 10 s per round (e7_chainz_fixpoint.txt).
  All remaining viols: frames reading inside the explorer-only frozen words '00010' and '(01)^{v+2} 00010' (after a
  Zend, so a run 0000 and z=4), plus one chain viol for F='0'. The screen never shows Y with 4 zeros, and its front
  words at overflow are {'',01,0101,0101010,010101010,0,01010}; Y at overflow starts '0100100101' (156x), '_' (76x),
  '0101_', '0101010100', '0101010010', '0101010001', '0010010010'. NEXT: align the explorer's u framing (after the
  '001' stop marker) with the screen's h, find which RA/OVF frame freezes '00010', and check it against a concrete
  macro run (is it reachable at all?).
  Flags for the current best run: ZMAX=4 ETAIL=1 LAYER=1 ABS=1 ABSC=1 CHAINZ=1.
- 00:55 UTC (9 Dec): '00010' is frozen in round 1 via EE1 -> RA(0) -> SW... -> RA(01010,T4) -> SW F (0101 1111 01, T4)
  reading Z6^+ -> OVF with front 00010, after Zend (tr3.py). Real machine check (real_prefixes.py: plain TM from
  blank, 3e7 steps, at every 'B, 11 left, 001 right' moment record the 10 cells after 001): prefixes starting
  '00010' DO occur (10x: 0001001010, 0001001001, 000100) and '0100001001' (a run of FOUR zeros inside Y) occurs once.
  So ZMAX=4 is needed and the macro screen (5 group shapes) under-samples; the screen-only claims 'inner zero runs
  <= 3' and the F list are not complete. The 79 remaining viols may therefore be real paths where the invariant
  check is too strict, or over-approximation; decide per frame with concrete instances. NEXT: extend
  real_prefixes.py to log concrete (window of the nearest 2 groups, state, Y prefix) at each SW/RA-like moment and
  match the viol frames against it.
- 01:00 UTC (9 Dec): correction to 00:55. real_runs.py (plain TM, 3e7 steps, every 7th excursion moment, whole Y
  right of the 001 marker): Y never contains 11 and its longest inner zero run is 3 (224,697 moments with 2, 156
  with 3, never 4). The rare '00010...' / '0100001001' prefixes in real_prefixes.py came from the crude marker test
  (cells outside a real excursion), not from Y. So the real invariant is ZMAX=3, as the screen said.
  ZMAX=3 CHAINZ=1 LAYER=1 ABS=1 ABSC=1 ETAIL=1: fixpoint, 16,325 frames, 0 bad, 186 viol (e7_chainz_zmax3_fixpoint.txt).
  Round 1 alone has 4 viols, all freeze checks: F='0' after Zend with continuation T4 or E0 (zeros 1+1+lead0),
  F='00010' and '00010 Z6^+' after Zend (0000). NEXT: settle these 4 by hand: is the explorer's freeze of '00010'
  real (find a concrete run with that overflow), and what really follows F='0' (T4 continuation too loose?).
  01:05: chain viol F='0' + T4: T4 (after a token's (01)^2) admits the B branch '0 (Z6)* 010', so T4 can continue
  '00...': Z6 end '0' + F '0' + '00' = 0000. Real Y never has that, so either the B branch never follows a frozen
  '0', or the freeze of '0' with continuation T4 is itself spurious. NEXT: in a concrete macro or plain-TM run,
  record at each overflow the front word and the next 12 cells of old Y, and compare with the explorer's OVF frames
  (u='0' with T4; u='00010' with Zend).
- 01:10 UTC (9 Dec): plain-TM overflow probes (real3.py / real5.py, 6e7 steps; 'overflow' = tape grows on the left,
  crude). Last Y prefix before a left growth: 01000100100101 (4x), 01001010101010 (4x), 01001001010010,
  01001001010100, 010, 0100101. So real Y right after the 001 marker does start '01 00010 010010 ...', i.e. the
  explorer's front '00010' followed by Z6 (Zend) is consistent with reality (the explorer's u starts after '00101').
  Post-overflow Y samples contain only zero runs <= 3, e.g. 0010001001001010010. The crude probe cannot tell which
  new PC precedes the frozen word; the 4 round-1 chain viols need the macro model (group_macro.py) instrumented at
  overflow with the explorer's framing. NEXT: in group_macro, at every overflow print (front u in explorer
  framing, the PC written before it, the next 12 cells of old Y) and check the 4 viols.
- 01:20 UTC (9 Dec): HALTING GROUP TAPES EXIST. halt_probe.py (group_macro with random group lists, p 2..6,
  q in {1,3,4,5,7,10}, plus (2,2) fillers): 13 of 150 tapes halt. Confirmed with the plain TM (conc_halt.py): the
  CS frame  blank (01)^2(11)^2 (01)^2(11)^2 (01)^3(11)^5 (01)^2(11)^2 (01)^2(11)^10 001, head on the first 0 of 001
  in state B  HALTS after 9,675 steps. Macro trace: two overflows (pass 41, 42) leave a leftmost (1,3) group, then
  Eend moves at passes 45-48 build Y = 00010..., 00101000..., 0000 1001... (a run of FOUR zeros), and the 'ok' end
  transition at pass 49 writes 11 into Y; D reads it and halts at pass 50.
  So the explorer's 0000 / 11 violations are the genuine halting mechanism, not over-approximation; halting
  hinges on whether such group lists are reachable from the blank tape (the old screen's 5 shapes never halt;
  the blank-tape run has never shown 0000). NEXT: (1) enumerate small group lists exhaustively and classify
  halting vs not; (2) compare with the group lists that the real run reaches (group_macro run_macro from the real
  frames); (3) the halts-iff condition is then a statement about the counter-of-counters state at overflow.
- 01:35 UTC (9 Dec): halt/hscan.c (C, plain TM from a CS frame: blank, groups farthest first, 001, B on the first 0)
  over all lists of 1-3 groups with p 1..5, q 1..7 (44,135 lists, cap 1e6 steps): results in halt/scan3_cap1e6.txt.
  Many arbitrary lists halt quickly (e.g. nearest (1,4)/(2,4)/(3,1) then almost anything), so arbitrary group lists
  are not a reachability proxy: real CS frames satisfy invariants (nearest group passes etc.). The real question is
  which lists the counter-of-counters dynamics reach from blank. NEXT: run group_macro from the real start for long
  (it matches the real run) and log the group lists at each overflow; derive the rule for the list sequence and test
  whether a halting list like (2,10),(2,2),(3,5),(2,2),(2,2) [halts in 9,675 steps] can ever arise.
- 01:25 UTC (9 Dec): halt/macro_long.py: group_macro from the real start (first B-right frame at step 1), 20,000
  passes in 70 s, no halt, Y invariant never broken (no 0000, no 11). Overflows come in PAIRS: a list with leftmost
  1.4 overflows to leftmost 1.1, the next pass overflows 1.1 to an empty list. Pairs at passes 3/4, 12/13, 25/26,
  148/149, 11888/11889 (output halt/macro_long_20000.txt). Lists before an overflow (farthest first):
    1.4 2.6 4.3 | 1.4 2.5 2.3 4.3 2.5 W1 | 1.4 2.6 3.5 3.6 W2 2.5 W3 4.3 W6 4.3 W13 2.5 W28 |
    1.4 2.5 2.3 3.5 3.3 W1 2.3 4.3 2.3 W2 4.3 W2 2.3 W2 2.5 W10 2.3 W2 4.3 W22 2.5 2.3 W47 4.3 W91 2.5 W187 4.3 W366
        4.3 W740 4.3 W1461 2.5 W2938
  The halting example's lists have no leftmost p=1 group and arise from a single overflow, so they look unreachable;
  the real double overflow always empties the list. NEXT: the rule for the list at the next overflow (W counts
  roughly double: 1461 -> 2938), then the excursion after each double overflow decides halting.
- 01:35 UTC (9 Dec, second entry): halt/macro_lead.py logs the 6 leftmost groups whenever they change
  (halt/lead_13000.txt). After each double overflow the list restarts: 1.2, 1.3 4.1, 1.3 5.x ..., then the leftmost
  goes 1.3 -> 1.4 (e.g. passes 2291 and 11900), and the 1.4 list overflows again when a carry reaches it
  (pass 11888). The second group behind the leftmost runs through 2.5/2.6 with 2.3/3.5/3.3 behind it, i.e. the
  digits of a mixed-radix counter; the W runs (2.2 blocks) double between overflows. Halting can only come from an
  overflow excursion reading the old Y (which grows with every overflow), since normal passes are proved. NEXT:
  (1) record the full list right before each overflow for many overflows (needs a faster macro: the pass count
  grows like 3, 12, 25, 148, 11888, ...; consider a symbolic counter model of the list); (2) for each overflow,
  record the excursion frames and Y prefixes, and look for the 0000 precursor (Y starting 00010 next to a Z6 end).
- 01:45 UTC (9 Dec): CORRECTION to 01:20: the halting tape found there (nearest-first 2.10 2.2 3.5 2.2 2.2) is not of
  the counter shape (README 5 Dec: digits a=2.5 b=2.1 c=3.4 d=4.3, walls 2.3/3.5, W=2.2; tapes with 2.4/3.3/2.6
  inside the body, or other non-counter groups, can halt; the counter shape never did). So it is the known
  phenomenon, not new evidence about reachability. The existing pass rules (py/pass_rules.py) are the symbolic
  counter model; no need to rebuild it.
  TOKENS=1: ABSC now replaces the group behind the nearest boundary by the counter tokens consistent with its class
  (TOKSET = digits, walls, W, 2.4 3.3 2.6 3.6 3.7 2.7 and the episode groups 5.2 6.5 6.2 7.5 2.8 2.9). Fixpoint:
  ZMAX=4: 7,010 frames, 12 frozen words, 0 bad, 36 viol, 3 s/round (e7_tokens_zmax4_fixpoint.txt);
  ZMAX=3: 6,579 frames, 0 bad, 186 viol (e7_tokens_zmax3_fixpoint.txt).
  The 36 ZMAX=4 viols are all frames reading inside the frozen word '00010' (after Zend, z=4) plus one chain viol
  for F='0'. Everything now hinges on the round-1 freeze of '00010' (and F='0' followed by T4). NEXT: map explorer
  framing to group_macro's overflow at pass 11889 (1.1 -> empty, Y = converted tape) and read off the real front
  word there; if '00010' never freezes in reality, find the over-approximation on the path EE1 -> ... -> OVF (tr3.py).
- 01:55 UTC (9 Dec): Concrete check of the explorer's second start (EE1 blank, u=00101 + ST tokens): /tmp/cfgrun
  (halt/... cfgrun.c in /tmp/dbg) shows every ST tape whose first token is (01)^4... halts in 311 steps, while the
  real Ys after a double overflow (from macro: 00101 + 0100100101..., four overflow pairs) never do. NOST=1 (drop
  that start) changes almost nothing (7,004 frames, 36 viol), so the looseness is in the token NFA itself:
  token = (01)^{>=2}(...) admits (01)-runs the real old tape never has.
  KEY STRUCTURE (halt/conv.py, conv2.py): after the double overflow, Y = 00101 + conv(counter list after the
  leftmost group, far first) + '01001' + old Y, where conv maps each group token to a fixed word (conv(W=2.2) =
  01001001; table in halt/conv_table.txt). So the old-tape language should be built as conv(counter language)
  (left part tokens, digits, walls, W runs) per layer, not the generic token NFA. NEXT: build the T NFA from
  conv images of the counter-token language (TOKSET, with W runs as loops) and rerun the explorer with it.
- 02:05 UTC (9 Dec): conv is context-free: 300 random overflow lists of 2-5 counter tokens, Y == concatenation of
  per-token words, 300/300 (halt/conv3.py). Exact first-overflow rule (group_macro.overflow, leftmost 1.4 -> 1.1):
      Y1 = conv(t_far) ... conv(t_near) . 010010 . Yold        (Yold = (01)^e _ at a normal frame)
  and the second overflow (1.1 -> empty) gives  Y2 = 00101 . Y1.  Every conv word starts with 01001001:
      conv(2.2) = conv(2.1) = 01001001;  conv(2.3) = 01001001 01;  conv(3.3) = 01001001 0101;
      conv(4.3) = 01001001 010101;  conv(2.5) = conv(2.4) = 01001001 010010;
      conv(3.4) = conv(3.5) = conv(2.6) = 01001001 01010010.
  So the old tape after a double overflow is EXACTLY  00101 (01001001 X)* 010010 (01)^e _,  X in {'', 01, 0101,
  010101, 010010, 01010010}, with the X sequence a counter word. The explorer's generic token NFA (from the screen) is
  a superset; this is the precise language for the first layer. NEXT (multi-hour refactor of explore7): replace T
  by this automaton (8-cell block 01001001 as a new rep word alongside Z6 and P01, RUNSTART entries for it), new
  STARTS = EE1 blank with u = 00101 and ss at the block start, rerun; frozen-word layers stay as chains (CHAINZ).
- 02:20 UTC (9 Dec): CONVNFA=1 (T replaced by the exact first-layer language 00101 (W8 X)* 010010 (01)^e _, W8 as a
  rep word, frozen chains start after the layer's 010010 = state 'tl', start EE1 blank u=00101 at S): fixpoint,
  ZMAX=3: 4,625 frames, 16 frozen words, 0 bad, 220 viol; ZMAX=4: 7,127 frames, 20 frozen words, 0 bad, 45 viol
  (e7_convnfa_zmax3.txt / _zmax4.txt). Still never a halt, but the viol count does not drop: the explorer's cell-level
  frames (SW windows with exact explicit cells, front words, chain landings) lose the correlation between what the
  front has consumed and what follows.
  STRATEGY CHANGE (proposed for the next session): work at the token level, as the README's excursion section
  suggests. Old Y = 00101 conv(old counter) 010010 ...; the excursion re-runs the counter behind a front and each old
  conv token turns into new digits through a fixed short episode (README: 2.3 W0 1.0 -> 5.2 -> 6.5 -> 2.3 etc.).
  So build the FRONT TABLE: for each old token X (6 conv kinds, plus W8 runs) and each front state (the last few
  new groups at the front, a finite set if the counter rules keep it finite), simulate the episode locally with
  symtm (group_macro.local-style) and record the outcome. If every entry returns to a front state in the table
  without 0000/11, the excursion cannot halt; then the remaining part is the double overflow itself (already exact,
  conv rule above). This replaces the cell-level explorer.
- 02:35 UTC (9 Dec): TOKEN-LEVEL FRONT CHECK (table/). front_check.py: every 2-group window of counter tokens (14
  incl. 1.x) x every suffix of the exact first-layer old tape up to 3 blocks (10,228 suffixes): 2,004,688 RA end
  transitions (group_macro.local, state C), no halt, no 11, no 0000. front_bfs.py: closure from the full old tapes
  00101 (W8 X)^nb 010010 (01)^e _ under RA end transitions (any 2 counter tokens) and Eend moves (P = 3..7, any 0-2
  counter tokens behind), following the new Y each time: nb<=3: 3,277 Y states, 1,982,585 moves, NO halt, NO 11, NO
  0000 (table/front_bfs_nb3_eend.txt, 4.5 min). Front words left by the moves: '', 0, 01, 0101, 01010, 0101010,
  01010101, 010101010 (the screen's h list plus 01 and 01010101); the long 'h' entries are moves that reach the
  blank end of Y (end of the excursion), where suffix matching does not apply.
  Not yet covered: overflows during an excursion (frozen words / deeper layers), windows needing more than 2 groups
  (none touched the left context here), Y with more than 3 blocks (the result is uniform in nb so far), and a
  symbolic version with W8 runs as repeat counts (needed for a proof). NEXT: (1) symbolic Y (W8^n reps) in the
  closure via symtm Rep; (2) add the in-excursion overflow (front word frozen, new layer 00101 conv 010010 in front);
  (3) then the closure is a candidate proof skeleton: finite front words x token windows x layered old tape.
- 02:50 UTC (9 Dec): HALTING ROUTE. table/front_bfs2.py adds a double overflow (lists of 0-1 counter tokens) at
  every reached old-tape state (2 layers). NB=1: 2,197 states, 869 safe overflows, 66 bad ones; bad means the new
  old tape has 0000. The bad states are exactly the Y that start with 0001 (0001, 0001001, 0001001001, 000100101,
  0001001001001, 000100100100101): Y1 = conv . 010010 . Y puts 010010 next to 0001, a run of four 0s. Following
  those tapes in the macro (table/bad_follow.py), the machine HALTS within 2-3 passes, e.g. Y = 001010100100001_
  from the empty list.
  So, conjecture (halts-iff): the machine halts iff some overflow pair starts while the remaining old tape begins
  0001 (front word '0' before a suffix starting 001), i.e. while an excursion is in progress at such a point. In
  the real run all 5 overflow pairs in 20,000 macro passes started at normal frames (Y = (01)^e _), where the
  overflow is safe. NEXT: (a) NB=2 run (in progress) to confirm the bad set stays 'Y starts 0001'; (b) when can a
  counter overflow happen mid-excursion: the new counter is built behind the front, so compare its overflow time
  with the time the front needs to reach the end; this is the halting odds question.
- 03:00 UTC (9 Dec): NB=2 closure with overflows (table/front_bfs2_nb2.txt, output line cut at 600 chars): 13,866
  states, 8,301,810 moves, 5,489 safe overflows, 462 bad = 42 states x 11 lists; every listed bad state starts 0001.
  halt/margin.py (macro from blank, 13,000 passes): overflow pairs at passes 3/4, 12/13, 25/26, 148/149,
  11888/11889. The first overflow of each pair is at a normal frame, the second is during the new excursion but at
  its very start (Y = 0100..., safe). Excursions last 4, 6, 9, 65 passes (3->7, 12->18, 25->34, 148->213); the next
  overflow came 5, 7, 114 and 11,675 passes after the excursion ended. So halting is a RACE: the machine halts iff
  a counter overflow (leftmost 1.4 reached by a carry) arrives while an excursion is still running AND the front
  stands where the remaining old tape begins 0001. Early margins were only 5 and 7 passes. The margin grows fast
  (excursion length ~ old-tape blocks, roughly doubling; overflow time ~ counter of the new digits, super-
  exponential), which is the halting-odds argument. NEXT: (1) for the excursions so far, list at which passes the
  remaining Y begins 0001 (bad points) and how close the counter was to overflow then; (2) model excursion length
  and next-overflow time per overflow pair from the pass rules; (3) heuristic odds that a future overflow lands
  inside an excursion at a bad point.
- 03:15 UTC (9 Dec): halt/margin4.py (macro from blank to pass 16,000; output halt/margin4_16000.txt). Bad points
  (remaining Y starts 0001) are COMMON inside excursions: 30 in the first 16,000 passes, e.g. 11905, 11908, ...,
  14852 in the excursion that starts at pass 11889 (still running at 16,000 with 4,094 groups). What saves the run
  is the counter: an overflow needs every group except the leftmost 1.4 to pass the carry. Closeness = number of
  non-pass groups (not counting the leftmost): minimum 2 at pass 11914, 3 at a bad point (11905); later in the
  excursion the minimum per 500 passes is 6, 7, 10, 11, 11, 10, 11, 11 (the counter grows by about one group per
  pass, so it gets safer). The danger is only at the START of each excursion, while the new counter is small.
  That start is driven by the first old tokens = the left part of the old counter (1.4 2.5 2.3 ... / 1.4 2.6 ...),
  which takes only a few forms (README: 51 left-part forms up to 3e9 steps). So a halts-iff / non-halting argument
  reduces to a FINITE check: for each left-part form of the old counter, run the excursion start until the new
  counter has enough non-pass groups that no overflow can happen before the front passes the next bad point.
  NEXT: enumerate the left-part forms (pass_rules / README list), build the old tape for each with a generic tail,
  run the excursion start in the macro and record the minimum non-pass count at bad points.
- 03:30 UTC (9 Dec): halt/leftscan.py: random overflow-shaped tapes (leftmost 1.4, every other group passes the
  carry: left groups from 2.5 2.6 2.3 3.5 3.3 3.6 4.3, body a/d/walls with doubling W runs, end _ or 0101_), double
  overflow + the whole excursion in the macro. Seeds 1-2: 20 of 210 tapes HALT, and every halting tape has a group
  other than 2.5/2.6 right after the leftmost 1.4 (2.3, 3.3, 3.6, 4.3). Confirmed on the plain TM (hscan): nearest-
  first 2.2 2.2 3.5 2.2 2.3 3.5 3.6 4.3 1.4 (i.e. 1.4 4.3 3.6 3.5 2.3 W1 3.5 W2) halts after 975 steps.
  With the group after 1.4 restricted to 2.5 or 2.6 (REAL flag): 200 of 200 tapes finish their excursion, closest
  approach 2 non-pass groups at a bad point. In the real run (halt/lead_13000.txt) the group after a leftmost 1.4 is
  always 2.5 (9x) or 2.6 (12x), apart from the very start (W1).
  CONJECTURE (halts-iff, sharper): the machine halts iff some overflow happens with a group other than 2.5/2.6
  right after the leftmost 1.4 (then the excursion start overflows again at a 0001 point). So non-halting reduces to
  the left-part invariant 'the group after the leftmost 1.4 is a or 2.6', which is a statement about the finitely
  many left-part moves (README pass-rules section: 2.4/3.3 binary digit, 3.6/3.7 fused b). NEXT: list the left-part
  moves (carries reaching the left part) from pass_rules.py / the real run and check the invariant is closed.
- 03:55 UTC (9 Dec): real run to 3e9 steps (/tmp/tmrun ... at B R, 22,620 B-right frames; halt/realleft.py,
  table halt/realleft_3e9.txt): the 4 farthest groups take only 21 forms; the group after a leftmost 1.4 is 2.6
  (10,928 frames) or 2.5 (9,602), W1 once at step 113. The slot group is in the left part, which a carry reaches only
  in the rare bursts; since 2.5 (a) and 2.6 both pass the carry, a carry reaching the slot always continues to the
  leftmost 1.4 = an overflow. So the slot can only change through a double overflow + excursion, which rebuilds the
  left part (1.2, 1.3 x, ..., 1.4 2.5/2.6) from the old tape's first tokens = conv of the old left part.
  PROOF PLAN (halts-iff): (1) excursion moves never halt except via an overflow at a 0001 point (token closure,
  02:35/02:50); (2) during an excursion the counter can only overflow at the start, and the start is a function of
  the old left part (finitely many forms) — finite check; (3) the rebuilt left part again has 2.5/2.6 after 1.4 —
  finite check over the same forms. leftscan REAL: 200/200 tapes with 2.5/2.6 in the slot finish their excursion.
  NEXT: make (2)+(3) exact: for each real overflow form (all groups pass: 1.4 2.6 3.5 3.6 ..., 1.4 2.5 2.3 3.5 ...)
  with a SYMBOLIC body (any word of a, d, walls, W runs), run the excursion start until the new counter has >= k
  non-pass groups and record the rebuilt left part; prove that the rest of the excursion cannot overflow.
- 04:00 UTC (9 Dec): leftscan.py EXACT (the 4 real overflow left forms 1.4 2.6 4.3 / 1.4 2.5 2.3 4.3 /
  1.4 2.6 3.5 3.6 / 1.4 2.5 2.3 3.5 3.3, random pass bodies with doubling W runs, end _ or 0101_; seed 7): 150/150
  excursions finish, no halt. Left part at the end of the excursion: 1.3 6.8 2.3 x (62), 1.3 5.2 3.5 x / 2.1 3.2
  (68), 1.4 2.5 2.3 x (11), 1.4 2.6 2.1 x (7), 1.3 5.1 6.2 3.2 (1): the same family as the real run
  (realleft_3e9.txt: 1.3 6.8 2.3 -> 1.4 2.5 2.3; 1.3 5.2 3.5 -> 1.4 2.6 ...). One new form: 1.3 5.1 6.2.
  NEXT: (a) the 1.3 -> 1.4 step for each 1.3 form (which slot group results), incl. 1.3 5.1 6.2; (b) write the
  halts-iff picture up (front/HALTS_IFF.md) with the evidence so far; (c) symbolic body.
- 04:15 UTC (9 Dec): (a) halt/onethree.py (seeds 1-2, 80 random bodies per form): 1.3 6.8 2.3 and 1.3 5.1 6.2 3.2
  -> 1.4 2.6 2.1; 1.3 5.2 3.5 and 1.3 5.2 2.1 3.2 -> 1.4 2.5 2.3, independent of body. halt/leftstab.py (EXACT, seed
  11, 120 excursions, halt/leftstab_s11.txt): far-3 of the new counter runs through ONE chain:
  1.1 -> '' -> 1.2 -> 1.3 4.1 -> {old slot 2.5: 1.3 5.1 5.1 -> 1.3 5.1 6.2 -> 1.3 6.8 2.3 -> 1.4 2.6 2.1 (68)}
  / {old slot 2.6: 1.3 5.2 2.1 -> 1.3 5.2 3.5 -> 1.4 2.5 2.3 (52)}. Slot alternates 2.5 <-> 2.6. Late changes
  (up to pass 396/503) are just carries reaching the left part. (b) front/HALTS_IFF.md written.
  NEXT: exact local check of each chain transition (carry arriving from a passing group into each chain state,
  using group_macro core on the left part with a symbolic 'carry-in'), then the small-counter start (1.1..1.3 4.1)
  with symbolic Y tokens = conv words of the old left form.
- 04:40 UTC (9 Dec): halt/chainstep.py + halt/farwin.py. The far end of the counter changes only through the
  proved pass core (Rs / MRs / E / C), so a far window of K groups evolves EXACTLY under core as long as the
  near-end local step does not reach it; the only unknown is the group just outside the window when an E-turn
  fires at the window's nearest group -> over-approximated by ANY passing group of the core-closed alphabet A
  (90 groups, p<=9, q<=12). Seeds = the 50 far-6 windows at excursion end from leftstab EXACT (seed 11,
  halt/farwin_seed_exend.txt). Result (halt/farwin_exend.txt): K=3,4,5,6 -> 31/116/616/5004 window states, no stuck,
  every window overflow has slot 2.5 or 2.6, 0 bad overflows. So from the excursion end to the next overflow the
  slot invariant holds for ANY body (given the near end does not touch the far window).
  Why: leftmost 1.3 passes, so a full carry makes 1.3 -> 1.4 (MRs(.,1)) and the 2nd group (5.x / 6.x) -> Rs = 2.5/2.6;
  after that a carry reaching the slot always overflows. Seeding with ALL '1.3 {5.1,5.2,6.8} g3' (any g3 in A)
  gives bad overflows (halt/farwin_second.txt: third groups with p=9/10 -> 6.12 / 7.3 -> slot 2.7/2.8), so the
  third group's class matters and the excursion-end windows must come from an exact excursion-start check.
  REMAINING GAPS: (i) excursion-end windows exhaustive (symbolic excursion start from the 4 overflow left forms);
  (ii) near-end local step reaching the far window when the counter is short (min length 4 at excursion end);
  (iii) step 1 (token closure); (iv) Lean.
- 05:10 UTC (9 Dec): halt/exstart.py (excursion start, per-pass 'reach' of the non-core step; seed = far-6 window
  right after the last pass whose reach came within 6 groups of the far end). WIDE body set incl. 4.2/3.2/5.3
  (seed 21, 150 tapes): 1 HALT, with slot 2.6: far-first 2.6 4.3 4.2 W1 4.3 W2 4.2 W5 2.6 W11 4.2 W20 2.3 W42 3.5
  W258 3.2 W343, leftmost 1.4, Y blank. CONFIRMED on the plain TM: halt/hscan2.c (hscan with big buffers; the old
  hscan.c silently truncates lines > 4096 chars / 128 groups!) -> HALT after 23,271 steps. Route: excursion pass 29
  Y = 0000 1001..., state E reads 1. So the slot conjecture is FALSE for arbitrary passing bodies.
  halt/realgroups.py on all 22,619 real frames to 3e9 (halt/realgroups_3e9.txt): groups present are only 1.2 1.3 1.4
  2.1-2.7 3.3-3.7 4.3 5.1 5.2 6.5 6.8 6.9 7.5 (+ 1.0/3.0 near-end parse artefacts); 4.2, 3.2, 5.3 NEVER occur.
  With the real passing body set (2.2 2.3 2.5 2.6 3.3 3.5 3.6 4.3; seed 31, 300 tapes): 0 halts; last far touch by
  the near-end step <= 16 passes after the overflow; 80 new seeds -> farwin K=4/6 on 109 seeds: 116/5161 states,
  0 bad overflows. REVISED CONJECTURE: over tapes whose body groups lie in the real alphabet, the machine halts iff
  an overflow has slot not in {2.5, 2.6}. NEW GAP (v): prove the body alphabet is closed (no 4.2/3.2/5.3 ever
  appear in the body) - a group-level invariant of core + end_transition.
- 05:45 UTC (9 Dec): gap (v). halt/alphaclose.py: one normal pass over near words (<=3 groups) from the real
  alphabet adds 3.2 (nearest 2.1 with Y blank -> 3.2; with Y = (01)^k _ -> 3.(2+k)) and 1.4 (context artefact).
  exstart.py now also dumps post-excursion near states (halt/exstart_near_41.txt): 3.2, 5.3, 7.2, 2.7, 4.4 DO
  appear near the end right after an excursion (small counter). So the real-run histogram is not a closed
  alphabet by itself; the relevant question is which groups are still in the body at the NEXT overflow.
  halt/chainrun.py runs sampled real-form overflow tapes through several overflows in the macro (30000 passes,
  ~60 s each) and lists body groups outside the real alphabet at every overflow: seed 1, 6 tapes: second overflows at
  passes 3858 and 182, body clean (no odd groups), slot 2.6 / 2.5. Seed 2 (24 tapes) running -> halt/chainrun_s2.txt.
- 06:05 UTC (9 Dec): chainrun seed 2 (halt/chainrun_s2.txt; 22 of 24 tapes finished in the 29-min budget, 30000
  passes each): 37 overflows, 0 halts, 0 overflows with body groups outside the real alphabet, and the slot
  ALTERNATES 2.5 <-> 2.6 at all 15 consecutive overflow pairs. Gaps between overflows up to 29,901 passes.
  ARGUMENT SKETCH for gap (v): at an overflow every body group passes, and each was last written either by the core
  (Rs -> (2,1)/(2,p)/(2,p+1); MRs -> (P, p+2/p+3) with P = 3 (E at 2.1) or 6 (E at 5.1); C -> (2,1)/(p+1,3)) or by
  the near-end step with normal Y (alphaclose: only the real alphabet plus 3.2, which the next carry turns into 2.3),
  or survives from the excursion untouched. When the excursion ends with leftmost 1.3, the 1.3 -> 1.4 step is a FULL
  carry, which rewrites every group by Rs, so nothing survives from the excursion. 4.2 and 5.3 are not core outputs
  at all (Rs gives p=2, MRs p in {3,6}, C gives (3,3)/(4,3)). Remaining cases: excursions that end directly with
  leftmost 1.4 (18 of 120 in leftstab) - there the excursion-built groups must be checked to be core-clean.
- 06:55 UTC (9 Dec): halt/end14.py (seed 51, 200 tapes, 20000 passes; halt/end14_s51.txt): 76 excursions end with
  leftmost 1.4. At their end, odd groups exist (2.8 x4, 4.2, 5.3, 7.3, 6.4, 3.8, 3.1, 2.9, 3.10, 8.3), but at the
  152 next overflows (53 after a 1.4-ending excursion) the body has NO group outside the real alphabet; 0 halts.
  lean/Slot.lean (copy in counter-of-counters-89727/lean, original in the repo lean dir, compiled with check.sh
  after Pass.lean: ALL CHECKED, no sorry): Rs_fst, MRs_fst, turnC_fst, core_never_42, full_carry (a pass over an
  all-passing tape gives only 2.q groups + one leftmost 1.q). Lemma list L1-L8 in front/HALTS_IFF.md.
  NEXT: L6 argument (first carry that reaches an odd group rewrites it unless it is the overflow carry); Lean
  wrapper for L3/L5; merge-train patch with Slot.lean + check.sh line.
- 07:10 UTC (9 Dec): merge-train patch queued: merge-train/incoming/counter-of-counters-slot.patch (commit 5c2ede79 on
  origin/main; README section, lean/Slot.lean in check.sh, py/slot_farwin.py + seeds, py/slot_chainrun.py, status
  claim, recent.d, 2 pages). The previous patch (old tape layers) landed as #873.
  NEXT: (A) L6 argument: show the first carry reaching an odd group rewrites it (unless it is the overflow carry),
  and check by instrumenting chainrun which carry first reaches each odd group; (B) Lean: L3 (carry reaching a 2.5/2.6
  slot under 1.4 is an overflow: pass returns none) and a full_carry corollary for leftmost 1.3 -> 1.4 with slot
  Rs(5.x/6.x) = 2.5/2.6; (C) exact excursion-start enumeration.
- 07:30 UTC (9 Dec): lean/Slot.lean extended (repo lean dir + copy here; check.sh ALL CHECKED, no sorry):
  overflow_none (all pass except leftmost 1.q, q%3=1 -> pass = none) and one_three_step (full carry over
  '... p.q 1.3' ends with '2.s 1.4', s = p+1 if q%3=0 else p). Not yet in a patch (batch later).
  halt/oddfate.py (seed 61, 100 tapes) running: first touch of each odd group after an excursion.
- 07:40 UTC (9 Dec): halt/oddfate.py (seed 61, 100 tapes, 20000 passes; halt/oddfate_s61.txt): 69 groups outside
  the real alphabet tracked from excursion end. First touch: 'pass' (a non-overflow carry passes it -> Rs) 41,
  'turn' (it is the turning group: 3.1 4.1 6.1 7.1 4.4 6.4 7.4 3.10, all q=1 or q%3=1 non-passing) 25, 'local' 2,
  still untouched at the end 1, and first touched by an overflow carry 0. No halts.
  REDUCTION for L6: a passing odd group survives to an overflow only if no carry passes it before; but any carry
  that reaches it continues to the far part, where (i) leftmost 1.3 -> the carry is the full 1.3 -> 1.4 carry
  (non-overflow, rewrites it), or (ii) a non-passing group of the far window (2.1 in 1.4 2.6 2.1, etc.) stops it.
  So L6 <= "at excursion end, either leftmost is 1.3 or the far window has a non-passing group nearer than the slot
  and farther than every odd group". NEXT: check this on exstart samples; if it holds, add it to the farwin seeds
  check (a seed property) and to Lean as a pass lemma (carry stopping at a turning group leaves farther groups
  unchanged and rewrites nearer ones).
- 08:20 UTC (9 Dec): halt/blocker.py (seed 71, 400 excursion ends): L6 reduction holds 400/400 (leftmost 1.3: 259;
  no passing odd group: 129; blocker 2.1/3.4 at far index 2-3 nearer than slot side of every odd group: 12;
  violations 0). Lean: pass_keeps_far (a carry stopping at turning group t keeps all groups beyond t as a suffix)
  added to lean/Slot.lean, ALL CHECKED.
  halt/exenum.py: every real overflow left form x every body prefix of M=3 groups over the passing real alphabet
  (2.2 2.3 2.5 2.6 3.3 3.5 3.6 4.3; 2048 prefixes x 3 random tails, 60 passes): far-4 window after the last
  far-touching pass is TAIL-INDEPENDENT except where a nested overflow (3rd overflow within 60 passes) happens for
  some tails (30 prefixes); max last far touch at pass 16; 20 distinct far-4 windows (exenum_M3_seeds.txt).
  Running with NEST (continue through nested overflows, 200 passes) to see what nested overflows do.
- 09:30 UTC (9 Dec): halt/nestfollow.py (nested-overflow prefixes from exenum with the WIDE body alphabet incl.
  2.6/3.3/3.6, 10 tails, 400 passes): 7 of 260 runs HALT, all form 2.6 4.3 with 3.3 (or 3.6) in the body; all 7
  CONFIRMED on the plain TM (halt/nest_halts.txt, /tmp/hscan2, 39,255-41,685 steps). E.g. far-first
  2.6 4.3 W1 2.3 2.3 3.3 W4 3.6 W6 ... then 1.4.
  halt/realbody.py (halt/realbody_3e9.txt): groups by far index in all real frames. At far index >= 6 only
  2.1 2.2 2.3 2.5 3.4 3.5 3.7 4.3 occur; 3.3 (idx 4-5), 3.6 (3-4), 2.4 (4-5), 2.6 (1) only in the left part.
  So the right condition is on the DEEP body: passing deep groups in {2.2, 2.3, 2.5, 3.5, 4.3}.
  exenum DEEP (body alphabet 2.2 2.3 2.5 3.5 4.3; 4 forms x 125 prefixes x 4 tails, 60 passes): 2000 runs, NO nested
  overflow, max last far touch pass 15, far-4 tail-independent except 1 prefix (4th group 5.1 vs 6.11); 18 windows
  (halt/exenum_M3_deep_seeds.txt). farwin K=4 on them: 78 states, slots 2.5/2.6 only, 0 bad, 0 stuck.
  NEW KEY GAP: deep-body invariant (3.3/3.6/2.6 never deep). Core sources: C on 2.4 -> 3.3; MRs(g,3) with g=4.x
  (q%3=0) -> 3.7, with g=3.x -> 3.5/3.6 (3.6 when q%3=0!), Rs(5.x/6.x) -> 2.5/2.6. Next: find which deep positions can
  ever hold 2.4/3.x(q%3=0) and show they are always in the left part.
- 12:30 UTC (9 Dec): deep-body invariant.
  halt/deepclose.py: D = {2.1 2.2 2.3 2.5 3.4 3.5 3.7 4.3} (the groups seen at far index >= 6) is CLOSED under the
  pass core inside the body (Rs of passing D groups, C-turns on 3.4/3.7, E-turn on 2.1 merged into any passing D
  group: 12 rules, all outputs in D). The near-end step over D words with normal Y adds 3.2 (2.1, Y=_) and 3.3
  (2.1, Y=01_), so the near end needs a Y-coupled invariant.
  halt/nearwin.py (near-window closure: K nearest groups + Y=(01)^k; carry beyond the window = C-turn or E-turn at a
  deep 2.1; near-end step simulated; records groups pushed into the body): from the D-only near states sampled after
  excursions (exstart_near_41.txt): K=3 66 states, K=4 124 states, every pushed group in D, no halt, Y stays normal.
  From ALL D^3 x k<=4 seeds it pushes 2.4/3.3/3.6 (roots: nearest 2.1 with Y k=1 or 4, etc.), so the invariant is
  the reachable set, not all of D.
  halt/exend.py (old near suffix of 3 groups x old Y k<=3 x 3 random far parts, to excursion end): 1500 excursions
  end, but the near state at excursion end holds odd groups (4.4, 7.4, 5.3, 6.4, 3.1, ...) and depends on the far
  part in 99/500 cases (the counter is still short). So the seeds for nearwin must be taken later, once the near end
  has settled (cf. exstart: far touches end by pass ~16).
  NEXT: run nearwin from the excursion-end states with the full alphabet, tracking groups pushed out of the window as
  'odd' and checking each odd pushed group is later rewritten (L6-style: a carry passes it before any overflow);
  or find the pass after which the near window is D-only and seed from there (exhaustive over exend cases).
- 13:20 UTC (9 Dec): halt/settle.py (exend + 300 passes after the excursion end; seed = first near state that stays
  D-only): every one of 1000 excursions settles within 9 passes after the end; 42 settled near-3 states (95 near-4).
  nearwin from them: K=3 99 states, K=4 256 states, all pushed groups in D, no events. With D closed under the core
  (deepclose) and L6 (oddfate: odd groups of the settling phase are rewritten before the next overflow), the
  deep-body invariant holds in every sampled case. Patch queued: merge-train/incoming/counter-of-counters-deep-body.patch
  (commit b0fed4da on origin/main b1f45da8; the slot patch landed in train 48).
  Remaining for a proof: excursion start/settling exact (currently all prefixes x few random far parts/tails);
  near-end step in Lean (currently symtm simulation); excursion moves (token closure).
- 14:45 UTC (9 Dec): the Lean `pass` (Pass.lean) already covers the near end in normal running (frame = end e +
  groups). halt/leanwin.py transcribes it exactly: near windows (e, 3 nearest groups) of the real run (17 seeds from
  /tmp/bright.txt) close in 21 states (e in {1,3,4}) under pass with any deep carry beyond; only D is pushed.
  lean/NearEnd.lean (repo + copy in lean/): near_inv PROVED (R_ok by decide; pass_window; pass_deep; D_cases, Rs_D,
  MRs_D). Patch queued: merge-train/incoming/counter-of-counters-near-end.patch (commit 65ae9485 on 4729fccd; the
  deep-body patch landed in train 50).
  Remaining: (a) excursion end -> a window of R (sampled: settle within 9 passes; settle seeds are in group_macro's
  CS-frame form; map to Lean frames and check they reach R); (b) far part (farwin, sampled seeds); (c) excursion
  moves (token closure).
- 15:35 UTC (9 Dec): Lean frame <-> macro CS frame: (e, gs) <-> (gs, Y = (01)^(e-1) blank) (group_macro.cs_from_bright).
  halt/settleR.py: in all 1000 sampled excursions the near window enters R (Lean list) within 11 passes after the
  excursion end and stays (300 passes). near_inv generalized with an arbitrary far part (tape = window ++ D groups ++
  far), ALL CHECKED; patch counter-of-counters-near-end.patch refreshed (commit 4aa7867e).
  Proof map now: normal running near end = Lean (near_inv); deep body closed = Lean (D_cases/Rs_D/MRs_D inside
  pass_deep); far part = farwin (exact core, sampled seeds); excursions = sampled (exstart/exenum/settle/oddfate).
  NEXT: far part in Lean the same way (farwin's 78-state closure from the 18 exenum windows: a far-window
  invariant 'far ++ D-body' preserved when the carry reaches the far part), then the halts-iff statement shape.
- 16:40 UTC (9 Dec): halt/farD.py = far-window closure with the exact Lean pass semantics, neighbour restricted to
  passing D groups, E-turn (2,1)s pushed to the body, window truncation pushes nearest groups to the body (must be D).
  From the far-4 exenum DEEP seeds: K=3 13 states, clean (slots 2.5/2.6 only, nothing bad pushed); K=4/5 push
  2.6/2.7/2.8 (Rs of the 4th-5th far groups 5.x/6.x/7.x); K=6 161 states and K=7 386 states clean. BUT the
  excursion-end far-8 windows (exenum DEEP K=8, halt/exenum_M3_seeds.txt now = far-8; tail-dependent 340/500,
  last far touch pass 21) contain transient odd groups at far index 4-7 (2.8, 3.8, 5.3, ...), and farD from them
  pushes 2.4/2.6/2.7/2.8 into the body (K=6: 910 states; K=8: 10269 states). The real run never has those deep, so
  they are rewritten before they matter (L6), but a clean exact statement needs the far invariant to allow a
  'transient zone' between the far window and the D body, emptied before the next overflow.
  NEXT (when resuming): formulate the transient zone (groups nearer than a blocker / rewritten by the next full
  carry, cf. blocker.py), or seed farD only from states after the first full carry following the excursion
  (1.3 -> 1.4 or a carry through the zone), where full_carry/Rs make the zone D-clean.
- 18:30 UTC (9 Dec): halt/farseed.py (first pass after an excursion where every group from far index KF on, except
  the 3 nearest, lies in D): KF=3: only 104/1000 runs get clean within 3000 passes (the 4th far group 5.x/6.x/3.6
  persists until the 1.3 -> 1.4 carry); KF=5: 99/500 within 600 passes; KF=6: 192/500 (clean at pass ~450).
  farD K=6 from the 103 KF=6 seeds: 418 states, slots 2.5/2.6 only, but it pushes 2.4 (Rs of 3.3), 2.6, 2.8 past
  far index 6, which the real run never shows (realbody: 2.4 only at index 4-5). The far-window over-approximation
  (any D neighbour, window shrink/grow by E-turns and Rs (2,1)s) is too coarse to separate the 'zone' (far index
  3-5: 3.3/3.6/2.4/5.x/6.x) from the D body. A Lean far-part proof needs a sharper state: the far window up to and
  including the first blocker beyond the left part, with exact far indices. Parked here; the near-end half is proved.
- 21:10 UTC (9 Dec): BREAKTHROUGH on the far part. halt/farcanon.py: canonical far state = far end up to and
  including its LAST group outside D (nearer D groups are body; no truncation, so nothing can be 'pushed' wrongly).
  From the real run's far parts (all frames, ignoring the 6 nearest groups): 14 seeds, closure = the same 14 states
  under the exact Lean pass with any passing D neighbour; overflow slots only 2.5/2.6.
  lean/FarEnd.lean (ALL CHECKED): RF (14), RF_ok by decide, pass_prefix, far_step, far_overflow, step_inv (Inv =
  (e, 3 nearest) in R ++ nonempty D part ++ far part in RF; kept by every pass; overflow only with slot 2.5/2.6).
  near_inv generalized (stop anywhere in window or D part). halt/invcheck.py: 22,600 of 22,619 real B-right frames
  to 3e9 satisfy Inv; the 19 others are within the first 1,133 steps. The near-end patch landed (#884); the far-end
  patch queued: merge-train/incoming/counter-of-counters-far-end.patch (commit 4e6baa88).
  REMAINING for non-halting: (1) excursion: from an overflow of an Inv tape (slot 2.5/2.6) the machine reaches an
  Inv tape again without halting (sampled: exstart/settleR/oddfate; the RF closure includes the post-excursion
  shapes of the real run); (2) D part nonempty (never empty in the run after step 1,133); (3) the initial segment
  (finite: direct simulation to the first Inv frame).
- 22:00 UTC (9 Dec): halt/excinv.py + excinv2.py (diagnostics). Synthetic Inv tapes (random RF overflow shape + random
  DP body with doubling 2.2 runs), run through the double overflow: 18/40 back in Inv, 18/40 not back within 3000
  passes, 4/40 a third overflow first. In every failure the far part holds non-D groups outside RF (3.3, 3.6, 2.4,
  2.6, 5.2, 6.8): the excursion leaves 3.x/5.x/6.x residue in the body, the same residue that makes the 3.3/3.6
  halting tapes. So step (1) is NOT a finite closure over arbitrary DP bodies: whether an excursion returns to Inv
  depends on the arithmetic of the body (run lengths), i.e. it is the counter-of-counters question itself. The real
  run returns every time to 3e9 (invcheck), because its bodies are a thin arithmetic family. Next real step would be
  an exact description of the reachable body family (run lengths as a function of the counter), which is beyond a
  finite-alphabet argument. Parked here.
