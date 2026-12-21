# 11019 (1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA): Lean replay notes

Worktree /home/user/wt-b (clean on b85890e, no commits). M = holdouts/1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA.
Plan: reuse the executor of 65826 (holdouts/1RB0RC_.../lean/Exec.lean, py/replay/engine.py) with changes:
- event state A; shift rules with k = 1,2,3 copies; cycle-rule modulus M per rule (3/6/12) instead of 2;
- rule applied N times with N a Cnt (affine in x): appTok checks m - M*d0*N >= lo by coefficientwise subtraction;
- class check: run from node(r0 + m x, T) K moves = norm(node(k + c x, T')), plus coverage of k + c x by classes;
  one Bool checker over the list of 1144 classes, proved sound, evaluated by native_decide (maybe in chunks);
- S B T := B >= 20000 and some class (T, r, m) with B % m = r; conclude with nonhalting_of_closed_set.
## Log
- py/replay/engine.py written (adapted copy): arrival from blank reaches the cert's start node (event 16380,
  1,933,626 moves in discovery); first 40 classes run symbolically (x free, N affine) to the cert's (to, k, c).
  Needed: expand threshold <4 instead of <3 in norm; end test by canon() (flatten const blocks <1000, one npass,
  strip far zeros) on both sides instead of norm(target) (norm is not confluent on tails).
  Moves per class 60k-150k, ~130M total -> est. 5-6 min of native_decide.
- Next: lean/Exec.lean (patched copy: evSt = A, modulus M per rule, N : Cnt, Cnt.sub/trim, canon), gen.py,
  Classes.lean (Cls, clsRun, covers, soundness), chunks by native_decide, Replay.lean (nonhalt).
- lean/Exec.lean (made by scratch scripts from the 65826 copy; now a standalone file) and lean/Classes.lean COMPILE:
  Cls, nodeS, den_nodeS, atNode (canon compare), clsRun_sound, covers_sound, closed_of_checks, arrives_sound.
- py/replay/gen.py written; first full run in background (log in scratchpad gen11019.log). It writes ExecData,
  ClassData (8 chunks), Chunk0..7 (native_decide each), Arrive, Replay. NOTE: the first run wrote `classes` as
  left-nested appends; gen.py is fixed to right-nested (needed by rcases in Replay.lean) - patch or rerun.
- gen.py finished OK: 8+7 shift rules, 6 cycle rules (all modulus 3; proof runs 11785,15156,25749,15156,9143,15156
  moves), arrival 527,489 moves, 1144 classes all end at the cert's node with x free: 132,636,430 moves in all,
  longest 231,156. Lean files written; now compiling.
- ALL LEAN FILES COMPILE incl. Replay.lean (`nonhalt`). Bug found on the way: stripZ evaluated its recursive call
  twice (exponential); fixed with a let. Times: Arrive 1.6 s, Chunk0..7 35-56 s each (~6 min), rest < 2 s each.
- Remaining: axioms print, mutation tests, check.sh from clean out, status.json, README.
- check.sh updated (Machine Blank Rules Closed Exec Classes ExecData ClassData Arrive Chunk0..7 Replay): from a
  clean lean/out ALL CHECKED in 6m13s (one core). #print axioms nonhalt: propext, Classical.choice, Quot.sound +
  16 native_decide (arrive_ok, start_ok, chunk0..7_ok, rule0..5_ok). run_sound, closed_of_checks: propext, Quot.sound.
  Mutations of one class (k, c, K, r0, tail) and of the arrival are rejected.
- Remaining: status.json, README; gen.py rerun in background to confirm it reproduces the files (md5 in scratch).
- FINISHED. gen.py rerun reproduces the generated files; check.sh from clean lean/out: ALL CHECKED, 6m17s.
  status.json: decision nonhalting, claims/verdict/explainer updated; README updated; Closed.lean doc comment
  updated. Page-build check passes; pages/ not rebuilt (lead). Nothing committed.
  Theorems: nonhalt, reach_set, closed_set, classes_ok (Replay.lean); run_sound, run_pos, rule_instN (Exec.lean);
  clsRun_sound, covers_sound, closed_of_checks, arrives_sound, inSetB_sound (Classes.lean).
