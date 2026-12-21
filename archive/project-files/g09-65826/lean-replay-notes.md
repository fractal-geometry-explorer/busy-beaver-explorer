# Lean replay of the growth cycle (65826): running log

Worktree /home/user/wt-b, branch g09-b (from group/G09). Machine dir M = holdouts/1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA.

## Design (decided at start)
- Not a port of accel.py. A small deterministic engine, prototyped in Python (M/py/replay/engine.py) with exactly
  the algorithm the Lean file will run, then emitted as data + Lean.
- Tokens: cell b | blk w cnt; cnt = c + sum a_i x_i (dense coefficient list). Sides are lists nearest-first, left
  words stored nearest-first (reversed reading order), so one denotation function serves both sides.
- Moves: cross (static table of shift rules, each proved by rfl + TM.cross_r/cross_l; k = 1 or 2 copies with
  division of the count), else one machine step. At an event (state E, left side empty) the right side is
  normalised (verified re-bracketing) and a static table of cycle-rule templates is tried.
- Cycle rule = template (right-side list of cell / fixed blk / var blk with b0 -> b1). Proved by the engine itself
  with an empty rule table from sym0 (count b0 + 2 x_i, x_i = variable of position i) to sym1; N-fold by induction
  in Lean (semantic lemma on concrete counts).
- Soundness: run tbl K S = some S' -> forall rho, exists n, steps n (den rho S) = some (den rho S').
- (1): run from C(65+2x) K1 moves = C(65+2(x+160521464)) by native_decide; first step by hand for n >= 1.
- (2): same from blank, concrete.

## Log
- Prototype done: M/py/replay/engine.py (my own engine: step / cross with static tables / norm at events / rule
  templates). Discovery run from blank reaches C(16797709) at event 6086451, steps 1818198163340705 (matches);
  symbolic period from C(65+2x): 116320154 events, steps 650373336347246654 + 8765861712 x (matches). 12 cycle
  rules, 13+18 shift rules. STATIC mode (fixed tables, what Lean runs): arrival 5,037,044 moves, period 5,581,714
  moves; rule proof runs K = [762,2235,762,2055,422,2389,762,2235,201007,2583,570,3255].
- Next: lean/Exec.lean (engine + soundness), generator py/replay/gen.py -> lean/ExecData.lean, then Replay.lean.
- lean/Exec.lean COMPILES (stages A+B generic part): Cnt, Tok, dn/den, popCell/takeW/pushBlk, crossWith_R/L
  (via TM.cross_r/l), stepS_sound, norm (npass/form, fuel) with norm_spec, cycle-rule templates (TT, symK, RuleOK,
  rule_instN = N-fold by induction, app_inst, tryRules_sound), move/run, run_sound, ruleOK_of_run. No sorry.
- Next: py/replay/gen.py -> lean/ExecData.lean (tables + OK proofs + 12 rule proofs by native_decide),
  Arrive.lean / Period.lean (the two big native_decide runs), Replay.lean (final theorems).
- DONE (all compile, no sorry): py/replay/gen.py writes lean/ExecData.lean (13+18 shift rules by rfl, 12 cycle
  rules by ruleOK_of_run + native_decide, T, T_ok, cycToks), lean/Arrive.lean (arrive_run, 5,037,044 moves, 13 s),
  lean/Period.lean (period_run, 5,581,714 moves, 14 s). lean/Replay.lean (hand): den_cyc, reach_cyc, grow_cyc,
  nonhalt : ¬ HaltsFromBlank. #print axioms nonhalt = propext, Quot.sound + 14 native_decide axioms.
  Mutations of K / target counts are rejected by native_decide.
- Remaining: check.sh, status.json (decision nonhalting, claims), README, verify/README pointer, page-build check.
- FINISHED. lean/check.sh lists Machine Blank Rules Phases Cycle Exec ExecData Arrive Period Replay: ALL CHECKED in
  57 s. status.json: decision "nonhalting", verdict/claims/explainer updated (levels: run_sound kernel; rule*_ok,
  reach_cyc, grow_cyc, nonhalt native). README rewritten around the replay. Page-build check passes.
  pages/ NOT rebuilt (lead does it): holdouts/test_holdouts.py therefore reports this machine's pages as stale.
  (Running test_holdouts.py rewrote pages/holdouts/index.html; reverted with git checkout.)
- Kernel experiments: decide +kernel works for rule4 (422 moves, 1 s) and rule11 (3255 moves, 4 s); the drain rule
  (201007 moves) in one piece was OOM-killed. Kernel-level replay would need checkpoints every few thousand moves
  (hours of CPU); not done.
- py/replay/gen.py --check: 17 s. Regenerate Lean data: python3 M/py/replay/gen.py (Replay.lean hardcodes
  K_period - 1 = 5581713 and 321042993).
