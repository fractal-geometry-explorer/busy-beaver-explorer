# 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA (id 11019): closed-set notes (13 Nov 2026)

Code: `holdouts/<M>/py/closure/` (accel.py: the engine of 65826 adapted; closure.py: classes, BFS, checker).
Scratch: /tmp/claude-0/g09/work-g09-d/.

## Step 1: structure of the real run (accelerated run, 1100 rounds, 10^133 visits of the left end)
- Event = state A arrives at the left end. Tape `010 (01)^a 000 (01)^b T`, T a short tail (blocks `(10)^k`, k < 70,
  separated by `000`/`111`). Per visit a - 3, b + about 6.6, T changes.
- The tail is a finite engine: after a transient it enters one of a few cycles, each proved by a symbolic run
  (both counts free). Seen: 15 visits (a - 45, b + 99; three different tails), 16 visits (a - 48, b + 99),
  22 visits (a - 66, b + 141), 9 visits (a - 27, b + 57). So b/a is 2.2, 2.06, 2.14 or 2.11 per round.
- Round boundary (node): `<A> 01001000 (01)^B T`. Then a := B + 3 and the next round starts.
- NOT an exact growth cycle as in 65826: the ratio is not an integer, the phase at which a runs out depends on
  B mod 45 (48, 66, 27), and the next B is k + 99 x (141 x, 57 x). Collatz-like in form.
- B = 1 mod 3 at every node from B = 586 on. First node with B >= 20000: B = 28531 at step 2,340,515,329
  (same step in the plain C simulation).

## Step 2/3: BFS over classes (tail, B mod m), B >= 20000 free
- First complete BFS (in memory, before a container restart): 1206 symbolic runs, 1144 classes, 62 tails,
  **0 halting classes, 0 undecided**, 6 cycle rules, 291 s. I.e. the set closed. Certificate not yet written
  (crash in the output code, then the restart); being redone with checkpoints.
- Pitfall met: probing a new tail with the incoming modulus makes moduli compound (m reached 2.7e18). Fix: probe
  with modulus 3, split to the cycle's own modulus (45/48/66/27); successors are all residues k + c j mod m'.
- Redone with checkpoints (closure.py bfs OUT [SECONDS]; state in OUT.ckpt): **CLOSED: 1144 classes, 62 tails,
  0 halting classes, 0 undecided.** Certificate: `holdouts/<M>/py/closure/cert.json` (486 kB).
  Answer to "does any class of the closed set halt?": no. (Classes outside the set: see below when tested.)
- `closure.py check cert.json` (fresh re-run of all 1144 classes, independent coverage test): CHECKED, 5 min.
- `validate.py real 120`: 1302 consecutive rounds of the real run (B up to 437 digits) against their classes:
  next tail, next B = k + c x and step polynomial all exact; 684 of the 1144 classes and all 62 tails occur.
- Classes: moduli 66 (682 classes, B' = k + 141 x), 45 (300, 99 x), 48 (144, 99 x), 27 (18, 57 x). Smallest k: 41224.
- validate.py plain: 5 classes at x = 0 and 1 (4.1e9 to 4.3e9 steps each) against the bit-level C simulator c/round.c: state, head position, tape and step count exact (10 of 10).
- Mutation tests (validate.py mutate cert / engine / engine2): 12 certificate defects (k, c, tail cell, steps,
  modulus, residue, class removed, tail removed, start, threshold) and 8 engine defects (rule increments, rules
  without lower bound, N + 6, variable part of N dropped, divisibility not asked [on a class claimed mod 3],
  three transition flips): 20 of 20 reported. Not defects: N + 1 / N - 1 applications give the true result
  (rules hold below their stated base; a missing application is made up numerically).
- Engine bug found by the mutation run and fixed: after a symbolic jump the event counter carries x and the cycle
  detector compared it with a number (crash, not a wrong answer).
- First test, neighbours by residue (validate.py neighbours 500 12): for the 62 tails, every 12th residue of B
  that is NOT in the closed set (191 residues, split by the engine into 1722 classes, moduli up to 20000):
  **none halts; every one reaches a node of the closed set after one round.** (A first pass at the tails' own
  moduli: 932 of 2288 residues go straight into the set, 1356 need a finer modulus.)
- First test, neighbours by tail (validate.py tails 420 7): tails of the set with one block one pair `10` longer
  or shorter (every 7th such tail not in the set), B = 1 mod 3, split by the engine into 1141 classes:
  1136 reach a node of the closed set after one round, **5 classes HALT for every B** (e.g. tail
  `000010101010101010101010000101010100001010101010101010101010101110000101`, a tail of the set with its last
  block 12 instead of 11 pairs; halting step 815565 + 122 x, B = 20002 + 3x). Confirmed bit-level (c/round.c)
  at B = 20002, 20005, 20011: HALT at exactly 815565, 815687, 815931.
  So: tapes of the same shape do halt; a domain "all tails" cannot close. The real run's 62 tails x residues do close.

## Result in one line
Closed set = 1144 classes (62 tails x remainder of B mod 66/45/48/27, B >= 20000), no class halts, real run inside
from step 2,340,515,329 (B = 28531). Level: trusted (tool not verified). Decision left "open" in status.json.
Final `closure.py check` after the last engine change: CHECKED (4 min 55 s). Outputs next to this file:
check.txt, real.txt, plain.txt, mutate.txt, neighbours.txt, tails.txt.

## Every assumption the symbolic round makes
- One variable x >= 0, B = r0 + m x (r0 = least value of the class >= 20000).
- `ge`, `div`, `dec` on a count k + c x: answered only when the answer is the same for all x (constant part
  decides, c divisible), else Undecided. No class of the set is undecided.
- Cycle rule on numbers: n_i >= base_i, right residue mod 3, N = largest number of applications keeping the
  shrinking count >= base before each one.
- Cycle rule on the symbolic left block n = k + c x shrinking by d: needs k >= base, residue, d | c; then
  N = (k - base) div d + 1 + (c/d) x (exact for every x, extreme point n - (N-1) d >= base). If d does not divide
  c: NeedSplit(d), the class is split to modulus lcm(m, d). Other counts must not shrink symbolically.
- Closure: B' = k + c j, j >= 0 arbitrary; all residues mod the target tail's modulus must be classes; k >= 20000.
- Thresholds are not guessed: THR only fixes the least member of a class; a too small THR shows as Undecided.

## Lean
- lean/Rules.lean: 8 shift rules (5 new: the sweeps of a visit on 6-cell words). lean/Closed.lean:
  nonhalting_of_closed_set (reach + closed => not HaltsFromBlank). check.sh: ALL CHECKED (10 s).
- NOT done: cycle rules for n periods. symtm.prove produces the one-period proofs for all six rules (4.3 to 19.6 MB;
  859 to 2613 lines, each carrying the ~300-cell tape) but Lean times out on them (whnf / simp on the first
  re-bracketing already at max_seg 12; > 4.5 min with heartbeats off at max_seg 40). Needs tails abstracted
  (e.g. named defs for the tail blocks, or a reflexive executor).

## What did not close / is open
- No kernel proof of the 1144 rounds or of the arrival. That is the whole gap to "nonhalting".
- Halting classes exist one pair away in the tail (5 of 1141 tried), so no shortcut by a coarser domain.
