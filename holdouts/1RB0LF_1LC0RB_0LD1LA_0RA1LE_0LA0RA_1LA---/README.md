# 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---

bbchallenge id 9146. A six-state holdout, decided outside: it never halts (section below).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1LC | 0RB |
| C | 0LD | 1LA |
| D | 0RA | 1LE |
| E | 0LA | 0RA |
| F | 1LA | --- |

## Decided upstream (28 December 2026): never halts

busycoq's maintainer proved it directly in the BB6 branch: [`verify/FIBv8.v`](https://github.com/ccz181078/busycoq/blob/9400a31/verify/FIBv8.v) (commit 9400a31), theorem `TM27.nonhalt`.
Compiled here the same day (Coq 8.20.1 at 9400a31, 825 s; only these axioms: PrimInt63/Uint63 (machine integers)). The proof turns the run into rows of numbers and bounds each row by inequalities; the certificates for these inequalities are computed and checked inside Coq. The same commit proves 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---, the same table started in another state.
The proof was not read line by line here, and `coqchk` was not run.

The rest of this file is this repository's own work, written while the question was open.

## What it does

**Tape**: words `10` and `110`. **Sample point**: a round starts with A on the leftmost cell and

    A> (10)^4 110 (10)^N 100 T        T = (10)^12 1  (short)   or   10 (10)^m 110 (10)^9 1001 1  (long)

**Counting phase (proved)**: the tape is `(10)^a 110 (10)^b 10010 (110)^c ...` and one sweep gives
(a, b, c) -> (a+3, b-2, c+1) in 14a + 8b + 83 steps (`sweep` in `lean/Rules.lean`, for all a, b, c and any tape
beyond). The sweeps never cross the (110)^c part; the left end grows by 5 cells a sweep (the square-root side).

**Conversion (proved)**: when b reaches 0 or 1, the (110)^c part is turned back into pairs and the next round
starts (`lean/Conv.lean`, eight symbolic runs from `py/round.py`). With RS(N, T) the round start above, Lean proves
four whole-round branches (`lean/Round.lean`), each for every j and m, with an exact step count:

    round_A: RS(4j+5, Ts)      -> RS(6j+10, Tl(3j+6))         N = 1 mod 4:  N -> (3N+5)/2, long tail
    round_B: RS(4j+2, Tl m)    -> RS(9j+m+27, Ts)             N = 2 mod 4, long tail
    round_C: RS(4j+4, Ts)      -> RS(9j+33, Ts)               N = 0 mod 4:  N -> 9N/4 + 24
    round_D: RS(4j+4, Tl m)    -> RS(6j+11, TD(3j+m+5))       N = 0 mod 4, long tail -> new tail TD

with Ts = (10)^11 1, Tl m = (10)^m 1 (10)^11 0101, TD p = 1 (10)^p 1 (10)^9 0101101 (written from the 10010 on).
Rounds from blank tape: N = 13, 22, 84, 213, 322, 909, 1366, 3780, 8529, 12796, 19199 (branches A B C A B A B C A D);
`reach_19199` proves the machine is at RS(19199, TD 15998) at exactly step 1,842,640,229.

The round from N = 19199 (3 mod 4, tail TD) ends in a left-end shape not covered by the branches; a macro simulation
finds the next left-end start at step 4,516,954,072: `A> (10)^4 110 (10)^28802 1 110 (10)^30401 110 (10)^5 10010 (110)^2 1`,
where the run is followed by `1 110` instead of `10010`.
A Collatz-like map whose branch depends on N mod 4 and the tail shape; the tail grows slowly and changes shape.

**Halting**: F on a 1 halts and F is entered only from A on a 1, so it halts iff `1 A> 1` occurs. In 10^9 steps A read
a 1 92,274,763 times, always with a 0 to its left.

## Status

Never halts (outside proof, section above). From this repository's own work it is open.

- **Lean, kernel** (`lean/Rules.lean`, from `py/rules.py`): `sweep` (the counting phase), `b_run`, `f_run`, `a_run`,
  `halt_shape`, `halt_after_shape`. `lean/Blank.lean`: no halt in 10^7 steps. `lean/Conv.lean` (from `py/round.py`):
  `sweep0`, `first`, the eight conversions `convA` ... `convH`. `lean/Round.lean`: `sweeps` (k sweeps at once),
  `round_A`, `round_B`, `round_C`, `round_D`, `reach_19199`, `no_halt_1842640229` (no halt in the first
  1,842,640,229 steps).
- **Visit rules to 5 * 10^9 steps** (23 December 2026, `COVERAGE.md`, `lean/VisitRules.lean`): 32 rules, every one of
  the 25,588 visits of the first 5 * 10^9 steps is an instance of a rule or of a chain of rules. Seven of them are for
  the tail shapes that come after step 1,842,345,659 (the round N = 19199 and the next one); the 25 others are the
  rules of the 10^9-step file under new numbers (`py/visit_rules.json` lists name, start and end).
- **Closure test of the visit rules** (`py/closure_gaps.py`, `lean/Closure.lean`; on the 26 rules of the 10^9-step
  file, with their old numbers): their starts, with free exponents, are not a closed set. 17 rules send every
  instance tried back into the starts; the ends of the other 9 leave them in 1,018 of the small instances tried.
  Five of those halt: `0^inf E> 1 (101)^(v1+2) 0 (10)^3 1 1 (101)^2 0 (10)^3 0^inf`, an instance of the start of
  the proved rule `leg_L_29` (`leg_L_23` in the old file), halts for v1 = 0, 1, 2, 3, 7 (Lean, kernel: `halts_0` ...
  `halts_7`). So an invariant has to restrict the exponents; the block shapes alone are not an invariant. None of
  these configurations is known to be reached from blank tape.
- **Exponent relations** (`py/exponent_relations.py`; computed, not proved): followed rule by rule, the 32 rules
  carry the run through 38,090 uses to step 10,536,575,943, where the configuration (190,471 cells) again matches
  no rule start (with the 26 rules it stopped at step 1,842,345,659). At the uses, most exponents are fixed and the
  others obey linear relations: in the first counting phases (`visit_L_3`, 6,762 uses, and `visit_L_2`, 7,253 uses)
  always v0 = 3 v4 + 5, so v0 = 2 mod 3, and in `visit_L_2` also 2 v0 - 5 v2 - 16 v4 + 10 v6 = 0 with v2 even and
  v6 = 0 mod 3; the two counting phases after step 1,842,345,659 (`visit_L_1`, `visit_L_4`) each keep 2 v0 + 3 v2
  equal to a constant of their own round (57,601 and 86,419). The start of `leg_L_29` occurred, to 1.8 * 10^9 steps,
  only with v1 = 0, v7 = 8, v3 = 3 v5 and a single 1 to its right. All five halting instances break these relations.
  The relations are still not an invariant: of 761 new instances with exponents up to 40 that satisfy them, the
  rules send 713 to a start that satisfies its relations again and 48 not (at phase changes, for exponent values
  the run has not shown); the seven new rules are each used once or in one phase, so they add no testable relation.
  Each round so far has brought a tail shape of its own, so adding rules shape by shape does not close the set: a
  closed set needs the tails as one parametric family.
- **2,000 rounds, and the tails as one family** (23 December 2026, `py/fast_rounds.py`; computed, not proved): a
  replay that needs no rule per tape shape (shift rules on the concrete tape, and many equal sweeps taken at once)
  reproduces the round starts N = 19199 and N = 28802 at exactly steps 1,842,640,229 and 4,516,954,072 and goes on
  through 2,000 rounds in a minute, to a step number of 1,067 digits, without a halt. The tails do not grow into
  ever new kinds: every tail is a short list of runs of `01` (at most 5 runs of 40 or more copies) separated by one
  of 14 kinds of words (`0`, `1`, `1 1`, `0 0 1 (011)^k` with k from 0 to 9, some followed by `0 1`). So the family
  is a language over these pieces, not a shape with a fixed number of parameters, and the number of tail shapes
  keeps growing with the number of pieces (147 shapes in 2,000 rounds). A round is not a change of a fixed number
  of front pieces either: sorted by N mod 4 and the pieces that change, there are 421 kinds of change in 2,000
  rounds and new ones still appear after round 1,900. No rules for the whole family are proved; a proof needs the
  round as a transducer on the list of pieces (the form used for the mirror machine
  `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`), not one rule per shape.
- **The run as two sweep transducers** (23 December 2026, `py/sweeps.py`, `lean/Sweeps.lean`; the mirror machine's
  `py/sweeps.py` with this table): while it sweeps, the head never goes back more than two cells behind the farthest
  cell of the sweep, so one move reads one cell ahead with a window of at most two cells behind: 11 states
  (direction, state, window), 19 moves and 3 halting entries, each checked in Lean against the machine. **Lean, kernel**: `halts_iff`,
  the machine halts from blank tape if and only if the frame map reaches a left sweep in state F onto a 1.
  **What a halt is on the list.** A left sweep reads the cells to its left, nearest first, with five states:
  P (A, window 10), Q (A, window 01), S (A, window 11), E and F. P: 0 to E, 1 to F. E: 0 to Q, 1 to P. Q: 0 to S,
  1 to F. S: 0 turns the sweep, 1 to F. F: 0 to P, 1 halts. So from P the sweep reads the two-cell words `10` and
  `01` and stays in P, `00` goes to Q, and it halts exactly when it reads `11` where a word starts (in P, Q or S).
  The right sweep writes what the next left sweep reads, so the question is whether a right sweep ever leaves `11`
  at such a place; in the run it has not (`py/fast_rounds.py`, 2,000 rounds).
  **Trusted**: the run-length form of the transducers (`sweeps.py`, runs of gaps) agrees with direct simulation
  after every move to 2 * 10^7 steps (`sweeps.py check 20000000`), and its 18 round starts to 2 * 10^12 steps are
  those of `py/fast_rounds.py`, step for step and cell for cell (two programs that share no code).
  **Search for a word-level invariant (23 December 2026, negative).** (1) The set of windows of the tape at the
  turns is small and stops growing: 131, 303 and 520 windows of 8, 12 and 16 cells, unchanged from 1.6 * 10^7 to
  3 * 10^9 steps (`tools/sweep-transducer/kgrams.cpp`, H = 3). (2) "Every window is a seen window" is not closed
  under the sweeps at 8, 12 or 16 cells (`tools/sweep-transducer/closure.py`): the sweeps of tapes built from seen
  windows write windows the run never has. Letting the set grow until closed ends, at 8 cells, with all 256 windows
  and a halt; at 12 and 16 cells it did not finish in 150 s. The window sets allow any order and any lengths of the
  pieces, and some of those tapes halt. (3) The regular invariants over tokens that are the gaps of this list
  (`tools/far/tokfar.cpp`, scheme `zr`), over blocks and by abstract regular model checking were swept over all
  open machines on 4 December without a closure. (4) What the halt does not depend on: at each of the first 11
  round starts, one run length was changed by 1, 2 or 3 in either direction, 227 tapes in all, and none halts
  within 10^9 steps (direct simulation). So no single length is critical, and a count of one run modulo a small
  number is not the missing piece; the tapes that halt differ from the run in the order of the pieces or in
  small lengths (the five halting instances of the closure test all have run lengths of at most 7).
  Not found: a set of lists that the round preserves and that has no `11` at a word start. The machine stays open.
- **A halt needs a run length to reach zero, and the run lengths stay far from zero** (24 December 2026,
  `c/pass_check.cpp`, `py/margins.py`; computed, not proved; the most promising line so far). A pass goes from A on
  the leftmost 1 to A on the leftmost 1 again: the head sweeps right to the first `00`, and back.
  **Exact local condition**: a pass halts only if the word before the first `00` contains `1111`, or starts or ends
  with `111`. Checked on all 16,777,216 tapes of at most 25 cells (747,201 halt in the pass, all of them of
  this kind).
  In the run the word before the first `00` is `1 (01)^A 1 (01)^n 11 (01)^c 1 (01)^m 11 ...`: A grows by 3 per
  pass, the last of n, m, ... loses 2, the ones before it lose 1, and the c's grow by 1. The word `1111` can only
  appear when a run followed by `11` reaches 0 before the runs to its right are used up. That is an inequality
  between lengths, not a coincidence: from `1 (01)^4 1 (01)^n 11 (01)^a 1 (01)^b 00101` with b above about 2n the
  machine always halts, for every a.
  **Adversary test**: `margins.py` plays rounds, adds 0 to 3 to every long run before each round, so that the
  parities (which choose the branch) are free, and keeps the worst tapes. In about 28,000 rounds no halt; a run
  followed by `11` always kept at least half of its length, the tail was never longer than 1.5 n, and the tail
  without its first run never longer than n (up to a few units; the three limits are approached). By hand, with
  constants ignored: a round that lasts T passes gives n' = 3T, T = (n + t)/2 with t the passes used by the runs
  after the `11`, and the bounds "tail <= 1.5 n" and "tail without its first run <= n" reproduce themselves and give
  t <= n/2.
  **What is missing** for a proof that the machine never halts: the same bounds at every depth of the tail, with
  the constants and the short runs at the right end. Tails of the same shapes with other short lengths do halt.
  The mirror machine `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` has the same table from another start state, so
  the same analysis applies to it.
- **The large-run model never came closer to a halt than a factor of 2, and the inequalities that would prove it are
  not closed yet** (25 December 2026, `py/group_model.py`; computed, not proved). In the model lengths are real
  numbers and every parity is free, so it allows more than the machine does (constants are still ignored). Its state
  is a list of groups, and a halt needs a group with d < V, where V is the longest life of what lies behind it. An
  opponent that picks all outcomes and keeps the tapes closest to a halt found no halt; d/V came down to 2.05, and to
  2.000 when it was steered by nearly preserved inequalities, never below 2.
  **Attempt at a proof**: finitely many linear inequalities on windows of up to 6 neighbouring groups, preserved by
  every stage at every depth. Adjusting about 270 of them together (sequential linear programming) leaves a largest
  error of 0.0005, relative to the length behind the window, down from 0.005; it has to be 0. It levels off there. Three
  suspected causes were tested and are not it: inequalities false on some reachable tape (7 of 287 were; repaired,
  same level), the margin kept on the data, and missing facts about single groups (up to 360 facets of the
  observed hull added as free assumptions, same level).
  The error sits on the first group of a window, not on what lies behind the window; giving the inequalities the
  group on the left as well does not lower it either.
  What helped: starting from d >= 1.5 V instead of d >= V, minimising the largest error instead of the sum, and
  replacing the inequalities a critical check uses by their combination on the whole window.
- **Whole unwindings instead of single stages: two neighbouring groups are not enough, three may be enough** (27 December
  2026, `py/neighbour_region.py`; computed in floating point, not proved). In the same large-run model, one event is
  now a whole unwinding (the last group dies, then the one before it, and so on, until one joins the next group or the
  root is reached). For a group (G, D), the next group (x, c) and the length Y behind both, two inequalities found by
  hand hold for every group but the root on 98,176 sampled windows at the ends of stages, with 9% and 7% to spare:
  x + c/2 >= Y and 3D/4 + x/2 >= Y + 7c/8. By hand, the second one survives a join and gives the first one after the
  next feeding; what keeps it true involves the group before.
  The program encloses all windows of K neighbouring groups in convex cones and adds the points where an event leaves
  them. **K = 2**: the cones keep growing at the same rate and after 10 steps contain windows from which a halt is
  possible. **K = 3**: the growth over 12,000 directions falls from 20 in the first step to at most 3.3 in each of steps
  5 to 18, and the margin to a halt stays at 0.2 all the time, where 0 would allow one.
  **What is missing**: the cones for K = 3 did not stop growing, so they are not an invariant yet, and random directions
  understate the growth: a search aimed at the faces that a safety proof needs found escapes of up to 0.15 in narrow
  corners. That search (separating faces added where a face fails, the others loosened, new states added to the cones)
  went to 5,800 faces, 2,900 of them failing, and did not close: the number of failing faces rose in every pass. The
  margin stayed at 0.2 there too. About 350 to 800 faces depend on each other with a factor of up to 1.1 a round, so
  loosening them only makes it worse; those corners are what a proof has to understand by hand.
  Even a closed set would be a statement on the model only: the constants it ignores matter for the short runs at the
  right end, where tapes with other short lengths do halt.
- **The run is the orbit of one integer under a first-return map** (24 December 2026, `py/return_map.py`; trusted,
  same replay and jump heuristic as `py/fast_rounds.py`). The tail of the round start keeps coming back to the
  short tail: 346 of the first 2,000 round starts are `A> 1 (01)^4 1 (01)^N 0 (01)^13`. Such a tape is the single
  integer N, so the run from blank tape is the orbit of N = 14 under the map G that sends N to the N of the next
  round start with the short tail (14, 85, 214, 910, 3781, 8530, 2212719, ...; the 345 values and the numbers of
  rounds in between agree with the 2,000-round replay).
  G was computed for every N from 8 to 10,007. **9,999 of the 10,000 starts return, none halts**, and N = 16 has
  not returned after 5,000 rounds. G is a generalized Collatz map: on a residue class of N modulo a power of 2 it
  is affine with a power of 2 in the denominator. The first branches, exact on all cases in range:
  N = 1 mod 4: G = (9 N + 91)/4, one round; N = 3 mod 8: (33 N + 253)/8, two rounds; N = 6 mod 8: (33 N + 218)/8,
  two rounds; N = 15 mod 16: (111 N + 783)/16, three rounds; N = 7 mod 32: (357 N + 2525)/32 and N = 10 mod 32:
  (357 N + 1870)/32, four rounds; N = 23 mod 64: (1119 N + 8183)/64, five rounds; N = 44 mod 64: (639 N + 5868)/64,
  three rounds. 83 such branches with modulus up to 2,048 fit the data and cover 77% of all N; the rest need more
  bits of N (the longest excursion in range has 92 rounds). Every value in range has G(N) > 2.25 N, so the orbit
  only grows.
  What this changes: the machine halts only if some excursion between two short tails halts, and among 10,000
  starts none does. It does not decide the machine: the excursions are not bounded in length, N = 16 shows that
  G is not defined everywhere, and nothing here is proved. The branches are fits to computed values, not theorems.
- **Branches of the first-return map, proved** (24 December 2026, `py/branches.py`, `lean/Branches.lean`).
  With n = N - 1 as in `lean/Round.lean` (`RS n Ts` is the round start with the short tail), **Lean, kernel**,
  for every i, with exact step counts and no halt in between:
  `RS (4i+8) Ts -> RS (9i+42) Ts` (one round), `RS (8i+13) Ts -> RS (33i+84) Ts` and
  `RS (8i+10) Ts -> RS (33i+76) Ts` (two rounds), `RS (16i+14) Ts -> RS (111i+152) Ts` (three rounds).
  These are the fitted branches N = 1 mod 4, 6 mod 8, 3 mod 8 and 15 mod 16, now theorems; they cover 56% of
  all N. The script follows the rounds symbolically from `RS (4i+r) Ts`, splits i by parity when the next count is
  not fixed mod 4, and writes one theorem per branch that returns. `branches.py lean 5` writes nine branches
  (also n = 32i+9, 32i+38, 64i+22, 128i+54, 128i+57; 66% of all N, 239 of the first 345 returns of the run); that
  file is 8 MB and was checked once (ALL CHECKED, 110 s), the file kept here has the first four.
  **Where it stops.** Every N = 0 mod 4 goes at once to a round start whose run of `10` is followed by `11` and
  not by `10010`. There the sweeps do not turn at the end of the run: each one runs on into the tail, so the
  closed form of the counting phase (`sweeps`) does not apply and the rounds depend on the whole tail. All
  branches not proved here pass through such a round. A counting rule for that form is the missing piece.
- **A branch through the other round form, proved** (24 December 2026, `py/excursions.py`,
  `lean/Exc_43_mod_64.lean`). In the other form (`11` after the run) the counting phase has two stages: first
  each visit takes one pair from the run and two from a run of the tail, and when that run is used up the usual
  stage follows. The iterated-rule prover of `tools/ruledraft/itersym.py` proves such loops by induction, so
  `excursions.py A B` proves the branch n = A i + B for every i, one theorem per round, chained.
  **Lean, kernel**: `exc_43_mod_64`, from `RS (64i+43) Ts` the machine reaches the round start with the short
  tail and n = 639i+530 (three rounds; this is the fitted branch N = 44 mod 64, G = (639 N + 5868)/64). The file
  is 2.9 MB and takes 6 minutes, so it is not in `lean/check.sh`:
  `cd lean && ../../../tools/lean/check.sh . Machine.lean Exc_43_mod_64.lean`. One theorem for the whole
  excursion was tried first and its step count did not go through `omega` in time.
  So each uniform branch can be made a theorem, at about 3 MB and a few minutes each. That does not decide the
  machine: there are infinitely many branches, the excursions are not bounded, and for N = 16 no return is known.
- **The orbit, further** (trusted, `py/return_map.py orbit`): 2,437 returns to the short tail, 16,317 rounds, N
  with 4,298 digits, no halt.
- **Trusted**: no halt in 10^9 steps; the near-miss count (`c/nbhd.c`); the round start at step 4,516,954,072.
- **Open**: the round map is not closed: new tail shapes keep appearing (TD at 19199, another at 28802).

## Notes for later

- `py/orbit.py` runs the symbolic orbit from RS(19199, TD 15998) and stops at the first unproved shape; extend the
  conversions to the TD tail and to the tail at N = 28802, then look for a tail family that is closed under rounds.
- If the tails do form a finite family of parametric shapes, the round map is a theorem and the question reduces to
  its orbit, as for the other G02 machines.

## Reproduce

```sh
gcc -O2 -o tok holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/c/tok.c && ./tok 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- 2000000000 A 1 L 0 100000 1 | grep '| 1x4 2 1x'   # round starts
gcc -O2 -o nbhd holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/c/nbhd.c && ./nbhd 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA--- 1000000000 A 1
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/sweeps.py table; python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/sweeps.py events 2e12   # the transducers; round starts (2 minutes)
g++ -O2 -o pass_check holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/c/pass_check.cpp && ./pass_check 25; python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/margins.py 400 1   # what a halt needs; the adversary test
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/group_model.py 12   # the large-run model and the opponent (30 seconds)
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/neighbour_region.py 2 12 60 400; python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/neighbour_region.py 3 18 120 150   # cones on 2 and on 3 neighbouring groups (4 and 8 minutes; numpy, scipy)
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/return_map.py orbit 345; python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/return_map.py 8 10008   # the first-return map (4 minutes; 25 minutes on one core)
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/fast_rounds.py 2000 --tails   # 2,000 rounds and the pieces of the tails (1 minute)
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/closure_gaps.py   # the closure test; --lean writes lean/Closure.lean
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/exponent_relations.py   # relations among the exponents of the rule uses (5 minutes)
python3 holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/py/rules.py > holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/lean/Rules.lean
```

## Pages

- [`pages/holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/explainer.html`](../../pages/holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/explainer.html)
- [`pages/holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/proof-status.html`](../../pages/holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`](../1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
