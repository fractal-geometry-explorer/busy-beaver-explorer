# G09 "resets" machines: closed-set attempt (13 Nov 2026)

Machine 1: 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---  ("periodic growth with resets")
Machine 2: 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---  ("three-zone machine")
Scratch: /tmp/claude-0/g09/work-g09-a/resets/ . Worktree /home/user/wt-a (branch g09-a).

## Log (in order; started 11:30 UTC, M2 pass done 12:12 UTC)
- start. Read brief, method notes, sibling notes (65826, transfer), accel.py.
- M1 first look. Event = state E steps left off the visited tape (4 new cells per left turn: E,B,C,F). c dumper
  resets/dump.c, block view resets/bl.py (tape as lengths of blocks of ones, compress words up to 40 blocks).
  Tape at an event: `3 (1 3 1 5 5)^n | irregular | runs (3)^k separated by 1 or 5 | 00`. Ordinary pair of events:
  n + 1, the last run of 3s loses 3 blocks (the right part moves 12 cells right against a fixed right end), the 1/5
  separators alternate each event. Reset events (tape starts `1 00 11`): steps 6443, 52596, 65233, 1072500, 42678053,
  106638874, 201754341, 921618056 (not tenfold). After a reset the left part is (3 1 3 1 3 5 5 3 5 5 3 1 3 1 3)^m.
  The right part is nested: periodic words of 15, 30.. blocks, then runs of 3s of growing length. Not `w^N T u^M`.
- M1 mechanism found (by micro trace, resets/micro.py, turns.py):
  * Right sweep (state A): pure shift, every 0 moves one cell right; `A>00` passes a double zero; at the right end
    `1^k A>000 -> <E 1^(k+2) 00`.
  * Left sweep: the head moves two cells at a time (E on the right cell of a pair, D on the left). Pairs: 01 -> 11,
    11 -> 10 (regular). So on a tape of odd blocks with single zeros a round trip = complement (11 <-> 10) and shift
    by one pair: the content just moves right 2 cells per round trip and is eaten by the right end. W0 = 1 3 1 5 5
    (10 pairs) is made at the left end, 10 cells per 3 round trips (= one event).
  * E on a 0 (pair x0) is the only irregular case = parity defect (even block or 00). Pair 10: -> 01 and the head turns
    right (A) = a bounce at an inner point; pair 00: looks at the next pair: 01 00 -> 10 01 go on; 11 00 -> 10 10 and
    bounce; 00 00 -> 10 10 and bounce (the left end, 4 new cells); **10 00 -> HALT** (F reads 1).
    So the machine halts iff an E-sweep lands on the last 0 of `1000` (three zeros inside the tape, right alignment).
  * Long events = a defect that the head bounces on (inner left wall), moving left one block per bounce, while the
    right end keeps eating 2 cells per bounce; what is right of the defect is new content of the next level. Nested.
- M1 first test, coarse form: random tapes of blocks 1,3,5,(7) or 1..5 with single zeros, A at the left end,
  1200 trials x 3e6 steps: no halt (resets/rnd.c). Random bit tapes do halt (they contain 000), all early.
  "E reads 0" in 1e9 steps of the real run (resets/ctx.c): 474k times; with 0 to the left (pair 00) and non-blank
  further left only 129 times (contexts 01110|E0 115, 11110 4, 11010 2, 00010 8); the halting context 100|E0 never.
  => looks like a robust regular invariant may exist. Plan: FAR-style certificate (DFA on one side read from the tape
  end, saturated NFA on the other) with a DFA that tracks parity from the right end + a window; tools/lean/TM/CTL.lean
  can check such a certificate (closed set of (state, left NFA state, right NFA state)).
- FAR with DFA = (parity, window of k<=6 bits), both sides: fails (far.py; absbfs.py shows why: a bit window
  forgets block parity and the blank end). Next: closed tape language whose automaton states are windows of K *runs*
  (run-length coded, lengths exact up to a cap, above the cap only the parity) on each side of the head (rlectl.py).
  Reason: in run-length terms everything is local (regular sweep keeps blocks odd; a defect is an even block / 00).
- rlectl.py (windows of K runs, lengths exact to C1 then parity): K=2..4 reach a halting abstract configuration,
  K=5,C1=5 gives up at 3e6 abstract configurations. Reason (realabs.py): the real run visits 4,821 abstract
  configurations (K=4, 3e6 steps), the closure 406,469: windows from the left-end zone get glued to inner windows.
  No certificate. (far.py fails for the same reason: popping a cell beyond the window is unconstrained.)
- M1 first test, fine form (pert.c): real tapes at events 200, 700, 1500 (steps 3.8e6, 4.5e7, 2.3e8) with one
  cell flipped / deleted / a 0 or 1 inserted / two cells flipped / a 1 next to a 0 cleared (makes 00):
  3 x 6 x 200 = 3600 perturbed tapes, 2e6 steps each: **no halt**.
- M1 Lean (kernel), lean/check.sh ALL CHECKED (22 s): Rules.lean now 17 rules (py/rules.py): sweeps over the
  two zone words (a_w0, d_w0: 20 cells; a_w1, d_w1: 60 cells), a_zero, a_z2, a_turn, e_bounce, e_z2_pass,
  e_z2_bounce, e_end, e_prehalt.  Sweep.lean (hand-written): e_pair, sweep (regular left sweep over ANY list of
  pairs 01/11), prehalt (3 steps before any halt: E on 0 with 100 to the left), pre_of_halts,
  nonhalting_of_no_1000 (if the run never shows `1 0 0 E>0`, no halt), halts_of_1000.
- M1 long plain run (c/resets.c, 560 s): no halt to step 61,568,762,133 (10th reset). Resets at 6443, 52596,
  65233, 1072500, 42678053, 106638874, 201754341, 921618056, 18930310428, 61568762133. "E on 0 with 0 on its left,
  inside the tape": 285 times; after step 3.6e7 always context 101110[0]10 (rule e_z2_bounce); never 100[0].
  Zone words: 20, 60, 180 cells (5, 15, 45 blocks).
- M1 written up: README.md, status.json (decision open; new claims: 2 kernel, 4 trusted, 1 heuristic),
  explainer sections structure / sweeps / halting rewritten; build_explainer/build_status pass; check.sh ALL CHECKED.

## Machine 1: result
- Not a closed set. (a) no acceleration beyond plain C (6.1e10 steps); the tape is NOT `zone w^N T u^M tail`: zones nest
  without bound, events last from 7 tape lengths to 7.4e9 steps. (b) first test: neighbours do NOT halt (0 of 4800).
  (c) no exact cycle seen; BFS over (tail, remainder) has no finite node set; two regular-invariant searches fail.
  (d) Lean kernel: 17 rules, general pair sweep, halt iff-pattern reduction `nonhalting_of_no_1000`.
- What would close it: an invariant excluding `1 0 0 E>0` (see README "For later").

## Machine 2 log
- start M2 (bounded time). Halt = F reads 1; F only from A1 -> 0RF, so a halt needs `A>1 1`.
- M2 (c/dump.c, py/words.py): tape at left-end events `1 000 (10)^3 010 (01)^5 (10)^N rest`; N +3 per left turn (3696
  at turn 1241 = 1e9 steps); rest 375 / 2275 / 8433 / 15560 cells at turns 31 / 151 / 601 / 1241: NOT a bounded zone.
  490 of 530 runs (01)^k (k >= 3) at 1e9 have k divisible by 3.
- M2 first test (c/pert.c, real tapes at left turns 150, 500, 1000; 200 changes each; 3e6 steps): halts 83/600 one cell
  flipped, 15/600 one deleted, 1/600 a 0 inserted, 13/600 a 1 inserted, 148/600 two flipped.  => neighbours HALT.
- M2 Lean: Halt.lean (kernel): prehalt (A>1 1 one step before any halt), nonhalting_of_no_A11, halts_of_A11. check.sh
  ALL CHECKED. M2 plain run: no halt in 5e10 steps (lo -16432, hi 144925). rlectl K=2..7: halting abstract config.
- M2 README/status.json updated (decision open). M2 not taken further: no bounded zone, so no node set.

## Machine 1: correction and last attempts (about 12:20 to 12:45 UTC)
- CORRECTION to "(b) neighbours do NOT halt (0 of 4800)": true for the 3600 perturbed real tapes; FALSE for block
  tapes in general. Smallest example: cells `111011`, A on the first cell, HALT (F reads 1) after 655 steps
  (py/small.py). Path: left zone `1 00 1 1`, row 3 on the 0 behind the single 1 gives `1 000 1`, next aligned left
  sweep halts. c/rnd.c, seed 3, 2000 tapes each, 3e6 steps, A at left end, n = 2,3,4,6,8,12,20,30 blocks:
  odd lengths 1,3,5,7: halts 0,29,0,3,3,0,0,0; lengths 1..5: 62,14,0,4,2,0,1,1. The earlier 0 of 1200 at 30 blocks was
  a sample too small for a rate near 1/2000.
- c/leftzone.c (1e10 steps): where E reads a 0 near the left end, only a few (first cells, E offset) forms occur:
  `1010101111` +3, `111010111010` -1, `101110111110` +1 (regular cycle); `100...` with +6, +8, +2, -1 (resets).
  Precursor `1 0 0 1 [0]` with E on that 0: never.
- py/rlectl2.py (product domain: K runs near the head + J runs at the far end + number of even blocks capped at m +
  parity): (K,C1,C0,J,m) = (5,3,2,6,2), (4,3,2,8,2), (6,3,2,6,2): halting abstract configuration;
  (4,5,3,4,2), (4,5,3,6,2), (5,5,3,6,3), (4,5,3,8,3): gave up at 3 to 4 million configurations. Rest of the grid stopped.
  py/realabs2.py: the abstraction does not separate the real tape from short block tapes, and those really halt.
- README.md and status.json corrected accordingly (claim retitled "Perturbed real tapes do not halt; small tapes of
  blocks do"; key number 0 of 3,600; four searches). Builders pass, check.sh ALL CHECKED for both machines.
- Decision: open (both machines).
