# Draft busycoq PR: 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE halts

Not opened upstream. Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/claude/project-thread-kihhxw
(one commit, 594cece, on BB6 33209bc). File: `verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v` (1,272 lines).

Title: Prove 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE halts

```text
This adds a halting proof for the BB(6) holdout
1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE (bbchallenge id 172044), in one
self-contained file, verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v
(1,272 lines, Module M172044). The final theorem is

    Theorem halts_172044 : halts tm c0.

Behaviour. Look at the tape each time the head, in state A, steps onto a fresh
cell at the right end (a visit). Writing n for (011)^n, the tape is a list of
counters separated by 11 (read as bit 0) or 01 (bit 1):

    ... n_k s_k ... n_1 s_1 n_0 0 A>

and one visit is a binary increment of the bits s_k ... s_1. The lowest 0 bit
is set, n_i loses 1, every cleared bit moves one unit to the counter on its
left, and n_0 gains 2. In the coordinates N_0 = n_0 - s_1,
N_j = n_j + s_j - s_(j+1), counter j is a fuel tank that loses one unit every
2^j visits. When a tank runs low, or the bits overflow, a few visits follow no
closed rule (the words between counters change, counters merge or split), and
then a zone is back. After about 9.6e65 visits the odometer is the whole tape,
215 counters with every bit 1, and the carry falls off the left end: F reads a 0
there.

Proof.

- Sim: a run-length simulator for any machine. A tape is two stacks of items, a
  cell or a run w^n; one round is a transition, a run crossed in one go when one
  or two copies of its word are crossed in the same state, or a copy unpacked.
  The leftward half is the rightward half run on flip tm (no axioms: the file
  uses its own flip-twice lemmas instead of flip_involutive).
- Zone: visit, the visit rule above, for every number of counters, every count
  and every tape to the left (induction on the carry).
- Jump: V visits at once in closed form, for every V after which the bits have
  not overflowed and every N_j is still at least 2.
- Mac: two block rules that each cross a whole counter level in one round, for
  every k and m: D moving left over 1 0 (011)^k 1, and C moving right over
  (100)^m 1 0 1 1 0. Almost all of the work is the overflow visits, where the
  head walks across about 73 levels and back. These two rules bring the run from
  about 89 million rounds to 19,026,768.
- Run: at every visit the tape left of the head is put in a canonical form. The
  simulator parses a zone, picks V, and checks the hypotheses of jump by
  re-encoding the zone and comparing, so the parse is not trusted. round_next
  and round_halt prove every round sound, and run (fuel a positive, recursion on
  its bits) gives run_sound.
- Halt: run_halts : run 33554432 start = RHalt, by vm_cast_no_check, is the only
  computation. It meets F0 after 19,026,768 rounds (86,734 jumps, 116,182 visits
  simulated).

Checking. Coq 8.18.0. The file compiles in about 2 min 45 s after the busycoq
core (run_halts about 160 s, peak memory about 585 MB). Print Assumptions
M172044.halts_172044: Closed under the global context.

The machine halts after
853177647932005270554892218084645935472995035642746848454477793277027802995098762076895667304703808111420498351739937140047615589683
steps (about 8.53e131). That count was computed by separate simulators and is not
proved in this file.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

Notes for you:

- The same proof exists in Lean in our repository (holdouts/1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE/lean). If you want the PR to mention it, a line such as "A Lean version of the same argument is at <link>" could go before the disclosure.
- I'm writing a step-counted version that would prove the exact number of steps. If it lands before you open the PR, the step-count paragraph can be changed to say it is proved.
- The branch name `claude/project-thread-kihhxw` differs from the fork's other branches (`bb6-halt-...`). It can be pushed under `bb6-halt-1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE` before opening, if you prefer.
