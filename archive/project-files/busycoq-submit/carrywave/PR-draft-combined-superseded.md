# Draft upstream PR: Eqv_CarryWave (written 8 Dec 2026)

Status: draft for the user to review. NOT opened upstream.

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-zsz09z` (one commit on the fork's `BB6`; fork PR 4, open, not merged). One file: `verify/Eqv_CarryWave.v`.
Coverage check (8 Dec 2026): upstream BB6 (69c20cb) and every copied open PR up to #137 have no proof linking any two of the three machines. BB6 has equivalences of each with non-holdout machines (`Eqv_Misc.TM6`, `Eqv_WordPairs.TM77`, `Eqv_v2.TM2418`/`TM2541`, `Eqv_v3.TM450`), but those form three separate classes (2, 8 and 6 machines); this file joins them.

Title: Eqv_CarryWave: three BB(6) holdouts halt iff one carry-wave map gets stuck

```text
This adds verify/Eqv_CarryWave.v, which proves that three BB(6) holdouts halt
together:

    tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF   (bbchallenge 141118)
    tm2 = 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF   (bbchallenge 41157)
    tm3 = 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF   (bbchallenge 141594)

    Theorem CarryWave.halts1_iff : halts tm1 c0 <-> iter_halts next [26; 13; 9; 6].
    Theorem CarryWave.halts2_iff : halts tm2 c0 <-> iter_halts next [26; 13; 9; 6].
    Theorem CarryWave.halts3_iff : halts tm3 c0 <-> iter_halts next [26; 13; 9; 6].
    Theorem CarryWave.eqv12 : halts tm1 c0 <-> halts tm2 c0.
    Theorem CarryWave.eqv13 : halts tm1 c0 <-> halts tm3 c0.

Print Assumptions: closed under the global context. None of the three is
decided; this turns three open holdouts into one question. The tables are
several transitions apart even up to renaming states, so no table-level
reduction links them (BB6 already links each of them to some non-holdout
machines in Eqv_Misc, Eqv_WordPairs, Eqv_v2 and Eqv_v3, but in three
separate classes).

Behaviour. The tape is a list of digits, blocks of 1s each followed by one 0.
At a cycle start the four lowest digits are 14 7 6 4 at the right end. A
cycle adds 48 to the next digit x and starts a carry wave of value a = x+61
on it. The wave walks left one digit per pass:
  - odd a = 2j+3 on a digit y: the digit j+2 stays behind, the wave goes on
    with value y+j+1;
  - even a = 2j+2: the digit becomes j+4, its left neighbour y+j+1, and the
    head runs back to the right end, to the next cycle start;
  - at the left end y = 0; there a = 1 halts.
tm1 and tm2 write the same tapes (a zigzag inside the digit, with different
states and a different run back). tm3 runs the same orbit differently: a gap
of two 0s moves left, one round moves a 1 from the block at the gap to each
neighbour, and the block at the gap holds a+1 ones. So the machines halt iff
the value the wave brings onto the leftmost digit is ever 2^t - 1.

Proof.
- next / wave / waveL are the map (waveL with explicit fuel; waveL_fuel
  shows any fuel above a gives the same answer).
- Section Sim composes five rules (cycle, odd wave, even wave, left end,
  halt at value 1) into halts_iff from TM.v, for any machine that has them.
- Step rules for every value of their parameters: execute_with_shift_rule
  (zigzags, rounds, crossing a digit). Zigzags, rounds and the runs back to
  the right end by induction.
- The three cycles (5369, 5009 and 6300 steps, with the next digit and the
  rest of the tape as variables) by execute; the runs from blank tape to the
  first cycle start (6517, 6053 and 7741 steps) by multistep_c and
  vm_compute.

Check: in verify/, after building Individual62 and its dependencies,
coqc -Q . BusyCoq Eqv_CarryWave.v (about 9 minutes with Coq 8.20.1, almost all of
it in the three cycle lemmas).

The same statements are proved in Lean 4 (kernel only) in
holdouts/1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF/lean/Wave.lean,
holdouts/1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF/lean/Wave.lean and
holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean of
https://github.com/fractal-geometry-explorer/busy-beaver-explorer.
Iterating the map exactly, no wave reaches the left end with value 1 in the
first 4.6*10^24 cycles (about 9*10^52 steps of tm1).
```

Notes for whoever opens it:
- The file is self-contained and touches nothing else; it does not need adding to the Makefile (other Eqv_*.v files are not listed there either). It only needs Individual62 and its dependencies.
- Tested on both the fork's BB6 (based on upstream 33209bc) and on upstream BB6 69c20cb.
- The commit on the fork carries Co-Authored-By / Claude-Session trailers; drop or keep them as you prefer when opening upstream.
