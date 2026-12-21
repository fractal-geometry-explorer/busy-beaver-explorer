# Draft upstream PR 1 of 2: Eqv_CarryWave (written 8 Dec 2026)

Status: draft for the user to review. NOT opened upstream. Open this one first.

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-zsz09z` (fork PR 4). One file: `verify/Eqv_CarryWave.v`.
Coverage check (8 Dec 2026): upstream BB6 (69c20cb) and every copied open PR up to #137 have no proof linking these two machines (BB6 links each to non-holdout machines only: `Eqv_WordPairs.TM77`, `Eqv_v2.TM2418`/`TM2541` for tm1, `Eqv_v3.TM450` for tm2, in separate classes).

Title: Eqv_CarryWave: 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF halts iff 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF halts

```text
This adds verify/Eqv_CarryWave.v, which proves that two BB(6) holdouts halt
together:

    tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF   (bbchallenge 141118)
    tm2 = 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF   (bbchallenge 41157)

    Theorem CarryWave.halts1_iff : halts tm1 c0 <-> iter_halts next [26; 13; 9; 6].
    Theorem CarryWave.halts2_iff : halts tm2 c0 <-> iter_halts next [26; 13; 9; 6].
    Theorem CarryWave.eqv12 : halts tm1 c0 <-> halts tm2 c0.

Print Assumptions CarryWave.eqv12: closed under the global context. Neither
machine is decided; this turns two open holdouts into one question. The
tables are several transitions apart even up to renaming states, so no
table-level reduction links them (BB6 links each to some non-holdout
machines in Eqv_WordPairs, Eqv_v2 and Eqv_v3, but in separate classes).

Behaviour. The two machines write the same tapes, with other states and a
different run back to the right end. The tape is a list of digits, blocks of
1s each followed by one 0. At a cycle start the four lowest digits are
14 7 6 4 at the right end. A cycle adds 48 to the next digit x and starts a
carry wave of value a = x+61 on it. The wave walks left one digit per pass,
zigzagging inside the digit:
  - odd a = 2j+3 on a digit y: the digit j+2 stays behind, the wave goes on
    with value y+j+1;
  - even a = 2j+2: the digit becomes j+4, its left neighbour y+j+1, and the
    head runs back to the right end, to the next cycle start;
  - at the left end y = 0; there a = 1 halts.
So the machines halt iff the value the wave brings onto the leftmost digit is
ever 2^t - 1.

Proof.
- next / wave / waveL are the map (waveL with explicit fuel; waveL_fuel
  shows any fuel above a gives the same answer).
- Section Sim composes five rules (cycle, odd wave, even wave, left end,
  halt at value 1) into halts_iff from TM.v, for any machine that has them.
- Step rules for every value of their parameters by execute_with_shift_rule;
  the zigzags and the runs back to the right end by induction.
- The two cycles (5369 and 5009 steps, with the next digit and the rest of
  the tape as variables) by execute; the runs from blank tape to the first
  cycle start (6517 and 6053 steps) by multistep_c and vm_compute.

Check: in verify/, after building Individual62 and its dependencies,
coqc -Q . BusyCoq Eqv_CarryWave.v (about 5 minutes with Coq 8.20.1, almost
all in the two cycle lemmas). coqchk accepts it.

Sources and credits.
- Machines, their bbchallenge ids and holdout status: bbchallenge's list of
  BB(6) holdouts (https://bbchallenge.org, BB6_holdouts_608.txt of 30 Oct 2026).
- busycoq itself (this repository, BB6 branch): Individual62, halts_iff and
  iter_halts of TM.v, the execute / execute_with_shift_rule tactics, and the
  run-from-blank pattern (without_counter + multistep_c_spec + vm_compute)
  as already used in e.g. BC.v and BLECv5.v.
- The digit map and the cycle/wave rules come from our own earlier Lean 4
  proof (next paragraph); no other outside work was used.

The same statements are proved in Lean 4 (kernel only) in
holdouts/<machine>/lean/Wave.lean of
https://github.com/fractal-geometry-explorer/busy-beaver-explorer.
Iterating the map exactly, no wave reaches the left end with value 1 in the
first 4.6*10^24 cycles (about 9*10^52 steps of tm1).
```

Notes: self-contained, needs only Individual62 and its dependencies; no Makefile change (other Eqv_*.v are not listed). Fork commits carry Co-Authored-By / Claude-Session trailers.
