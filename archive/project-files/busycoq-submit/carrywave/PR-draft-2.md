# Draft upstream PR 2 of 2: Eqv_CarryWave3 (written 8 Dec 2026)

Status: draft for the user to review. NOT opened upstream. Open after PR 1 (it needs Eqv_CarryWave.v); until PR 1 is merged its diff also shows PR 1's file.

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-zsz09z-tm3` (fork PR 5, stacked on fork PR 4). One new file: `verify/Eqv_CarryWave3.v`.
Coverage check (8 Dec 2026): no proof in upstream BB6 (69c20cb) or open PRs up to #137 links this machine to either G07 machine (BB6 links it only to 1RB0LB_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF in `Eqv_Misc.TM6`).

Title: Eqv_CarryWave3: 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF halts iff 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF halts

```text
This adds verify/Eqv_CarryWave3.v, which proves that the BB(6) holdout

    tm3 = 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF   (bbchallenge 141594)

halts from blank tape iff the carry-wave map of Eqv_CarryWave.v gets stuck,
and so iff tm1 = 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF halts (and iff
its twin tm2 halts, by CarryWave.eqv12):

    Theorem CarryWave3.halts3_iff : halts tm3 c0 <-> iter_halts next [26; 13; 9; 6].
    Theorem CarryWave3.eqv13 : halts tm1 c0 <-> halts tm3 c0.

Print Assumptions CarryWave3.eqv13: closed under the global context. Neither
machine is decided. The tables are 6 to 8 transitions apart even up to
renaming states, and tm3 does not write tm1's tapes step by step, so no
table-level or local simulation links them; they run the same orbit.

Behaviour. tm3's tape is a row of digits with one gap, two 0s side by side,
the head in state B on the second. One round moves two 1s out of the block at
the gap, one to each neighbour. An even block is used up and the gap moves on
to the block on its left; an odd block keeps one 1, the gap closes, and D runs
to the right end of the tape to start the next gap. tm1's wave of value a is
tm3's gap at a block of a+1 ones: an odd wave value passing on is an even
block passing on, an even value stopping is an odd block closing, and the
halt at value 1 is the halt at block 1.

Proof. The five rules of CarryWave.Sim are proved for tm3: rounds by
execute_with_shift_rule and induction, the run to the right end by
induction, the cycle (6300 steps, symbolic) by execute, the run from blank
tape (7741 steps) by multistep_c and vm_compute. CarryWave.sim_halts_iff
then gives halts3_iff.

Check: in verify/, after Eqv_CarryWave.vo,
coqc -Q . BusyCoq Eqv_CarryWave3.v (about 3 minutes with Coq 8.20.1).
coqchk accepts it.

Sources and credits.
- Machines, their bbchallenge ids and holdout status: bbchallenge's list of
  BB(6) holdouts (https://bbchallenge.org, BB6_holdouts_608.txt of 30 Oct 2026).
- busycoq itself (this repository, BB6 branch): Individual62, halts_iff and
  iter_halts of TM.v, the execute / execute_with_shift_rule tactics, and the
  run-from-blank pattern (without_counter + multistep_c_spec + vm_compute)
  as already used in e.g. BC.v and BLECv5.v.
- The link between tm3 and tm1 was found by a screen for one machine's run
  inside another's, written after busycoq PR #137 by Alex Havrilla, which
  decided 1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE that way.
- The rules and the orbit correspondence come from our own earlier Lean 4
  proof (next paragraph); no other outside work was used.

Lean version: H141594.halts_iff_iter in
holdouts/1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/lean/SameOrbit.lean of
https://github.com/fractal-geometry-explorer/busy-beaver-explorer.
```
