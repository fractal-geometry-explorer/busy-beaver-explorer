# Draft upstream PR: Eqv_F11Shield (written 9 Dec 2026)

Status: submitted upstream by the user on 9 Dec 2026 as https://github.com/ccz181078/busycoq/pull/142.

Target: ccz181078/busycoq, base `BB6`.
Source: https://github.com/fractal-geometry-explorer/busycoq, branch `claude/project-thread-o3atyc` (one commit, 55e70c2, on fork BB6 5461f3f). One file: `verify/Eqv_F11Shield.v` (580 lines; a copy is next to this file).

Coverage check: the busycoq equivalence scan of 4 Dec 2026 (upstream BB6 69c20cb plus open PRs up to #127; notes/busycoq-eqv-scan-20261204) has the two machines in two different classes: tm with 1RB---_0RC0RF_0RD0RA_1RE0RD_1LF0LE_1RC0LE (`Eqv_v3.v`, TM1); tm' with five non-holdout machines (`Eqv_v3.v` TM4, TM24, TM74; `Eqv_Misc.v` TM52, TM53). Nothing links the two classes. Before opening, re-run `grep -l "0RC0RF_0RD0RA_1RE0LB_1LF0LE\|1LC0RA_0LF0LD_1LE---_0LC0LB" verify/*.v` on current upstream BB6 and look at open PRs newer than #137.

Checked: `coqc -Q . BusyCoq -Q ./BigInt BigInt Eqv_F11Shield.v` in about 3 s (Coq 8.20.1, after `make -f Makefile.coq Individual62.vo`); `Print Assumptions F11Shield.eqv`: closed under the global context; `coqchk` accepts it (coqchk.log).

## Title

Eqv_F11Shield: 1RB---\_0RC0RF\_0RD0RA\_1RE0LB\_1LF0LE\_1RC0LE halts iff 1RB0RA\_1LC0RA\_0LF0LD\_1LE---\_0LC0LB\_1LA0RE halts

## Description

```text
This adds verify/Eqv_F11Shield.v, which proves that two BB(6) holdouts
halt together:

    tm  = 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE   (bbchallenge 21494)
    tm' = 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE   (bbchallenge 142609)

    Lemma F11Shield.eqv : halts tm c0 <-> halts tm' c0.

Print Assumptions: closed under the global context. About 3 s with Coq
8.20.1; coqchk accepts it. Neither machine is decided. The two
equivalence classes it joins already exist in busycoq: tm is equivalent to
1RB---_0RC0RF_0RD0RA_1RE0RD_1LF0LE_1RC0LE (Eqv_v3.v, TM1), and tm' is
linked to five non-holdout machines by Eqv_v3.v (TM4, TM24, TM74) and
Eqv_Misc.v (TM52, TM53).

Idea.
- tm' is tm started in state E, mirrored, with states renamed
  (E F C D A B -> A B C F D E). So it is enough to show that tm halts
  from E iff it halts from A (partner, via Flip and Permute; flip (flip
  tm) is related to tm by Perm, so no functional extensionality).
- After 73 steps from E and 152 from A both runs are in F on the same
  right part 1101, and the parts left of the head are
      E run: (10)^2 110101011010
      A run: (10)^2 11010101010101011010
  (the A run's is the E run's with 01010101 inserted). Right of the head
  both runs develop an irregular region that we do not understand. The
  proof never looks at it.
- Cut the tape just left of the head. Left of the cut the tape is always
  (10)^m t: a block that grows by one pair at each visit to the far left
  end, then a short tail t. The head can cross the cut leftwards only in
  B, E or F. A list of 26 pairs of tails (with the parity of m) is closed:
  for each pair and each entry state, both runs come back across the cut
  in the same state, with a pair from the list again, and the right part
  as it was.
- Section Shields proves, for any machine, that such a closed relation
  between left parts (a "shield") makes the two runs halt together
  whatever the right part does (halts_iff_shield, by strong induction on
  the halting time).

Proof.
- sweepL, sweepR, gadget: a visit by E to the block (10)^m sweeps to the
  far end, adds a pair and comes back after 4m+3 steps, in A if m is even
  and in F if m is odd.
- asim is an abstract run on (10)^m t knowing only the parity of m and a
  lower bound for it; a visit to the block is one step (gadget), and a
  left move onto the block in another state moves its last pair into the
  word. asim_sound relates it to the machine.
- allOK (vm_compute) checks the 26 pairs x 3 entry states with asim; visit
  and shield turn that into Shield tm P.
- start_E, start_A by cconfig_evstep_dec_spec + vm_compute; P_start;
  halts_E_iff_A; eqv.

Sources and credits.
- Machines, their bbchallenge ids and holdout status: bbchallenge's list of
  BB(6) holdouts (https://bbchallenge.org, BB6_holdouts_608.txt).
- busycoq itself (this repository, BB6 branch): TM.v (halts_in,
  within_halt, preceeds_halt, with_counter, halts_evstep_iff,
  strong_induction from Helper.v), Flip.v and Permute.v (flip_halts,
  Perm, perm_halts), Individual62.v (TM_from_str, cconfig_evstep_dec_spec,
  lpow_shift2). The existing equivalences cited above are from Eqv_v3.v
  and Eqv_Misc.v.
- The pairing of the two machines (one tape is the other's with a word
  inserted), the 26 pairs and the shield argument come from our own
  earlier work, first proved in Lean 4 (next paragraph). No other outside
  work was used.

The same statement is proved in Lean 4 (kernel only) as halts_iff_partner
in holdouts/1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/lean/Shield.lean of
https://github.com/fractal-geometry-explorer/busy-beaver-explorer, with the
generic shield theorem in tools/lean/TM/Shield.lean; py/shield.py in the
same machine folder finds the 26 pairs.
```

Notes: self-contained, needs only Individual62 and its dependencies; no Makefile change (other Eqv_*.v are not listed). The fork commit carries Co-Authored-By / Claude-Session trailers. The Lean files are in the merge-train patch `f11-shield.patch` and reach the explorer's main only when that patch lands; open the upstream PR after that, or drop the last paragraph's file paths.
