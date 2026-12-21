# Draft PR: 1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- never halts

Not opened upstream. Branch on the fork:
https://github.com/fractal-geometry-explorer/busycoq/tree/claude/project-thread-r7cymr
(one commit, `eea7990`, on top of the PR 130 branch `claude/project-thread-upzz5x`, which adds H112769).
It depends on PR 130 (H112769_*.v): open it after PR 130 is merged, or as a stacked PR that says so.

Title: Prove 1RB0RE\_1LC1RD\_1LA0LC\_0RA1RF\_1RD0LB\_1RA--- nonhalting (another start of #130's machine)

```text
This adds a nonhalting proof for the BB(6) holdout
1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA--- (bbchallenge id 152969), in one file,
verify/H152969.v (68 lines). It builds on the proof of
1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- (id 112769) in #130 and needs that PR.

Idea. Rename this machine's states A, B, C to B, C, A and exchange left and
right: the table becomes the table of 112769. So the run from blank tape is
the mirror image of 112769's run from blank tape started in state B instead
of A. (The same trick as #137, which proves one start of a table inside the
machine of another start.)

Proof.
- start_B: 112769's table, started in B on blank tape, is after 77,699,191
  steps at the clean phase start
      cfg 2 (lv 0 3912 (encs [(2, 6)] (tl 9)))
  i.e. 0^inf C> 0 1 0 (110)^2 1111 11100 (100)^3912 (110)^2 11 (100)^6 t9:
  counter p = 2, front level (0, 3912), one big level (2, 6) and tape end 9.
  Checked by `run 77699191` (multistep_c under vm_compute, about 30 s).
- fam_B: that configuration is in H112769_OneRun.Fam (p even,
  5p + 40 <= 3912, (2, 6) is a big level, tape end 9 is one of the 32).
- nonhalt_B: multistep_nonhalt + progress_nonhalt with famStep, exactly as
  H112769_OneRun.nonhalt does from step 58,429 of the run from A.
- perm_sigma: Perm (flip tm152969) tm sigma, sigma = A->B, B->C, C->A, checked
  case by case.
- nonhalt: ~ halts tm152969 c0, from flip_halts and perm_halts (no
  flip_involutive, so no functional extensionality).

Before step 77,699,191 the run from B goes through the same regimes as the
run from A (clean phases y -> 4y/3, the y = 1 regime with its secondary
bouncers), but behind levels and tape ends that are not in Fam; the step was
found by testing every sweep start of the run against the three shapes of
Fam.

Checked with Coq 8.18.0: coqc H152969.v takes about 60 s (2.7 GB peak, for
the vm_compute run) after the H112769 files.
Print Assumptions nonhalt: Closed under the global context.
```

Notes for the person (not part of the PR text):
- The same result is proved in Lean, kernel only, in busy-beaver-explorer
  (`holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/lean/SibKernel.lean`).
- The commit author is Claude <noreply@anthropic.com>, as for PR 130; amend if you open it under your name.
- No PR was opened, not even on the fork.
