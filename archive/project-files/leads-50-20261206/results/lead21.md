# Lead 21: port the two Lean halt proofs to Coq — already done (stale lead)

Checked 6 Dec 2026 against a fresh clone of ccz181078/busycoq, branch BB6 (head 69c20cb):

- 1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB: verify/M_1RB1LE_0LC1RE_HHH1LD_0RD1LA_0RF1RF_1RA0LB.v,
  added by our commit edca3f4 (16 Nov, PR #75), revised by ccz181078 in 808e238 (28 Nov). Theorem `halt : halts tm c0`.
- 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE: verify/M_1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_HHH1LE.v,
  added by our commit 594cece (16 Nov, PR #76), revised by ccz181078 in 964ce4e (28 Nov). Theorem `halts_172044`.

Both Coq proofs also sit in busy-beaver-explorer under holdouts/<machine>/coq/ (the 172044 one there additionally proves the exact step count).
Nothing to port. Repo patch recording the upstream merge: merge-train/incoming/lead21-coq-upstream-status.patch.
