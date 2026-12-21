# Why three PR 68 files failed to build (diagnosed 5 Dec 2026, 09:00 UTC)

Machines: 1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA, 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE,
1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC.

**Cause.** Our build (03:17 UTC, PR head 32b72d0, Lean v4.35.0-rc4) failed in the private lemmas
`noAdjNonPrim_D/_N/_L/_R` of each Proof.lean (`build68.log`, "Application type mismatch", 7 errors per file).
Each case `(t1, a) :: (t2, b) :: _, hv` ends with `refine ⟨…, noAdjNonPrim_X hv⟩`. The implicit `xs` of the
recursive call was inferred from `hv : validX ((t1,a)::(t2,b)::rest) = true`, i.e. the whole list, so the
term proves `NoAdjNonPrimRawNonComm spec (whole list)` where the second conjunct needs the tail
`(t2,b)::rest`. Four of the 26 passing files already wrote the call as `noAdjNonPrim_X (xs := (t2, b) :: rest) hv`;
the three failing files lacked the explicit argument. Not a soundness problem, only elaboration.

**Upstream status.** Tom Zahavy pushed exactly that fix to the PR as 89cebc9 (03:57 UTC, 35 lines in the 3
files, "pass explicit tail arg in noAdjNonPrim recursion for 3 OSWS proofs"). PR 68 was squash-merged to
cryptids main as ab67d84 (04:59 UTC); its tree is identical to 89cebc9. So no upstream note is needed.

**Not done here.** A local rebuild at ab67d84: it needs Mathlib built from source (~50 min on 4 cores;
cache.mathlib.org is blocked), which the next upstream-watch rebuild can include. Until then the three
should be recorded as "merged upstream, fix diagnosed, not yet rebuilt here".
