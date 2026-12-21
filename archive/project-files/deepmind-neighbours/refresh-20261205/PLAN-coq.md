# Plan: Coq non-halting proof for 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA

Base: busycoq BB6 69c20cb, verify/PR_TranslatedCounter.v. Its `Section Gen` lemmas that do not use `exhaust`
(all the bounded rules, RP/IInc machinery, incKQ, count_maxQ, sweep, rcopy, restart, s2_phase, ...) hold for the
holdout: holdouts/<holdout>/busycoq/TCNeighbour.v discharges 35 of the 36 hypotheses with busycoq's parameters.
The level part (`LevD`, `Step`, `Glue`, `Lvl`, `Pc`, step17..stepO_all, nonhalt_of_base) does not transfer.

Facts (EPOCHS.md, epochs/*):
1. Main epochs (base D2, counter at maximum): 7, 22, 52 digits, n -> 2n+8 (busycoq: n -> 2n+2).
2. Fixed left prefix P = 1^3 0 1^2 0 1^5 after step 724; cells <= 17 never change after step 4,060,036.
   Every restart (A reads 0, long zero run right) happens right of P; busycoq's restarts on blank (seed).
3. Stage-2 trail blocks 1^(k+2) 0 1 1 0 (S2T) are swept into 0^k 1^6 (S3B) down to P, as in busycoq's `sweep`.
4. One epoch 7 -> 22 digits takes ~85 counter jumps; its full phase trace is epochs/trace_hold.txt
   (TM1's corresponding stretch: epochs/trace_tm1.txt). The main counter is built with a trail block
   P 0 1^1322 0 1^2 0 still left of the wall (busycoq's has blank there).

Proposed architecture:
A. New invariant LevH n E W d N R T: from `P A> 0^N r` (P frozen) the machine reaches
   RecT (P <* T <* 1^R) (TDig D2) W d r, with T a list of S2T-shaped blocks (empty at 7 digits).
B. A seed lemma for P (replaces `seed`): `P <{{A}} [0] *> r -->* P {{A}}> [0;0] *> r`-style, read off the trace at
   macro 547271-547646.
C. Phase lemmas for one epoch, in the order of trace_hold.txt, each reusing busycoq's generic lemmas
   (fire*, s2_phase, sweep, restart, cycle, merge, climb_n, settle) with the holdout's merge words.
D. Level arithmetic for n -> 2n+8 and the wall/zero bookkeeping (busycoq's HP/HxZ/Hk2 analogues), checked first
   numerically against epochs/holdacc.txt (walls 40097, ~2^44.06, ~2^99.6).
E. Base case: the run to the 7-digit epoch (545,235 macro steps; plain simulation ~3e6 steps) by `es'`/`execute`.
Estimate: a new development of the size of busycoq's Step+Glue (~2,500 lines). Best done in a fresh thread.
