# Proving the jumps behind the event-26 glider (research notes, started 2026-12-07 16:00 UTC)

## What DeepMind's framework already proves
- `q4 tm t u w1 w2` (dm.lean:354): segment w1 absorbs t side-calls, passes u calls on to its right, and becomes w2.
  Compose with q3 (concatenation) and qP (sequential: t1+t2 calls).
  Single-call lemmas come from concrete runs: qb (call absorbed, returns in state A with H_R),
  qq (call passed through).
  Call boundary words: H_L=010101010 (left of head), H_R=101111.
- Digits: q0(p) ++ W^n with W=101111111. `qZ_open t xs` (dm.lean:530) gives t calls into a digit list,
  with digit-by-digit carries. qF has per-digit periods qD=6/12/4, use qM=1/3/1 and carry qy=0/3/1 per period.
  In group 1 digits, 12 calls in give 3 calls out, which is the 1/4 ratio of the countdown law.
- `.b` command = qC_many: the head is at the left end (U then blank on its left), then W^k, then digits.
  It needs u_out = 0, i.e. no call may reach past the last digit.

## How the explorer's "right end" maps onto this
- In the engine's lists, c[1][0] is next to the head. In a .b-ready config, digit 0 is the huge near block
  (~1e124 at explorer event 14). The explorer's k-th block from the blank end is digit (ndig-k).
- The explorer's unit = 4^(ndig-1) calls into digit 0, up to the phase details.
- A single call into the tail word '1' (after the last digit D8^4) does NOT return in state A.
  It exits left in state F (5) after 26 steps (tail.py). So far-end calls start a different wave, which DM's
  .b does not cover.

## Why the true-start search is slow
- From its 1.38M-command checkpoint, 600 commands: 560 scans, 37 macros, 3 .b
  (with t = 10^207.6, 10^87.2, 10^40.1 calls; 345 digits).
- Each .b ends when some digit runs out or a call would reach the tail. Then ~200 scans walk the head across
  the digits one block at a time.

## Open risk in the explorer chain
- The explorer's jumps only update the 40 blocks nearest the blank end; near blocks are left stale.
  The glider check only looks at the blank end, so stale near blocks may not matter. But the explorer never observed
  a near-end churn (digit 0 runs out about every 7e9 units at event 14), so the far-end effect of a churn is untested.
- start.pkl (explorer start) also came from an earlier jump run, so it is not anchored to the true orbit.

## Plan
1. Characterise the far-end cycle: what the F-wave does to each digit, and whether one far-end unit acts on the
   digit list as a fixed affine map.
2. If it does: write a new certified command (".bt": .b plus a tail cycle), with a Lean lemma by induction over cycles,
   built from qb/qq single-call lemmas proven by concrete runs.
3. Rerun the true-start search with the new command, which should then jump between far-end events like the explorer.
4. Check whether it reaches the glider. If it does, generate Lean, compile, and queue a merge-train patch crediting DeepMind.

## Update ~17:00 UTC: the explorer was not on the true orbit
- On the true orbit (glider-search config, 1.38M commands), the near region is far larger than in the explorer
  (345 digits up to 1e211, versus 194 digits around 1e124 at explorer event 14). Its far-end blocks are still small
  (1.0e7, 205286, 161), so it is at an early far-end stage.
- The explorer started from start.pkl, which itself came from an earlier jump run. So its far-end state was never
  anchored to the true orbit, and the event-26 glider shows only that such far-end states lead to a glider.
- On the true orbit, a .b command is a halving series (t, t/2, t/4, ...; try_b caps it at 400 terms). It is followed by a
  ~240-scan sweep that leaves the far end unchanged. The far end advances in bursts of ~200-500 units, about 1000 units
  per 10k commands.
- New job statec-explorer-anchored: the same explorer, started from the true-orbit config. If it also reaches a glider,
  the evidence is much stronger (the only remaining assumption is the countdown law across jumps, with the near end
  only sending calls).

## Update ~20:40 UTC: the anchored explorer joins the original path
- Anchored event 11 has the same far-end tail and the same next timers as the original explorer's event 9
  (960060758 vs 960060746.75 units; 1.5235e10; 2.9213e10). So the original start.pkl was on the true orbit,
  up to a ~12-unit phase offset, and the anchored run should replay events 9..26 and reach the same glider.

## Near region on the true orbit (what a proof would have to control)
- At counter-ready points there are ~341-346 near digits, all of size 1e205..1e211, with varying phases.
  Digit 0 is consumed and new digits of size ~k (~1e206-1e208) are born, so the digit count stays roughly level.
- Every unit, the near region turns its huge counts into calls. A jump proof needs a closed form for the near region
  over D units (D up to 1e24): that it never halts and sends exactly the calls the far end sees.
  This is the hard core: in effect a non-halting proof for a self-similar nested counter. Its per-unit behaviour is
  not translation-periodic (digit sizes change every unit).
- A "repeat command" over a periodic template (the first plan) does not apply directly: no template recurs
  in the near region.

## Update ~21:00 UTC: one picture for the whole tape
- Digit sizes fall smoothly from ~1e210 at the head end to ~1e2 at the far end. With 345 digits, 4^345 ~ 1e207,
  so every digit j has count ~ T_j * 4^(k_j), where k_j is its distance from the far end and T_j is its timer
  in units. Near digits have timers O(1), so they run out every few units: the "near churn" is the same
  countdown law at large k, plus new digits born at the head end (ndig 341 -> 347 in ~20k commands; new digits
  have size ~W^k, about 1e206-1e208).
- So a jump of D far-units also means about D near-end run-outs and births. The explorer skips these. It is still
  right about the far end, as the anchored run shows, because the far end sees only calls.
- Proof idea, not done: read the whole tape as one mixed-radix number, so that one unit is a fixed arithmetic
  step (decrement or increment). Then D units is closed-form arithmetic. This needs (a) a lemma for the
  near-end birth rule as a function of k and the front digits, (b) a representation invariant, and (c) a Lean
  proof that the unit map preserves it. Hard, but it is the standard shape of a counter-cryptid proof.

## Update 2026-12-08 13:40 UTC: toward a halting proof
- v3 predicts a halt at event 18 (see FINDINGS.md). A Lean halting certificate needs exact arithmetic over the whole run,
  which is ~1e11+ driver commands after the true-orbit checkpoint, so the run must be compressed by proved jumps.
- What must be proved: (1) the far-end countdown law over whole periods (DeepMind's qZ carry, per-digit periods);
  (2) a closed form for the near end over D units: front block W^k (k ~ 1e207) feeds a halving call series into
  ~345 digits (types D1..D21, counts 1e86..1e210); digits that run out are reborn and the front block grows.
- New job statec-blog logs every .b on the true orbit: k, digit count, call series, and digit changes aligned at the
  far end (approximate log10 values; exact replay from start.pkl). First target: the birth rule (what a digit
  becomes when it runs out, and how k grows).
- First readings from statec-blog (76 batches, 72k commands): a full batch (280-310 calls terms, every 1,300-4,000
  commands) always starts its halving series at t0 = k / 4^200 exactly, where W^k is the front block. Between full
  batches k changes by small rational factors (x2, x3, x4, x8, x14, x16, x12, x7, x1/4, x4/7, x2/3, x16/9, x9/4, ...),
  and the digit count grows slowly (343 -> 360). The far-end digit (j=0) cycles through D21/0, D18/1, D7/0, D19/1.
  Next: exact replay of a few consecutive full batches to get k' = (a k + b)/c and the digit updates exactly.

## Update 2026-12-08 14:40 UTC: the near end is Collatz-like; plan a decoupled proof
- Exact replay of full batches (exact.py): the front block k changes by exact small rationals between full batches
  (32/9, 7/2, 36/7, 11/9, 8/11, 1/2, ...), with the near digits reshuffling (D6 ~1e85 digit moving inward, etc.).
  This is Collatz-like: no closed form for the near region should be expected.
- Cost of a direct run to the predicted halt: v3 jumped 39,680,310 units in total; one unit is ~1,300-4,000 driver
  commands, so ~1e11 exact commands. Out of reach for Lean, and days even for a fast C bigint driver.
- So a halting proof has to decouple the two ends. DeepMind's q4 says a segment fed t calls ends in a state that
  depends only on t. Plan:
  (a) Far segment S = the last ~40 digits plus the tail. Its state is a function of the cumulative number N of calls
      entering it (qZ_open closed form, base-4-like per-digit counters). Compute N* where S's tail produces the halt.
  (b) Near region: prove an invariant (a closed tape language over digit types and residues, as in DeepMind's
      state-A proof) that is preserved per unit, never halts, and always passes at least one call per unit into S.
      Counts stay symbolic; only the invariant shape matters.
  (c) The far-end events (k=1 block exhausted) send an F-wave left through the whole tape. Check whether the near
      invariant survives the F-wave; if so, the near region never needs exact values.
  (d) Then the halt is: invariant(near) + S after N* calls + a concrete final run.
- Next experiment: at a far-end event in v3 (pre18.pkl), check what the F-wave does to the near digits, and test
  whether S's evolution depends only on the call count (feed S alone with the same N via qZ_open and compare).
- Trace of event 18 (v3chk/trace18.out, commands 29,819-58,883 after the jump): the head reaches the far end once
  per unit (~1,450 commands per unit here). Each far-end visit has the same shape: the outermost W block (36, 35, ...)
  loses one per unit, and the far tail alternates between two forms with period 3 units. At 5 the far end
  restructures (commands ~51,450-58,900): the outermost block is used up, the W^2.92e10 block is re-cut, and the
  head halts at command 63,243. The near end (left list, ~1,290 runs) only shows the usual near churn.
- So the halt is a far-end event driven by unit sweeps; the far segment needs to be modelled per unit (one sweep
  per unit), not per call. Next: write the far segment's per-unit map symbolically (counts as variables) with
  DeepMind's macro rules and check it against v3's jumps.
