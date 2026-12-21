# 20 new holdout work items (8 December 2026)

Written by the "Brainstorm 20 new holdout work items" thread, 10:30 UTC. Nothing here has been started.

**Excluded because it's underway:**
- the 1RB0LC_1RC0RC fuel lemma
- the 1RB0LF_1RC1RB counter increments
- the busycoq proof of 1RB0RE_1LC1RD
- the Word199, #136 and #137 brainstorm threads
- the deep runs and hunts:
  - 1RB1LC_1LA1RD
  - 1RB1RF_0LC0RF
  - 1RB0RC_1LC1RE
  - 1RB0LD_1LC1RE (state-C table)
  - 1RB0LE_1LC1RA
  - the G two-way hunt
  - G11/G12 deep tapes
  - the 1RB1LD_0RC0RF 2^44 event map
- the 0LB1LF bound
- the Pascal machine (and NoBreak, which rides on it)
- the long-run watchdog, the upstream watch and the merge-train bundler

**Excluded because it's parked:**
- the 256 GB Lean halting checker
- the busycoq 108/109 recompile
- the M2 8th event
- F12 cryptids, except halt hunts

**Also excluded:** all 20 items the coordinator posted at 10:05 UTC today. Those that haven't started (2, 4 to 11, 15, 16 and 20) are still open and are not repeated here.

**Sources:**
- `holdouts/ONE_LEMMA_AWAY.md` and its JSON
- `lemma-odds-20261207/LEMMA_ODDS.md`, where class S means perturbed runs of the lemma's model never fail
- `holdouts/UPSTREAM_QUEUE.md`
- the leads-50 lists of 6 and 7 December
- the closing messages of the threads resolved on 7 and 8 December
- the `status.json` files on main (482 open holdouts)

Ranked by how close each item gets to deciding a machine. Effort is a rough estimate in thread-days.

## A. Structural lemmas, where perturbed runs never fail (class S)

1. **Prove the five halt windows are never met.**
   - **Machines:** 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE and 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.
   - **What's left:** two written-then-Lean proofs, listed as NOTES items 61 to 64 in `1RB---_0LC0RB.../window/`:
     - the two-epoch counter lemma;
     - a bound on how long the wave takes to cross the top 17 tokens when they contain D.
   - **Why it's promising:** the seven visit rules, the round law and the epoch map are already in Lean. Lemma odds class S, and no window in about 10^1099 steps. This would decide two machines.
   - **Effort:** 2 to 3 days.

2. **Prove that every overflow cycle lands on another block list.**
   - **Machine:** 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE.
   - **What's left:** the queued `99198-list-map` patch reduces the machine to a list map. Prove symbolically that this map keeps lists of blocks of length 1 mod 3, or ends in the bouncer.
   - **Why it's promising:** class S, with more than 120,000 lists tried. The same lemma may also cover the twin started in B, 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD.
   - **Effort:** 2 days.

3. **Work out the long-P2 counter engine in general.**
   - **Machine:** 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---.
   - **What's left:** the counting phase and how it changes from one epoch to the next. This is the lead the chain-fullness thread left (`122751-chain-fullness.patch`). It would show that a long P2's +3 never carries through every level.
   - **Why it's promising:** the board's shortlist #2, class S. All 256 long P2s up to 10^1251 are absorbed, and the chain is at least 1.47 million calls from overflowing.
   - **Effort:** 3 days.

4. **Prove a bulk-side rule for the rule-102 end layer.**
   - **Machines (6):**
     - 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---
     - 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE
     - 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE
     - 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---
     - 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---
     - 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---
   - **What's left:** the 7 December thread showed that every finite end-zone invariant fails, and that the proof needs a proved rule about what the XOR bulk can deliver to the end zone. Try the "Pascal depth" that worked as a measure on 1RB1LB_1LC0RD (see item 13): read segments as GF(2) polynomials, where passes keep the depth and only turns change it.
   - **Why it's promising:** class S, and one invariant serves all six machines.
   - **Effort:** 3 days, uncertain.

5. **Write the other five rule-102 end layers as the same Lean model.**
   - **Machines:** the five listed in item 4 after 1RB1LE_0LC0RF.
   - **What's left:** a mechanical port of the end-layer model and the `endlaws.py cover` check. The board says this is needed before any end-layer invariant can apply to all six.
   - **Why it's promising:** no research risk, and it multiplies item 4's payoff by six.
   - **Effort:** 1 day.

6. **Finish the stage law for the mirror relative.**
   - **Machine:** 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---.
   - **What's left:**
     - port the sibling's `CWave.lean` (the leftward return);
     - predict from the phases where D first reads a 1;
     - work out the 61 changes to a new event cell;
     - prove it all in Lean.
   - **Why it's promising:** 135 of 137 returns already fit the two-part rule, and 365 stages (about 10^280 events) ran with no halt. Its thread stopped at 05:35 today without being resolved, so check with that thread before starting.
   - **Effort:** 2 to 3 days.

## B. Turning simulation-only models into proved reductions

7. **Hand-write and prove the counter-of-counters rules.**
   - **Machines:** 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA and its same-table sister 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC.
   - **What's left:** a binary counter with four-valued digits on a periodic background, re-encoded at each overflow. The converting-regions thread found that window closed sets add about 15 patterns a round and won't close, so the rules have to be written out by hand.
   - **Why it's promising:** both machines' pages still say the mechanism is "not understood" (the rebuilds). This would give them a halts-iff and halting odds.
   - **Effort:** 3 to 4 days.

8. **Complete the phase-orbit coverage.**
   - **Machines:** 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- and its three same-table twins.
   - **What's left:** the 7 December run found an uncovered shape at phase 471,729 and added one kernel rule. Uncovered shapes still come up about once every 3·10^7 phases. Enumerate the remaining shapes and prove a rule for each, so the reduction becomes a true halts-iff. Then run it deep.
   - **Why it's promising:** it turns "stays covered (observed)" into an exact orbit question for four machines. The halting odds are already about 10^-38 per phase.
   - **Effort:** 1 to 2 days.

9. **Prove the word dynamics of the n → 8(n div 3) + d phase machines.**
   - **Machines:**
     - 1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---
     - 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA
     - 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD (the 10(n div 3) + d variant)
   - **What's left:** the phase rounds are in Lean, but the word P's transitions are trusted from simulation. Prove the transition table to get a halts-iff for each machine, then compute halting classes and odds.
   - **Why it's promising:** it moves three uncategorized machines onto the board.
   - **Effort:** 2 days.

10. **Turn the runner-and-wall resonance into an exact map.**
    - **Machines:** 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE, 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC and 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---.
    - **What's left:** the 7 December thread found the mechanism:
      - a runner stops at about 3 times the first frozen wall's distance;
      - the walls it crossed refreeze at about 3/2 of their old distance;
      - a halt needs four runners in a row to stop at the same place.

      Fit and prove that map, then run it deep with the GMP engine.
    - **Why it's promising:** the halting row is known (11,437 steps), so an exact map makes this either a halts-iff or a halt found.
    - **Effort:** 2 days.

11. **Prove the cursor budget lemma.**
    - **Machine:** 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---.
    - **What's left:** parity and mod-2^k abstractions were shown not to work (a budget cut from 37 to 35 gives an odd arrival). The fix is to compare each cursor's budget with the odd runs it has to cross, as a size inequality.
    - **Why it's promising:** it's the only remaining route for this board entry, and the ten Lean rewriting rules are already there.
    - **Effort:** 2 days, uncertain.

12. **Prove the old charge harmless for all time.**
    - **Machine:** 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---.
    - **What's left:** the charge carried since round 49,668 is known to be harmless only up to about round 10^108. Compare the two blocks' growth per round in the Lean model (`halts_iff_model` and `good_not_halt` are kernel-checked) to make that bound unconditional. This is leads-50 (7 Dec) item 15, which nobody started.
    - **Why it's promising:** it leaves exactly one question, whether a later A phase makes a third charge. It doesn't decide the machine.
    - **Effort:** 1 to 2 days.

13. **Prove the Pascal-depth facts in Lean.**
    - **Machine:** 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB.
    - **What's left:** three facts were checked up to 14 words:
      - passes keep the depth;
      - only turns change it;
      - a lone 1 needs depth equal to the segment's length.

      Prove them for every length.
    - **Why it's promising:** it turns a vague "no lone 1" lemma into one precise statement (the depth never catches up with the segment length). It's also the tool for item 4.
    - **Effort:** 1 to 2 days.

## C. Undecoded machines that existing tools fit

14. **Run the base-5 wall-counter merger tools on the base-4 wall counter.**
    - **Machine:** 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- (G02, "base-4 wall counter (100 sea)").
    - **What's left:** the base-5 work (`wall-merger-table`, the symbolic merger runs) is a ready template. Expect either a "two mergers close together" reduction or a halting class.
    - **Why it's promising:** the tools already exist, and this machine's page has no model or odds.
    - **Effort:** 1 to 2 days.

15. **Decode the nested multi-level counter.**
    - **Machine:** 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- (G06, marked "undecoded").
    - **What's left:** run blockjump and the list-code tools that decoded the 5 December singletons, then write the level rules.
    - **Why it's promising:** it's one of 53 open pages that still say "not understood", and no thread covers it.
    - **Effort:** 2 days.

16. **Compute halting odds for the 374 open machines that have none.**
    - **Machines:** every open holdout with no `halting_odds` field. Only 108 of 482 have one.
    - **What's left:** reuse the lemma-odds pump and the random-residue models. Where a model exists, record the odds. Where none does, record "no model", which is a decode queue in itself.
    - **Why it's promising:** it ranks future work by the chance that a proof exists versus a halt hunt being worth it.
    - **Effort:** 2 days of mostly compute, on longrun.

## D. Records and explainers

17. **Refresh the one-lemma board with the 7 and 8 December results.**
    - **What's left:**
      - Move these out of the lemma tier: the even-gap cursors (not a parity fact), T20 (now listed upstream as an "odometer cryptid"), and the rule-102 negatives.
      - Update the overflow-cycle and parity-law entries.
      - Add the lemma-odds class (S/H/V/M/F) as a column.
    - **Why it's promising:** the board is the shortlist every thread reads, and it still says "as of 7 December".
    - **Effort:** half a day.

18. **Clean up the status files.**
    - **What's left:**
      - 179 `status.json` files have no `decision` field;
      - two verdicts print a literal `LONGRUN_STEPS` placeholder: 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- and 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD;
      - some exponents render flat ("107" for 10^7).

      Fix them all, and add a check to `test_holdouts.py`.
    - **Why it's promising:** the pages are the public record, and this is cheap.
    - **Effort:** half a day, in one small PR.

19. **Build a Pascal-depth explainer.**
    - **Machines:** 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB and the rule-102 group.
    - **What's left:** a step-through page that shows segments as GF(2) polynomials, how passes multiply by 1+v, and why a lone 1 needs full depth. Use real-run depth histograms.
    - **Why it's promising:** it's the clearest picture of why these are "probabilistic" non-halters.
    - **Effort:** 1 day.

20. **Build a runner-and-wall resonance explainer.**
    - **Machines:** the three from item 10.
    - **What's left:** animate how runners and walls freeze. Show the resonant row `4 2 (4) 5 (3) 5 (2) 1 . 5 (2) 1 . 1` that halts after 11,437 steps, next to the real run's 22 near misses.
    - **Why it's promising:** it explains in one picture what a halt needs.
    - **Effort:** 1 day.

## Suggested first picks

- Items 1, 2, 3 and 5: class S lemmas, where the remaining gap is narrowest.
- Item 8: completes an existing reduction.
- Items 17 and 18: cheap, and they keep the public record honest.
