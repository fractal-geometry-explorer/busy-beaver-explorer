# 50 new things to work on (14 December 2026)

Written by the thread "Brainstorm 50 new things to work on", 14 December 2026 around 02:40 UTC. **Nothing here has been started.**

**Sources:** busy-beaver-explorer main at `5ba7fa46` (`holdouts/ONE_LEMMA_AWAY.md`, `HALTING_ODDS.md` targets `exact`, `regular`,
`blocked` and `receding`, `FAMILIES.md`, `UPSTREAM_QUEUE.md`, `TECHNIQUES.md` section 7, `recent.d/` up to 13 December,
`recent-proofs/` notes of 12 and 13 December), machine NOTES in the project files, and the thread list at 02:15 UTC.

**Left out because it's in progress:** the halt hunts and long runs for `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`,
BMO problem 8 (`1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`), the J hunt of `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`; the four
block-halving maps; the PR 59 visit-law trio; the G two-way hunt (`1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`); the G11/G12
deep run (and so the deep tapes of G11/G12 machines, including the chain2x run of `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`);
the merge train, upstream watch and watchdog; the mirror stage law (`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`); the nested
counter's many-defect case (`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`); the Long49-type lead
`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`; the DeepMind mixed-radix machine `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`.

**Left out because it's parked:** the Long49 sibling port; the coupled-counter invariant for
`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`; zone safety for `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC`; the next-level
collision for `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`; #144's base-3 tricks for G10; the vampire family (O1 to O4);
R15/F12 Collatz-like maps and cryptids (except halt hunts on Lean-proved maps); M2's 8th event; F05 twin windows; step-for-step
twins as equivalences; the Pascal twin; T63 lockstep (the R13 quartet); the T20 table and its same-table siblings (DeepMind
IsOdometerCryptid); the 256 GB Lean checker; busycoq 108/109.

**Overlap check:** items 7, 21, 22 and 26 are on G12 tables and item 25 on a G11 table. They are proof or decode work,
not deep runs, but check with the G11/G12 deep-run thread before starting them.

**Ranking:** by chance of deciding a machine, times machines settled, divided by effort. Effort is in thread-days, rough.
"Decision" means a halts / never-halts verdict, not a reduction.

---

## A. Could decide a machine within a few days

1. **Confirm or refute the predicted halt of the state-C start of DeepMind's table.**
   - **Machine:** `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` (Lean: halts iff `1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA` halts from C).
   - **Why:** on 9 December a jump of about 5 million cycles to the far-end event *halted*, but the near end was only
     assumed to settle after each event, so the halt is marked unconfirmed. Write the near-end event handler from
     DeepMind's proved rules, replay exactly, and either certify a halt (a new halting holdout) or find where the jump went wrong.
   - **Size:** 2 to 3 days, plus a longrun replay.

2. **Finish the lone-top translated counter with its three first-overflow identities.**
   - **Machine:** `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` (project files `…/lone-top/`).
   - **Why:** the thread of 8 December reduced safety to three exact identities that hold with no exception in 395 rounds
     (B first overflow I' = 2n + 17; A first overflow x1 = 12n + 84; last B gap = 2·y0_B − 2n_B + 1). The 31 local rules are
     already proved in Coq against busycoq's `PR_TranslatedCounter` theory (`TC_Ours.v`). Prove the identities from the
     transition blocks (sym.py), then close the proof in Coq for a direct busycoq PR.
   - **Size:** 3 to 4 days.

3. **Prove the overflow-cycle list lemma for the base-4 timer twins.**
   - **Machines:** `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` and `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`.
   - **Why:** shortlist item 1 on the board, class S (117,116 perturbed lists never fail), and nobody has worked on it
     since 8 December. Lean already proves both never halt if every overflow sees only runs of 2 and 4. What's left is a
     statement about lists of numbers: every timer is refilled before a run of 6 can reach an overflow.
   - **Size:** 2 to 4 days. **Payoff:** 2 decisions.

4. **Prove the long-P2 chain lemma.**
   - **Machine:** `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`.
   - **Why:** shortlist item 2, class S. Lean (`Chain.lean`) reduces every halt to a +3 that carries off the far end of
     the chain of binary counters. At all 256 long P2s the chain was at most half full, at least 1,472,895 calls from
     overflowing. Prove an invariant that ties the chain's fill to the epoch count.
   - **Size:** 2 to 3 days.

5. **Show there are no raw stretches in PR 93's table W away from the left end.**
   - **Machines:** `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`, `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`,
     `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`, `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` (one table, four starts).
   - **Why:** on 9 December Lean proved that both ways a left-end cluster can go cannot halt. The only open point is that
     the engine's macro rules cover everything else. That's a coverage statement about 44 proved rules, which suits the
     exit-state pushdown tool (`tools/py/pdsexit/`).
   - **Size:** 3 days. **Payoff:** up to 4 decisions.

6. **Prove that every collision kind is one already in Lean, for the two G10 collision machines.**
   - **Machines:** `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` and `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---`.
   - **Why:** the odds table says every collision or event kind met is a Lean lemma that cannot halt. What's missing is
     exhaustiveness: a finite list of collision contexts, closed under the macro rules. This doesn't touch the parked #144 base-3 work.
   - **Size:** 2 to 3 days. **Payoff:** 2 decisions.

7. **Prove the closed rebuild map of the up/down counter with the smallest halting odds on the list.**
   - **Machine:** `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` (R07, odds about 10^-8,000,000, target `exact`).
   - **Why:** ticks are proved and the rebuild is a closed form (checked, not proved). With the rebuild in Lean, what's
     left is an inequality with a huge margin. Then port it to the two up/down relatives,
     `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` and `1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`.
   - **Size:** 3 days for the first, then 1 to 2 each.

8. **Write the G08 exact pair as event models and prove their invariants.**
   - **Machines:** `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` (odds about 10^-360) and `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` (about 10^-2,950).
   - **Why:** both have an exact model (no random element). The event-model generator (`tools/py/evmodel.py`) turns a
     40-line rule table into the Lean model and its soundness proof.
   - **Size:** 2 days each.

9. **Prove the G07 exact trio.**
   - **Machines:** `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` (about 10^-1,000), `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`
     (below 10^-2,490), `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` (about 10^-140).
   - **Why:** these are exact models with negligible odds, the shape a structural proof closes. The same evmodel route as item 8.
   - **Size:** 2 days each.

10. **Find the residue invariant behind the "locally blocked" F05 marker counters.**
    - **Machines:** `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`, `…_1LA---`, `…_0RA---`, `…_1RA---`,
      `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`, `…_1LD---`, `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`, `…_1LD---`.
    - **Why:** each comes within one unit of a halting arm about 46,700 times in 10^9 macro steps and never lands on it.
      Something mod a small number blocks it. A closed-set search over (step-map state, counters mod m) on the shared
      core would show it. This is a single-machine invariant, not the parked twin-window pairing.
    - **Size:** 2 to 3 days. **Payoff:** up to 8 decisions.

## B. Structural lemmas and reductions

11. **A growing-margin potential for the receding F05-core pair.**
    - **Machines:** `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---` and `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---`.
    - **Why:** their closest approaches recede (smallest drift 895,196 and 2,606 after step 10^20), so a potential that
      grows with the drift should exist.
    - **Size:** 2 days.

12. **Prove the nested-run ending lemma for the three G05 counter lists.**
    - **Machines:** `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---`, `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`, `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`.
    - **Why:** the odds rows say each is about 0 for structural reasons "if nested runs always end like the ones crossed
      so far". That's an induction on nesting depth.
    - **Size:** 3 days.

13. **Close the end layer of the rule-102 G09 trio.**
    - **Machines:** `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`, `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`, `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`.
    - **Why:** the bulk lemma is done (9 December) and a halt needs a particle collision. The end-layer model never
      reaches its halting pattern, even under perturbation. Run `pdsexit` on the end layer as a pushdown with the bulk as an
      opaque stack, which moves "one named piece missing" to a proof.
    - **Size:** 3 days.

14. **The danger pattern of the rule-102 walled machine.**
    - **Machine:** `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` (target `exact`, about 10^-240).
    - **Why:** the round trip, the jump and which gaps reach the danger pattern are all in Lean. What's left is to bound
      the words entering the gap at the wall between jumps, a finite automaton question now that the bulk lemma exists.
    - **Size:** 2 to 3 days.

15. **One proof for the G08 pair that differs only in D1.**
    - **Machines:** `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` and `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`.
    - **Why:** both are target `regular` with odds about 0. If D1 is never read on the decoded shape, this is one proof plus
      a short tie.
    - **Size:** 2 to 3 days. **Payoff:** 2 decisions.

16. **One proof for the G06 three-start table.**
    - **Machines:** `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---`, `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---`, `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`.
    - **Why:** they differ only in E0 and two are target `regular`. Decode the shared shape once, then check where E0 is read.
    - **Size:** 3 days.

17. **The far-end lemma for the two converting regions.**
    - **Machine:** `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`.
    - **Why:** Lean `near_inv` (9 December) proves the near end keeps the deep body in D. A matching far-end statement
      would complete the regular invariant.
    - **Size:** 2 days.

18. **No inside 000 in the (1110)^n particle system.**
    - **Machine:** `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`.
    - **Why:** it's on the board, target `regular`, and untouched since 8 December. The particle rules are local, so a CTL
      or n-gram closure on particle words (not cells) has a fair chance.
    - **Size:** 2 days.

19. **Turn the irregular-token life-cycle table into a closure proof.**
    - **Machine:** `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` (parity law of the 0-runs).
    - **Why:** the table of each irregular token's birth and death was written on 9 December. The board says exactly that
      table is what an n-gram closure was missing.
    - **Size:** 2 days.

20. **No cursor stall, for the R03 cursor core and its five relatives.**
    - **Machines:** `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` and the five tables of 9 December
      (`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`, `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`,
      `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`, `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`, `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`).
    - **Why:** the core is proved for all six. A halt needs a 110 before a separator, an odd arrival and a budget ending
      in one exact round. Prove that the odd-arrival configuration can't coincide with a stalled 1110, then reuse it for all six.
    - **Size:** 3 days. **Payoff:** up to 6 decisions if it closes.

21. **One structural proof for two R07 two-counter pairs.**
    - **Machines:** `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` and `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` (families 1c/1d).
    - **Why:** families 1a/1b are already one question in Lean (`halts_iff_pair`). Check whether 1c/1d share DeepMind's
      segmented map `next` too. That's cheap, and it would give four machines one map.
    - **Size:** 1 to 2 days.

22. **Port the one-map reduction across the R09 word-and-counter table.**
    - **Machines:** `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---`, `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`,
      `…_1RC---`, `…_1RE---` (and the F03 pair already tied upstream).
    - **Why:** R09 has had no thread. The phi map and the anomaly are proved for all parameters on one table. Port the
      halts-iff to the siblings so they share one map. Check with the G11/G12 deep-run thread first, since they're G12.
    - **Size:** 2 days.

23. **The bouncer-counter and nested-counter regular pair.**
    - **Machines:** `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` and `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`.
    - **Why:** both are target `regular`, odds about 0 for structural reasons, and have had no structural attempt.
      Decode them, then write evmodel tables.
    - **Size:** 2 to 3 days each.

24. **The G13 clock neighbour.**
    - **Machine:** `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` (one transition from the clock table of item 26).
    - **Why:** target `regular`. Its table differs from `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` in three transitions
      (A1, B1, F1), so the clock lemma may port.
    - **Size:** 2 days.

## C. Using the newest outside proofs

25. **Decode the second gear lead from the 13 December screen.**
    - **Machine:** `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` (79% of hub calls parse: doubler 1010, digits 100/010/110).
    - **Why:** after the 1RB1RF_1LC0RB lead (in progress), it's the best-parsing machine with no family proof. Three
      digit letters means a radix-3 or mixed counter behind doublers.
    - **Size:** 2 to 3 days to know whether a Long49-type price exists.

26. **Port busycoq PR 48's clock proof to the second clock table.**
    - **Machines:** `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` and its renamings `1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`
      and `1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`.
    - **Why:** the gear screen parses all three at about 75% of calls (doubler 1100, digits 00/10). PR 48's decided clock
      machine is the closest finished proof (its letters match the parked T20 table, not this one, so expect new letter
      laws). The clock lemma is already in Lean here.
    - **Size:** 3 days. **Payoff:** 3 machines.

27. **Try #156's halt-derivation descent on the stalled visit/return proofs.**
    - **Machines:** the seven visit-carry machines with letter schemes {11, 1010, 1011} / {00, 01} listed in `recent-proofs/visit-carry-generalization-dec12.md`.
    - **Why:** follow-up 2 of the 12 December study, never started. Instead of proving that calls return, derive a finite
      certificate from a hypothetical halt and rule it out by descent on its size.
    - **Size:** 3 days for the first, then less.

28. **Search for integer-carry invariants mechanically.**
    - **Machines:** all 59 target-`regular` and 17 `blocked` machines in `HALTING_ODDS.md`.
    - **Why:** #152 to #155 closed with a fixed prefix, a fixed suffix and one linear inequality read by a small integer
      automaton (follow-up 3 of the visit-carry note). Fit the registers to epoch words, then check closure. One tool, many cheap tries.
    - **Size:** 4 days for the tool, then a sweep.

29. **Write the stack machine first for the Lean-only twin links.**
    - **Machines:** the unconditional Lean pair `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` / `…_1RB0RF_1RC---`, and the
      Sierpinski pair `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` / `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`.
    - **Why:** this is the Eqv_Long45 lesson. A short shared Coq model is the form the maintainer merges (see
      `Eqv_CarryWaveShort.v`). One PR each, branched from upstream BB6.
    - **Size:** 1 to 2 days each.

## D. Hunts on Lean-proved maps (allowed while R15 is parked)

30. **Hunt the phase orbit of the 1RB0RE_1LC0RA table.**
    - **Machines:** `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`, `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`,
      `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`, `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---`.
    - **Why:** on 9 December Lean made all four "halts iff the phase orbit reaches a halt" with no condition. Run the
      orbit on the GMP engine on longrun, 100 times past the current depth.
    - **Size:** 1 day plus compute.

31. **Push the hybrid re-entry maps far.**
    - **Machines:** `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD`, `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`, `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`.
    - **Why:** their `halts_iff_hybrid` is unconditional since 10 December, so any halt the map reaches is a certified
      halt. Count how often stuck nodes occur, too.
    - **Size:** 1 day plus compute.

32. **Run the R03 core block-list hunt 100 times further.**
    - **Machines:** the six R03 tables of item 20.
    - **Why:** exact hunts stopped at 5·10^12 to 2.5·10^13 steps. If item 20 fails, a halt is the other way out.
      Move the hunter to the GMP engine with F10's frame-stack layout.
    - **Size:** 1 day plus compute.

33. **Take the four nested ternary counters past their next top-level collapse.**
    - **Machines:** `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`, `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---`, `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`, `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`.
    - **Why:** the family is rated medium for halts. They're at 10^640 and 10^1900 steps since 9 December, with no thread since.
    - **Size:** 1 day plus compute.

34. **Hunt the two base-4 wall counters to their next top digit.**
    - **Machines:** `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` (sea of 100) and `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` (sea of 110).
    - **Why:** the drift law from new digits was worked out on 9 December. Use it to jump whole digit lifetimes
      (the PR 83/89 odometer method) and look for the halting arm.
    - **Size:** 2 days plus compute.

35. **A background hunt queue for every orbit entry on the board.**
    - **Machines:** the 51 "halts-iff arithmetic orbit" entries whose maps have had less than 10^12 applications.
    - **Why:** one low-priority longrun job that rotates through them on the GMP engine costs little and is the only way
      these halt.
    - **Size:** 1 day to set up.

## E. Decoding machines with no model

36. **Decode F09: bouncers over lists of counters.**
    - **Machines:** the 10 F09 machines (all route `decode`).
    - **Why:** it's a whole family with no model at all. The list-code tool that worked on 5 December fits this shape.
    - **Size:** 3 days for the family.

37. **Decode F07: chaotic bells over block lists.**
    - **Machines:** the 16 F07 machines on route `decode`.
    - **Why:** block-list bells are what chain2x and sweeplist read well. Try both first, then hand-decode what they compress.
    - **Size:** 3 to 4 days.

38. **Write the merging-pair table for the defect-gas bouncers.**
    - **Machines:** `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`, `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`, `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`.
    - **Why:** the 9 December result says a proof must control which defects stand beside a merging pair. Tabulate every
      neighbourhood of a merging pair in the runs to 10^11 steps and look for a closed set.
    - **Size:** 2 days.

39. **The F11 decode queue, by sea type.**
    - **Machines:** the 30 F11 machines on route `decode`.
    - **Why:** it's the largest decode bucket. Group them by background sea (01, 10, 110 and so on) with a periodic-background
      detector, then decode one per group.
    - **Size:** 4 days for the grouping and the first three decodes.

40. **The G10 exact pair with negligible odds.**
    - **Machines:** `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` and `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` (below 10^-1,000).
    - **Why:** the second has 17 kinds of stuck node in its hybrid map. Classify which ones the real run reaches with
      `pdsexit`; if only a few, add rules and make the map total.
    - **Size:** 3 days.

## F. Upstream and records

41. **Check the Yeyito parity independently.**
    - **Machine:** `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` (decided here as halting through an outside parity computation).
    - **Why:** a halt with no formal proof anywhere. First a one-day feasibility study: how the parity of H^m(10) for
      m about 1.1·10^14 can be computed and checked (2-adic, chunked). Then, if feasible, a certificate and a Coq port.
    - **Size:** 1 day for the study.

42. **Refresh the ranking.**
    - **Where:** `holdouts/rank.py` and `ranking.json`.
    - **Why:** the ranking page still says 21 November and recommends parked work (vampire halts, top 4). Its "next step"
      text is stale for most rows. Make it read `halting_odds`, the board tier and the parked list, and drop parked
      families from the top 10.
    - **Size:** 1 day.

43. **Refresh the one-lemma board.**
    - **Where:** `one_lemma_away.json`.
    - **Why:** it's as of 8 December. Since then: the stage law for eight sweepers, the nested-remnant result, the hybrid
      re-entry maps, the rule-102 collisions, the local-run ends and the 13 December gear results.
    - **Size:** half a day.

44. **Recheck every Lean folder from a clean build.**
    - **Where:** all `lean/check.sh` files, with the pinned toolchain in a fresh container.
    - **Why:** after more than 900 merges, find proofs that have rotted and list them before they mislead a page.
    - **Size:** half a day plus compute.

45. **A shared gear library for busycoq.**
    - **Where:** `gear`, `gear_one`, `check_gear` from `SOC_Long49b.v`.
    - **Why:** the gear note suggests one shared copy instead of one per file. Offer it upstream with `TernGears.v` and
      `BinDblGears.v` as users, in the maintainer's style. It helps every Long49-type port that follows.
    - **Size:** 1 day.

## G. Explainers

46. **An explainer page for Long49-type proofs.**
    - **Why:** it shows gears, doublers and the price on the half-tape, step by step on Long49, with the gear screen's
      20 machines linked. Two upstream proofs and our screen in one readable page.
    - **Size:** 2 days.

47. **A "why these are hard" page.**
    - **Why:** it collects the no-tame-invariant results, the Collatz-type orbits, the refuted lemmas (even-gap, runner-wall
      halting seeds, defect-gas windows) and the probabilistic non-halters, with one interactive example each.
    - **Size:** 2 days.

48. **A live board page.** *(Already exists, checked 14 Dec 02:55 UTC: `holdouts/board_page.py` → `pages/holdouts/board.html`,
    landed in merge train 33 (#865) and rebuilt by `pages.yml` on every push to main. Nothing to do.)*
    - **Why:** one filterable page that joins the one-lemma board, the halting odds and the families (tier, route, target,
      odds, last touched). Built in CI like the other shared pages, so it never goes stale.
    - **Size:** 1 to 2 days.

## H. Lower odds, still concrete

49. **The 28 bouncers that no accelerator passes 10^11.**
    - **Machines:** the rleaccel_auto failures in `accel51/SUMMARY.md`.
    - **Why:** these are the last machines checked only by plain simulation. A sweep-level accelerator (one macro step
      per sweep with symbolic run lengths) would at least give each a deep run and a growth law.
    - **Size:** 3 days.

50. **Measure lemma odds for the unmeasured board entries.**
    - **Where:** the board entries with a dot in the odds column, such as "No cursor stalls" and "No round's cascade".
    - **Why:** the class (S, H, V) is what tells structural lemmas from disguised cryptids, and it decides which of
      items 3 to 20 to start first.
    - **Size:** 1 day.

---

## Suggested first wave

Items 1, 2, 3 and 5 in parallel (four threads, each close to a decision), with 42 and 43 as one small cleanup thread.
Then 6, 7 and 10, which settle the most machines per proof if they close. The hunts (30 to 35) can share one longrun
queue and run in the background throughout.
