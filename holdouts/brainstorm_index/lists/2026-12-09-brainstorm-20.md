# 20 more holdout work items (9 December 2026)

Written by the thread "Brainstorm 20 more holdout work items", 01:40 UTC. None of these has been started.

**Excluded because it's underway (working threads at 01:20 UTC):** Skelet 1-like fuel lemma; far-end map of
1RB0LD_1LC1RE; rule-102 bulk lemma (and so all of R14); B-overflow no-halt; long-P2 overflow transients; 3/2 refreeze
invariant (runner-and-wall trio); nested counter many-defect case (G06); #136 reset table; rebuild end-of-word
statements and the counter-of-counters rules; base-4 wall counter drift (1RB1LA_0LC0RE); phase-orbit local runs
(1RB0RE_1LC0RA table); F11 pair; T63 lockstep; Word199; 1RB0LF phases; F05 start twins; Pascal; the halt hunts on
1RB0RC_1LC1RE, 1RB0LE_1LC1RA, 1RB1RF_0LC0RF, the G two-way hunt and the 1RB1LD_0RC0RF 2^44 map; G11/G12 deep tapes
(so every decode-queue machine labelled G11 or G12 is left out).

**Excluded because it's parked or shown not provable:** R15 Collatz-like maps and cryptids (95 machines), except halt
hunts on maps already proved in Lean; F12 cryptids; the vampire O4 pair; M2's 8th event; F05 twin windows; the
step-for-step twins as an equivalence; the Pascal twin; the 256 GB Lean checker; busycoq 108/109.

**Also excluded:** everything in `brainstorm-20-dec08.md` (all started).

**Sources:** `holdouts/HALTING_ODDS.md` (route `hunt`, `neither`, `model` and the 176-machine `decode` queue),
`holdouts/ONE_LEMMA_AWAY.md`, `holdouts/FAMILIES.md` (R01 to R15), machine READMEs and `status.json` on main at
6275d2ed, and the thread list.

Ranked by how close each item gets to deciding a machine. Effort in thread-days, rough.

## A. Computations that can decide a machine

1. **Compute g(512), the outcome of the present era.**
   - **Machine:** `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` (R08).
   - **Goal:** Lean already proves that from turn 543 the machine *is* a 540-bit transducer counter with reserve 512,
     and that it halts iff a D or F signal leaves the top (`lean/Counter.lean`, `lean/Era.lean`). The era's outcome
     g(R) is exact and cheap up to R = 213 (101 of 214 halt) but the README's method needs about 10^21 operations for
     R = 512. Find a faster method (compose and minimise the iterated transducer τ^R, or use the period-2^m structure
     of the stream), compute g(512), and if it is a halt, certify it with `present_era_halts`.
   - **Why it's promising:** a finite, well-posed computation with about a 47% chance of proving the machine halts.
     If it is an era change instead, the same method gives the next era.
   - **Effort:** 2 to 4 days, part research, part longrun compute.

2. **Hunt the BMO problem 8 machine 100 times further.**
   - **Machine:** `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` (R15, but a halt hunt on a Lean-proved round map is allowed).
   - **Goal:** run the round map (u → 3u or (3u−1)/2, x + c growing by 3 or 5; halt when u lands on 1/3) with big
     integers past the 8.9·10^12 rounds run upstream, on longrun.
   - **Why it's promising:** the halting-odds table gives about 0.5 for 100 times the compute, the best hunt odds of any
     machine with no thread. No thread has touched it.
   - **Effort:** 1 day to set up, then compute.

3. **Extend the F10 list-map hunt and settle its model.**
   - **Machines:** `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` and `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` (one
     question through the doubling equivalence, busycoq PR #128).
   - **Goal:** run `F10-doubling/py/listmap.py` (ported to C++/GMP) 6 to 7 doublings past the 250,000 records reached,
     and resolve the disagreement noted in HALTING_ODDS.md (two runs say the expected hits diverge, the partner README
     says they converge).
   - **Why it's promising:** about 0.3 chance of a halt for 100 times more records, route `hunt`.
   - **Effort:** 1 to 2 days plus compute.

4. **Hunt the four block-halving maps.**
   - **Machines:**
     - `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` (about 15% for 100 times the run)
     - `1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC` (about 10%)
     - `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` and `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` (about 6% each)
   - **Goal:** each has a Lean `halts_iff` to an explicit halving map on block lists (a halt needs a block of 2^k − 1
     or 3(2^m − 1)). Port the maps to one GMP engine and run each 100 times further on longrun.
   - **Why it's promising:** together roughly a one-in-three chance that one of four machines halts, with proofs
     already in Lean.
   - **Effort:** 2 days plus compute.

5. **Hunt the S events of the six-cell counter.**
   - **Machine:** `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` (route `hunt`).
   - **Goal:** the README says each S event (an overflow reaching the left end) is decided by iterating a map J on a
     few hundred cells, without the counter. Prove that reduction in Lean, then iterate J over many levels.
   - **Why it's promising:** 1 halt in 10 synthetic tests; each level is cheap, so many levels can be checked.
   - **Effort:** 2 days.

## B. Structural lemmas and reductions

6. **Prove that the timers of the base-4 timer counters keep growing.**
   - **Machines:** `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`, its step-for-step twin
     `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`, and `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` (R04).
   - **Goal:** digit rules are in Lean and short-timer tapes of the same shape are proved to halt. Write the digit-and-
     timer model, show every timer is refilled longer than it was, and so no bad window can come. (This is the model of
     the run itself, not the twin equivalence, which is shown not to be a reduction.)
   - **Why it's promising:** the odds table says "small: a bad window gets rarer as timers grow", the shape of a class S
     lemma. Region-memo runs reach 10^27,640 and 10^70,169 steps.
   - **Effort:** 2 to 3 days.

7. **Prove the word maps of the last four clock-and-word machines.**
   - **Machines (R02):** `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` and `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`
     (one table, two starts), `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`, `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`.
   - **Goal:** the clock (block +4, +2 or +3 per tick, 2^k trips of a word map P) is in Lean for each. Do for P what the
     8 December thread did for the div-3 phase machines: prove P's transitions, get a halts-iff, then classes and odds.
   - **Why it's promising:** the method just worked on three siblings; all four have odds "not estimated".
   - **Effort:** 2 to 3 days.

8. **Port the stage law to the seven two-word sweeper siblings.**
   - **Machines (R12):** `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---`,
     `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`, `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---`,
     `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`, `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`.
   - **Goal:** the stage law (`Stage.lean`, `StageChange.lean`, `CWave.lean`) exists for the `1LE---` sibling and was
     just ported to the mirror relative. Port it to each of these, and prove `not_halts_of_stage_changes` for each, so
     each gets a one-lemma entry.
   - **Why it's promising:** mostly mechanical; all seven are "about 0, structural, not proved" and have only the
     cascade/visit layers today.
   - **Effort:** 2 days.

9. **Prove the nested-remnant case of the 10m/3 map.**
   - **Machine:** `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`.
   - **Goal:** the map S(3j) → S(10j+12), S(3j+1) → S(10j+14), S(3j+2) → S(10j−2) with remnants is proved through
     61,963 phases, then meets an unproved case (m ≡ 2 mod 3 before a remnant with c = 2). Prove that case for every
     size to get a halts-iff for the whole run, then compute halting odds.
   - **Why it's promising:** one named case is all that stands between this machine and a complete reduction.
   - **Effort:** 1 to 2 days.

10. **Prove the PR 93 neighbours miss the halt by one cell.**
    - **Machines (R06):** `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`, `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC`, `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF`, and, by retargeting
      the engine, `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`, `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD`, `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF`,
      `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`, `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF`, `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`,
      `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF`.
    - **Goal:** in 30.4M fast steps only the F1 event comes near a halt, always with 1110 beyond (one 0 short), per
      `notes/pr93-1RB1RE-0RE0RF`. Prove that invariant on the 44 engine rules; retarget the engine to the other tables
      and check whether the same shape holds.
    - **Why it's promising:** a "locally blocked" invariant over a known finite set of raw-step shapes; one family
      argument for up to ten machines.
    - **Effort:** 3 days.

11. **Settle the PR 59 visit-law trio.**
    - **Machines (R10):** `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`, `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`,
      `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`.
    - **Goal:** the visit law and the right-end halting condition are in Lean; the PR 59 siblings halt at round
      161,211. Run the accelerated visit law 100 times further (rounds 4M and 12M today), and try to prove the junk 11
      left at the word end is always harmless (the condition on the board).
    - **Why it's promising:** either a halt turns up, as it did for the siblings, or the junk-11 statement is a small
      local lemma. No thread on it.
    - **Effort:** 2 days.

12. **Run the nested ternary counters to their first top-level overflow.**
    - **Machines (R11):** `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` and its mirror
      `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`, `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`,
      `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`.
    - **Goal:** decode the drain rates (2·3^j), write exact odometer simulators, run each to its next top-level event,
      and prove the mirror tie of the first pair.
    - **Why it's promising:** FAMILIES.md rates R11 "medium for halts"; this kind of countdown family gave many halting
      decisions in November.
    - **Effort:** 3 days.

13. **Fit and prove the Sierpinski sweep pair.**
    - **Machines (R05):** `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` and `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`
      (same tapes, observed).
    - **Goal:** fit the sweep as a cellular automaton (CA-fit tool), prove one sweep is one CA row in Lean, prove the
      tape tie between the two, and state the halt (a double 0 inside the tape) as a digit condition, by Lucas' theorem
      if the rule is linear.
    - **Why it's promising:** the same route turned the rule-102 machines into precise statements; one result covers two
      machines.
    - **Effort:** 2 days.

14. **Write the life-cycle table of the irregular tokens.**
    - **Machine:** `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`.
    - **Goal:** the board's next step for the parity law of the 0-runs: follow each irregular token (0-mod-4 gap, 11
      defect, even chain, 0-mod-4 block) from its birth at the right-end tail to its death, and write that as a finite
      table on the token machine; then prove the law.
    - **Why it's promising:** the token machine is built and the only halt is one token shape; n-gram closures failed
      only because they forgot a token's life cycle.
    - **Effort:** 2 to 3 days.

15. **Prove the zone never reaches the right end.**
    - **Machine:** `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`.
    - **Goal:** Lean reduces halting to the orbit of the word 001 under a 4-state pass automaton; show the irregular left
      zone (about 0.42 of the word) never reaches the periodic block `01011111`. Try a potential on the zone boundary
      rather than a renormalization, which is known to fail.
    - **Why it's promising:** class S on the board and nobody is on it; it would decide the machine.
    - **Effort:** 3 days, uncertain.

## C. Decodes from the 176-machine queue

16. **Decode the R03 cursor-core machines with the cursor rules.**
    - **Machines:** `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`, `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`,
      `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`, `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`,
      `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`.
    - **Goal:** port the ten Lean rewriting rules of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` (cursor budget thread,
      just closed) to these tables, write each halting pattern, and run exact block-list hunts.
    - **Why it's promising:** FAMILIES.md's plan for R03 is exactly a shared core library; five decode-queue machines
      share the core.
    - **Effort:** 2 to 3 days.

17. **Decode the hole-wandering solid block triple.**
    - **Machines (G13):** `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`, `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`,
      `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`.
    - **Goal:** gliders from the first block push a hole 3 cells left apiece; width grows like t^(1/3). Write the round
      map for the hole position and glider count, prove it in Lean, and find what a halt needs.
    - **Why it's promising:** three nearly identical tables, one decode.
    - **Effort:** 2 days.

18. **Tie the 1010-sea mirror pair and decode its gadget counter.**
    - **Machines (G05):** `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` and `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`
      (the second is the first's mirror run with one extra 1 at the far wall), plus the related train machine
      `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`.
    - **Goal:** prove the mirror tie in Lean (one question), then write the 2-bit gadget's counter and the rare wall
      trips, since halts need a D-run that has only come at the wall.
    - **Why it's promising:** a cheap equivalence plus one decode for two or three machines.
    - **Effort:** 2 days.

19. **Decode the 10-background defect-gas bouncers.**
    - **Machines (G10):** `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`, `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`,
      `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`, `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`.
    - **Goal:** classify the defects (doubled 0s, doubled 1s, 0000) and their collisions as a particle table, as the
      runner-and-wall work did, and find which collision can halt.
    - **Why it's promising:** four machines with one mechanism label and no model; a particle table either closes or
      names the halting collision.
    - **Effort:** 3 days, uncertain.

## D. Records

20. **Regenerate FAMILIES.md from today's status.**
    - **Goal:** the family ranking is dated 21 November (520 undecided; now 482 open). Rerun `regroup.py` with the
      December decisions, add each family's halting-odds routes and board tiers, and mark which families have a thread.
    - **Why it's promising:** every brainstorm and thread starts from this ranking; half a day, one small PR.

## Suggested first picks

- Items 1 to 4: computations with real odds of deciding a machine (item 1 is a finite question with about 47% halt).
- Items 7, 8 and 9: reductions that reuse methods that just worked.
- Item 20: cheap, keeps the map honest.
