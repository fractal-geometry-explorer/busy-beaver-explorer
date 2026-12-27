# 50 next work items (7 December 2026)

Grounded in busy-beaver-explorer main at 64803e1 (PR #851): ONE_LEMMA_AWAY.md, the halting-odds table, recent.d
through 6 Dec (every entry of 5-6 Dec read), EQUIVALENCES.md, the 5 Dec neighbour refresh, the negative-results
matrix, notes/armc-big-open-20261207.md, upstream-watch/STATE.md, the jobs folder, and the two earlier lists
(leads-50-20261205, leads-50-20261206). Nothing here repeats an item of those lists that has run, unless the run
left a sharper, different next step.

**Left out because a thread is on it now:** lone-top exact and parametric routes, F05 first block, rule-102 end
layer and fuses, three-counter tail, 1RB0RF trio left-end words and walls, family X window and junction flush,
the G hunt, the odometer word of 1RB0LF_1RC1RB, the 2^44 event map, halt hunts of
1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD and 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---, the Pascal machine, the tent
map, the 0LB1LF bound, the state-C table of 1RB0LD_1LC1RE, the 1RB1LE_0RC1RC refill and order bit, zone-counter
digits, DeepMind's segmented reductions, Skelet-1 adaptation, monotone list class, mirror-pair gliders, collapse
margins, converting regions, the 1RB1LD_1RC twins, G12 family 3, the translated counter's higher level.

**Left out because a run says it does not work:** generic FAR/ARMC at any size (0 of 496), closed-jump and blockjump
certificates as they stand, morphic and CA-fit sweeps (no further hits), residue invariants for G, for the F05 plan,
for the carry-wave pair and for the 37 halts-iff maps (hpre), invariant transfer from proved tables (26 Nov, incl. the
43 same-table-other-start holdouts), a finite near-miss list for the 1RB0RF_1LC0RA_1LD1LB trio, a finite frozen-form
list for the (1110)^n system, a single-merger table for the base-5 wall counters, the vampire orbits (parked).

Ranked by expected payoff per effort. ★ marks the top 10. Each item: what to do · machine(s) · why now.

## ★ Top 10

1. ★ **(Corrected 7 Dec) Record the halt's existing Coq certificate.** busycoq PR #120 (ours, opened 25 Nov, still
   open, no review) already checks the A(a, b) orbit to the halt in 400 Coq segments by `native_compute` · 
   1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC · the status page and the halting-odds table still say "trusted C,
   not yet a certificate"; they should cite #120. Remaining optional work: a kernel-only or Lean cross-check, and a
   gentle follow-up on #120 if the person wants one.
2. ★ **Start the halt hunt nobody is running.** Run the frame map on the shared GMP engine (tools/sweep/gmp) as a
   longrun job, 100 times past the 10^11 rounds done · 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE · the odds table
   gives it 0.26 expected hits per tenfold growth and about 0.15 for the next 100x of compute, the best unrun hunt on
   the board, and there is no job for it in jobs/. A hit is a decision on a Lean halts-iff.
3. ★ **Use the 2^m(k) periods of the log-growth counter.** The low k bits of its counter return to 0 every
   2^m(k) ticks, so the tick action on the orbit of 0 is a 2-adic odometer: bit-block state = h(N mod 2^m(k)). Compute
   h for k ≤ 30 and test whether it is computed by a finite (or small pushdown) transducer reading N's binary digits
   (Myhill-Nerode count of the digit-to-state map). If it is, the first signal to leave bit 540 is found digit by
   digit and g(512) is computed exactly · 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB · the era's outcome is a
   coin (101 of 214 sizes halt), so this decides the era either way, and only 10^21 plain operations stand in the
   way now. Caveat: the stream u_k did not compress as a straight-line grammar, which argues against a finite
   transducer; the test is cheap (S) and says so quickly.
4. ★ **Coin-machine residue audit.** For each machine whose odds row says "the next decision is a residue far away",
   check whether that residue comes from a fixed-branch affine iteration (computable by modular exponentiation
   without the number) or from a chaotic parity sequence (not computable). Decide by computation every one that is
   the first kind · 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA (residue mod 4, 2^1478 rounds away),
   1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE, 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE,
   1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA, 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA (a residue of a 10^101-digit
   number), 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC, 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE,
   1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA, 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC (5 Dec item 12, never
   reported) · each of these halts with probability 1/5 to 1/2 at its next decision, so any computable residue is a
   coin flip toward a halting decision. S per machine for the audit.
5. ★ **Parity law of the 0-runs.** Prove that moving right from a 1 onto 0s, A always finds a single 0 or an even
   run and B a single 0 or an odd run: a closed run-length language with run lengths kept mod 2 (the existing
   closed-set and CPS tools, with a parity abstraction on 0-runs only) · 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE ·
   on the board as a structural lemma, untouched since, 438 million right moves obey it, and the statement is local:
   it is the kind of invariant a parity-aware closed set finds.
6. ★ **Cursors arrive with an even gap.** Same approach: abstract the ten Lean rewriting rules to gap parities and
   search a closed set of cursor configurations without 1111 · 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- · the rules
   and the halting shape are in Lean, the condition is a parity, and no thread has touched it.
7. ★ **Collision cascades end before the word runs out.** Prove the margin lemma (every race is won by at least a
   fixed number of bits) for the regular part shared by the six machines, then the weaker "a lost race is harmless"
   for the one that loses races · 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---, 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---,
   1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---, 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---,
   1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---, 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE--- · five questions on one
   argument, the macro map and the race condition already in Lean, a margin of 9.3 bits seen: the largest untouched
   group on the board.
8. ★ **No lone 1 in the rule-102 bulk.** The bulk is linear over GF(2) (c' = 1 xor c[p] xor c[p+3], Lean), so "no 10
   defect is born after step 8.5·10^6" is a statement about which words a linear map produces: write the set of
   lone-1-free words as a sliding-block code and check that its image under the round trip stays inside it (a
   finite automaton product), using the proved-closed 12-entry right end · 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB
   · algebra on a linear rule, not number theory; untouched on the board.
9. ★ **The carry after a long P2.** The no-111 work reduced the machine to one case: how the left counter's carry
   returns after a long P2 (149 P2 windows to 5.4·10^279 steps, all safe). Run the symbolic carry from a long P2 for
   every residue of the binary counter's low bits, and prove the return shape in Lean on top of Events.lean ·
   1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- · one case is left and the no111-far job already supplies the windows;
   the thread that found it closed on 6 Dec without taking this step.
10. ★ **The round map is total (Λ < 2).** Search a word set over {V, K, Q} closed under the round map with the potential
    bound, now that the whole round is in Lean (`nonhalt_of_rounds`); in the run Λ = 1 + 3·2^-a, far below 2 ·
    1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- (T20), then 1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---,
    1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---, 1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB--- · named as the last gap on
    4 Dec; no thread took it after the round proof landed.

## Lemmas on the board that nobody is working on

11. **Every carry comes back with a good signature.** Enumerate carry signatures symbolically and check that the list
    Good is closed (finite if signatures stay bounded; test boundedness first on the 15,144 records) ·
    1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---, 1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD--- · 387 crossing rules and the
    reset map are in Lean; two machines, one table.
12. **Every overflow cycle lands on another block list.** Prove it symbolically for lists of blocks of length 1 mod
    3 of any length (induction on the list, block lengths as variables mod 3) · 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE,
    then its start-B twin 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD · 120,000 lists with every timer residue passed,
    which suggests a universal statement rather than a Collatz condition.
13. **The zone never reaches the right end.** Find a potential (zone length against word length, ratio 0.42 seen)
    that the 4-state pass automaton cannot increase past 1 · 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA · halts-iff
    the orbit of 001 stops is in Lean; a drift bound is a growth argument, not number theory.
14. **Each round's defect dies within one visit.** The induction that would make the exact top layers a floor "loses a
    few heights in the worst case": compute the worst cases exactly and strengthen the hypothesis by that slack ·
    1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF · defects need 3 or 4 visits and get 2^(k/2), a huge margin.
15. **The charged pair is harmless.** Since round 49,668 one charged pair is carried; prove its block cannot run out
    first by comparing the two blocks' growth per round in the Lean model · 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---
    · halts_iff_model and good_not_halt are kernel-checked; only this one pair is in the way.
16. **Classify the junk shapes.** For the three cascade machines, enumerate symbolically every way junk 11 is left
    next to the word end and prove each harmless (82 of 82 junk events so far had the safe doubler-then-000 shape) ·
    1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---, 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---,
    1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- · the 15M-round word pass shows one junk shape only.
17. **B-overflow transients.** Tabulate the digits a transient leaves as a function of the width mod small moduli and
    look for the clean-up invariant · 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC · 16 of 16 recovered; the sweep
    lemma is in Lean.
18. **Two emissions one cycle after a contact.** The frozen-form plan failed because a frozen 2 0 is reachable; the run
    survives because the halting sequence needs two emissions each one cycle after a contact at the same place.
    Model emission and contact times as residues of the particle model's clock and test whether that coincidence is
    excluded by timing (a parity of runner arrival) · 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE,
    1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC, 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB--- · happened once in three runs,
    and twice never; a timing invariant would replace the dead form list.
19. **A recursive near-miss grammar.** The near misses are not a finite list: new kinds of zero entries appear every
    second cycle with larger gaps. Test whether each cycle's new kinds are the previous cycle's kinds under one
    substitution (self-similar), and if so close a grammar instead of a list ·
    1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD, 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB,
    1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE · the halts-iff is kernel-checked and busycoq PR 127 has it in Coq.
20. **Port the stage law to the mirror relative.** The stage follower of the two-word sweeper family runs it unchanged
    for 365 stages (10^280 events), but the law is in Lean only for siblings with a different E1: port the proof,
    then put the machine's remaining condition on the board · 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- · turns an
    undecoded machine into a one-lemma entry.
21. **Prove the fitted round maps.** Each map is fitted from runs; prove it in Lean to get a halts-iff, then run it on
    the GMP engine · 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC, 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA,
    1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA · moves three machines from "one named piece missing" to the lemma or
    orbit tier; the first has odds about 10^-300 on the fitted map, so it is a proof target.
22. **Two global events.** Prove the two growth facts (the block never runs out; the head never walks back to the
    start-up word) from the Lean macro moves · 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC · inside every round a halt
    is already excluded; growth facts are usually monotone inductions.
23. **The G halting depth h(u).** Every argument x + 4 = u·2^a halts exactly when a reaches a depth h(u) that depends
    only on the odd part u. Characterize h (tabulate for u < 10^6, look for a formula in u's 3-adic or base-2
    structure) and compare with the a's the orbit produces · 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB · the residue
    route is closed; a size comparison (a always below h(u)) is the remaining non-hunt route, and the explorer page
    already computes u and a for every call.
24. **GoodPair, run until it breaks or not.** Run both inserted-word pairs far past 10^10 steps with the accelerators
    (the F08 pair broke at 2.67·10^14) · 1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE with
    1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE, and 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- with
    1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- · a break removes two false hopes from the board; survival to 10^15
    makes a proof attempt worth it.

## Decodes of machines with no model

25. **The three "decode first" rows of the odds table** · 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA ("how the split
    point moves is not yet understood"), 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA,
    1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC · the only open machines with a reduction-free page in the odds table.
26. **The two "work out the model" rows** · 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD (carry wave, mirror of
    1RB1RA_1LC0RC: port the mirror's Lean map and its odds), 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD (halts-iff in
    Lean, odds not quantified: compute them).
27. **Singleton-family November pages.** One map each, by the list-code and run-length tools that worked on 5 Dec ·
    1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC (run conversions), 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE
    (list of counters), 1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB--- (layered x3), 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---
    (nested units), 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA (blocks 6j+1) · each page has 10 claims and no model,
    dated 13 November.
28. **G12 machines blockjump can see far.** blockjump passes 10^20 on 20 machines of G11/G12; decode the deep tapes
    of the oldest G12 pages · 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC, 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB ·
    deep tapes are free now and those pages are from 16 Nov.
29. **G05 and G07 attention debt.** Batch of the oldest fixed/sqrt pages · 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD
    (9 Nov, 9 claims), 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB, 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE,
    1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF · 230 open pages still date from November; these are the thinnest.
30. **One question for the 1RB1LA_1LC1RD pair, run deep.** halts_iff_next is in Lean from DeepMind's case analysis:
    compile next into the GMP engine and run it, and add the pair to the board with its condition ·
    1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---, 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC--- · a proved one-map question
    with no deep run and no odds yet.

## Compute

31. **Hunts with a few percent per 100x** as one low-priority longrun job on the GMP engine ·
    1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA, 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB,
    1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB · odds near 1 to ever halt; cheap once the engine is shared.
32. **DeepMind step maps in the GMP engine.** 75 of DeepMind's step maps run in plain Lean; compile them like the
    halts-iff maps and run each to 10^9 macro steps with near-miss logging · the machines of cryptids PRs 60-74 ·
    deep bounds and halting odds for 75 machines that have neither.
33. **Halting odds for the reduced-system machines** from item 32's near-miss logs, added to status.json ·
    same machines · extends the triage that already ranks the 63 halts-iff machines.

## Tooling

34. **CEGAR for the ARMC generator.** Take each spurious halting trace (halt-cut, 248 of 496 runs) and add the
    predicate that separates it, instead of raising D · all open · the ARMC note names this as the only next step
    for that tool; the failure mode is specific.
35. **Rule-level closed sets.** A closure search whose steps are a machine's Lean macro rules (block lists, counts as
    small-value-or-residue-or-interval), with a parity/order bit per neighbouring pair, aimed at items 5, 6, 11, 12,
    16 · board machines · the run-length closure that nearly closed 1RB1LE_0RC1RC shows the method; making it generic
    serves five lemmas.
36. **closedjump with return context.** Let a block's return state depend on its entry state plus k bits of its own
    history, with each assumed return checked · all open · this is the failure the closedjump sweep reported ("a
    block returns in a state that depends on more than its entry state").
37. **Build the three DeepMind files that run out of memory** (over 15 GB) by splitting them or capping Lean's memory
    use per declaration · 1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD, 1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA,
    1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE · completes the 180-file check of PRs 70-74.
38. **Lemma odds.** For each structural lemma, measure how often the lemma's event comes near failing in the run and
    in perturbed runs (the Pascal lemma fails at 0.5 to 1% per crossing when perturbed) · board machines · tells
    which lemmas are true-and-provable and which are hidden orbit questions, before a thread spends a day.

## Upstream and records

39. **Refresh the one-lemma board.** Move the entries the last two days showed to be global or Collatz-like to the
    orbit tier (F05 plan, RoundGood for the remaining pairs, the base-5 single-merger table, the near-miss list,
    the frozen-form list), record the no-111 reduction to long P2 and the frozen 2 0 halt, and drop the parted
    1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC--- start-twin pair · all on the board · the shortlist still points threads
    at entries that are now known to be hard.
40. **Add the 6-7 Dec sweeps to the negative-results matrix** (ARMC 0/496, blockjump and closedjump sweeps, widened
    morphic search, hpre absfix on 37 maps, CA fits) · all · the matrix stops at 4 Dec.
41. **Upstream queue audit.** List every decision made here with no upstream pull request, and our open ones (#120
    since November, #128, #129), with what each needs; prepare one submission at a time under the GitHub limits ·
    all decided machines · several Lean-only decisions are not upstream yet. Opening PRs is the person's call.
42. **Coq port of the newest Lean decisions** with the generalized Lean-to-Coq rule translator (landed 6 Dec) · the
    decisions that have only a Lean proof · upstream accepts Coq; the translator was built for exactly this.

## Explainers

43. **Page for the halting holdout.** The A(a, b) orbit drawn visit by visit to the halting coincidence (b − a = 4 with
    a even), with the near misses and the step count · 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC · the one holdout that
    halts deserves the clearest page, and it pairs with item 1.
44. **Page for the log-growth counter.** Signals A, D, F through 3-cell bits, era changes at the left end, the g(R)
    strip for R = 0 to 213 · 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB · the machine is now fully reduced to a small
    counter, which makes a clean interactive story.
45. **"Why these are Collatz-hard" page.** Collect the no-tame-invariant theorem, the hpre meet depths, the G
    residue result and the F05 drift sums into one explainer of what an arithmetic orbit question is and why
    residues cannot settle it · project-wide · the most common question about the remaining holdouts, answered with
    this project's own results.
46. **Board and odds dashboard.** One filterable page joining ONE_LEMMA_AWAY.json and halting_odds (tier, route,
    odds, last touched, thread) · all open · if no such page exists yet; it is the map for choosing the next thread.

## Lower odds, still concrete

47. **F05 drift sizes.** A halt needs two large drifts of opposite sign to nearly cancel at a merge; prove a size
    ordering (the newer drift is always much smaller than the older) on the 203 recorded merges and in Lean if it
    holds · the 42 F05 plan machines, e.g. 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- · the only non-residue route
    left for the family, and it covers the base-5 wall counters too.
48. **Phase orbit coverage odds.** The nearest halting class needs 108 residues mod 3 in a row: compute the exact
    probability and move the entry to the orbit tier with that number ·
    1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- · record-keeping, S.
49. **The same-step-map F11 pair.** Their orbits share no state in 3,000; test whether one orbit enters the other's
    forward closure under the shared map (a conjugacy shifted in time) · 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---,
    1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC--- · would merge two questions; low odds after the first screen.

## Resources the person could provide

50. Two things would help. **A go-ahead for upstream submissions**: a nudge on busycoq #120 (the halt certificate of item 1), and the queued pull requests of item 41, one at a time. **A machine with 32 GB or more of RAM for a few
    hours**, for the three DeepMind files of item 37 (and the vampire certificate if that is ever unparked).

## Suggested order

Start now: 2 (compute, no thread time), 1 (certificate), 3 and 4 (cheap tests that can decide machines), 39 and 40
(record-keeping that steers everyone). Then the untouched board lemmas in order 5, 6, 7, 8, 9, 10, 11, 12, with 35 as
their shared tool. Decodes 25 to 30 suit fresh threads; explainers 43 and 44 can go with items 1 and 3.
