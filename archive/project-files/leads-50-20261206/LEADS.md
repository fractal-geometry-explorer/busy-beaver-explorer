# 50 new work items (6 December 2026)

Grounded in busy-beaver-explorer main at b5c58517 (PR #840): open status.json pages, EQUIVALENCES.md, merge-train
LANDED.md (#829 to #839), recent.d through 5 Dec, the jobs folder, busycoq-submit and busycoq-prs, and yesterday's
leads-50-20261205 (whose items mostly landed in merge trains 1 to 10; none of those are repeated here).

**Left out on purpose.** Running threads: DeepMind's segmented reductions, the 2^44 event map of
1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF, the odometer word of 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA, carry junk,
the 0LB1LF bound, the 1RB1RE siblings, the Pascal machine, the tent map, and the halt hunt of
1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD. The vampire orbits O1, O3 and O4, which the person parked on 5 Dec.

Ranked roughly by expected payoff. ★ marks the top 10. Each line: what to do · machine(s) · why it is promising.

## Proofs that close or merge questions

1. ★ Prove the **F05 plan**: every F-entry of the base-5 marker counter is the harmless `1 0 0 0 D>1 1` context of `Family.lean`'s `fevent` · the 20 base-5 marker machines (e.g. 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---, 1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---) · one invariant discharges the twin windows and RoundGood at once and would decide up to 31 machines in 14 classes.
2. ★ Prove **RoundGood** for the seven start-twin pairs by showing the start-A run's first block never drops below 6 (it is at least 6 in all 505 to 577 events observed to 10^200 steps) · F05 start twins, e.g. 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA--- / 1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD--- · turns 7 conditional equivalences into proved ones, even before item 1 lands.
3. ★ Turn the **powers-of-3 near-miss repertoire** into a closed set of block-rule states (the near misses are a fixed finite list, not chance) and prove it in Lean against `halts_iff_uncovered` · 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD, and through `Mirror.lean` its table-mates 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB and 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE · the halts-iff is already kernel-checked, so a closed set is a complete nonhalting proof for three machines.
4. ★ Prove the **no-111 lemma**: whenever E reads a 1, no `1 1 1` window is on the tape (w111.c saw none in 3·10^10 steps); classify every place 111 is written (junk digits on the base-3 side) and show it is erased before the next reset sweep · 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- · the halt needs B to meet 111, the event rules are already in Lean, so this lemma is the whole remaining gap.
5. ★ Find a **2-adic invariant of G** (G(x) = (3x+7)/2 odd, x + G(1 + G(x/2 − 2)) even): track x + 4 mod 2^k through the recursion and search for a residue set closed under G that excludes 2^a (halt) and is entered before any 5·2^a · 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB · Lean already proves the round map and both endings; one modular fact decides the machine, and 6,448 rounds of data are on disk.
6. ★ Find the **level invariant of the higher counter** of the translated counter (epochs 7, 22, 52, map n → 2n + 8, trail left of the wall) and prove it in Coq on top of busycoq's counting lemma · 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA · the lower counter is already Coq-proved upstream; the trail is the only new piece.
7. Prove the simpler **lone-top counter** invariant first · 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA · it only builds lone-top counters, so it is the cheapest translated-counter sibling and a template for item 6.
8. Discharge **NoBreak**: `NoBreak.lean` rules out every break given the twin's list hypothesis; prove that hypothesis from the twin's list map · 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF and its Twin.lean partners (1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---, 1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---) · `not_halts_of_arun` is already in the kernel, so the list fact finishes it.
9. Add the **leaf-versus-block order bit** to the closure abstraction (the only spurious halt is a countdown meeting a block cut to `1 0 1`, which the real run avoids because a leaf ending inside a block leaves a large block) · 1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB · the closure search is otherwise closed; one extra bit may make it a certificate.
10. ★ **Merger table for the base-5 wall counter**: enumerate every merger and edge event symbolically (both walls in all six shapes, any gap) and close the list in Lean · 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA, the five 1RB0RC_1LC0RD_0LD0LC_1RE0LA_* machines, 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- · halts happen only at mergers and every type tried so far is harmless; one proof could cover seven machines.
11. **Closed list of frozen-part forms** for the (1110)^n particle system, using the cycle-level model as oracle · 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE, 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC, 1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB--- · the eleven particle rules and the halting pattern are in Lean; this list is the stated missing piece.
12. **Decode the far-end layer** of the rule-102 XOR machines (bulk proved for 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---) · that machine plus 1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE, 1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE, 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---, 1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---, 1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD--- · a halt can only come from the ends, so one end-layer rule is the gap for six machines.
13. **Mod-2^t obstruction for the carry map** (halts iff a carry of value 2^t − 1 reaches the leftmost digit): test whether the carried values avoid all-ones residues by an invariant · 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF, 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF · Lean halts-iff exists; heuristics say a halt is negligible, which usually means a structural reason exists.
14. **Zone counter higher digits**: with the seven-trip low digit proved, model the rest of the zone as a counter that loses 3 cells per cycle and gains 30 per carry, and look for its digit rules · 1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA · body and trips are in Lean; the zone is the only open part.
15. **Left-end word language** at rare left-end visits, right side as (10)* plus 00/11 defects · 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---, 1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---, 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB · same table, three machines; the status page says the search is small.
16. **Three-counter tail rule**: find what the middle counter's reads do to the irregular right tail · 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---, 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC--- · two counters are proved in Lean; the tail is the only place a halt can come from.
17. **Reserve run-out**: compute symbolically what the log-growth counter does when the (011)^k reserve empties · 1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB · both sweeps are proved and the counter engine landed (#835); the run-out is the one event never seen.
18. **Recursive-program window check**: prove the five halt windows are never met by an invariant on the counter-with-doublers level, not by running rounds · 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE, 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA · seven visit rules and the round law are in Lean; only the window avoidance is open.

## busycoq ports and upstream

19. ★ **Finish and submit the Coq port** of the Lean never-halts proof · 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- · coq-port/ already holds 16 generated .v files and a PR draft; a compiled upstream PR turns our Lean result into a bbchallenge decision.
20. ★ **Finish the F03 Coq port** (f03-busycoq/: ten Eqv_F03 files and a PR draft) of the pair-halts-together proof (#839) · the F03 pair · same reason as item 19, and the halt itself is already computed.
21. **Port the two Lean halt proofs** with no Coq version · 1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB, 1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE · halting proofs are the easiest to check upstream and these are done in Lean.
22. **Re-check and open the six fork branches** drafted on 16 Nov and never opened (1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---, 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC, 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA, 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA, 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA0RE_1RE---, 1RB0LB_0RC0LE_1RD0RF_1LB1RB_0LA1RB_1RE---): first check which upstream has since decided, then rebase the rest on BB6 head, one PR at a time · finished work sitting idle for three weeks. Needs the person's go-ahead since PRs to busycoq go outside the project.
23. **Generalize the Lean-to-Coq rule translator** (coq-port/gen/gen_coq.py, symcoq.py) into a tool for any `Rules.lean` of shift rules · all Lean-proved machines · items 19 to 21 and every future port get cheaper.
24. **Kernel-only versions** of the proofs that rest on `native_decide` · 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA, 1RB0RD_1RC0LF_1LA0LB_---1RE_1LB1RA_0LC0RA, 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC--- · raises the trust level of three decisions; the Coq ports do this already where they exist.

## Tooling and screens

25. ★ **Make the blockjump accelerator generic** (py/blockjump of 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---: hub plus blocks, needs no words, checks every assumed return) and run it on all open machines · all open · it took one machine from 2·10^11 to 3·10^119 steps with no hand decoding; no other tool here is that general.
26. **Closed-jump detection in blockjump**: when a block's visit stream repeats with every assumption checked, emit it as a nonhalting certificate · all open · turns the accelerator into a decider for the simplest counters.
27. First use of blockjump: the **mirror relative** with an undecoded middle · 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- (and its relative 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---) · rleaccel stalled at 1.23·10^10 steps; it shares the base-3/binary structure blockjump handles.
28. **Morphic hits to proofs**: for each machine where the morphic detector (#834) found a substitution, check closure of the D0L language exactly and write the proof · morphic-tapes hits · detection is done, proofs are not.
29. **CA-fit hits to proofs**: write the Pascal/FIB-style proof for each additive rule found by the CA fits (#833) · ca-fits hits · same as 28.
30. **ARMC FAR sweep at larger sizes** as a longrun job over all open machines (generator landed in #837) · all open · ran only on the first batch; larger NFAs are cheap compute.
31. **Halt-preimage modular screen** for every Lean halts-iff map: compute preimages of the halting condition k steps back and test whether they are unreachable mod small moduli · the ~60 halts-iff machines · a generic way to find invariants like items 5 and 13.
32. **One GMP engine for halts-iff maps** with longrun checkpointing, replacing the per-machine Python ports · halts-iff machines · cheaper deep runs and fewer port mismatches.
33. **Difftest batch 3**: cover the Lean maps not in batches 1 and 2 · remaining Lean maps · each deep bound rests on a port matching its Lean map.
34. **Heuristic halting odds** per halts-iff machine (random model of the map) as a field in status.json · halts-iff machines · ranks where proofs (items 5, 13) are likely to exist versus where a halt hunt pays.
35. **Status consistency check** in test_holdouts.py: `decision` must agree with the verdict text (1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA says nonhalting while its verdict says open; three "not yet understood" pages also carry a nonhalting decision) · all pages · cheap, and it catches wrong public claims.
36. **Reduced-equivalence screen with blockjump hub signatures** · all open · runs that agree at hub level but not cell by cell would show up as new twin candidates.
37. **"One lemma away" board**: list every machine reduced to a single open condition (halts-iff map, GoodPair, RoundGood, NoBreak, window lemma) with that condition in one sentence · all open · makes the cheapest wins visible to every thread.
38. **Upstream sync job**: weekly comparison of status pages against bbchallenge, cryptids and busycoq decisions, flagging pages to update · all · several pages still read "open" for machines decided elsewhere.

## Compute

39. **Resume the G two-way hunt** past 6,448 rounds as a longrun job · 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB · either ending decides the machine; runs alongside item 5.
40. **Run the F05 list map deeper** (10^200 to 10^1000) logging the minimum first block of each start-A run · F05 start twins · evidence for item 2's bound and a check on the 6-cell margin.
41. **Blockjump far run** of 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- with a 111-window logger · that machine · supplies the cases item 4 must cover, for free during the run.

## Explainers and visualizations

42. **Equivalence map page**: an interactive graph of twins, start twins, conditional pairs and their conditions (EQUIVALENCES.md as a picture) · F05, F08, F10, R04 classes · the most-asked "how many questions are really left" answered at a glance.
43. **Explainer for the newly proved 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---**: carry counter, tape end and 13-phase start as a step-through, linked to the Lean theorems · that machine · the newest full decision deserves the best page.
44. **Recursion explorer** for G: an interactive call-tree of one round (depth, x + 4 factorization, near misses to 2^a and 5·2^a) · 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB · makes the machine's whole question visible, and helps item 5.
45. **Two-counter view** (binary 3n left, base-3 n right, junk and 111 windows highlighted) · 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- · shows the no-111 question directly.
46. **Translated counter level page**: counter epochs, wall and trail drawn per level · the two translated-counter machines · supports items 6 and 7.
47. **Particle diagram generator**: one tool that draws particle spacetime from the cycle-level models (mirror pair, (1110)^n system, wall counter) · items 10 and 11 machines · shared visuals across three families.
48. **Page weight audit**: measure and shrink the heaviest Pages assets so each deploy stays small · all pages · fewer, lighter Pages runs under the GitHub activity limits.

## Infrastructure

49. **Lean build cache**: share compiled .olean files for tools/lean/TM across threads (in /mnt/project-files) so checks start in seconds · all Lean work · every thread rebuilds the same library now.
50. **Merge-train budget report**: have the merge train log pushes, API writes and Pages runs per day against the limits note · infrastructure · guards against the account suspension that happened before.

## Resources the person could provide

Nothing new is blocking. The vampire orbits (parked) would still need a machine with about 100 GB of local disk;
items 19 to 22 need the person's go-ahead before any PR is opened on busycoq.
