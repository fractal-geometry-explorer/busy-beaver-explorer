# BB(6) tracker vs. our holdout analysis

Source: the uploaded `BB6.xlsx` (community tracker, created 22 Nov 2025; its own Statistics sheet says the
"Results" tab is outdated, "Direct Simulation" current as of 2 Sep 2026). Our side: the 608-machine list plus
`status.json` of every `holdouts/<machine>/` folder with all hand-backs G01–G13 applied (602 folders, the 6 older
`bb6-*` machines kept separately). Per-machine join: [`bb6_tracker_vs_ours.csv`](bb6_tracker_vs_ours.csv).

## What the tracker contains

| sheet | content |
|---|---|
| Results | 1534 machines (the older holdout list): Status (NONHALT 342, HALT 34, EQUIVALENCE 56, CRYPTID 18, blank 1083), a behaviour class (38 classes), notes, sources, who did it |
| Statistics | counts per class; 998 informal holdouts, ~100 "unknown behaviour", 18 cryptids + 4 potential |
| Direct Simulation | machines not yet simulated to 10^14 (141) and 10^15 (184) |
| Category 1 / 2 / 3 | dyuan's "bounded inductive rules or halts" list (incl. most cryptids); mxdys's 50 random holdouts; Katelyn Doucette's "two arrays of integers" machines |
| Level 1 / Level 0 / Discarded | machines worked on extensively / mentioned with some behaviour / mentioned but untouched |
| Unverified probably incorrect | 6 informal claims the tracker itself doubts |
| Classifications, Archive | machines listed by class; old 10^12 simulation notes |

All 608 of our machines appear in it. 589 have no status there, 18 are CRYPTID, 1 is NONHALT.

## Agreements

- **All 18 tracker cryptids** are ones we independently reduced to a Collatz-type question, most with a kernel-checked
  `halts_iff` (Antihydra, Lucy's Moonlight, the "probviously halting tetrational" ones, the Antihydra-like 4m/3 ones).
  We call all of them open, matching the tracker.
- **Class labels line up.** Of 72 "Bell-like" machines, our descriptions of 55 are Collatz/Antihydra/3-2 maps; of
  92 "Shift-overflow counter", 81 of ours are counters; of 86 "Skelet 1-like Class 1", 77 are counters.
- The tracker's doubted claims (NONHALT(?) for 1RB0RE_1LC0RA_0LD0LB_..., 1RB1RB_0LC0LD_...; HALT(?) for
  1RB0RE_0RC---_1LD1LE_...) are all still open with us; nothing we found contradicts the doubt.

## Disagreements / new information

1. **1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC** — tracker: **NONHALT**, mxdys, `SOCSSv5.v` (March 2026).
   Ours: open (G12 "up/down two counters with resets", family 3b). Checked 12 Nov: `SOCSSv5.v` actually proves the
   twin 1RB1LC_..._1LA1LA (mirrored as 1LB1RC_..._1RA1RA), which is not in our 608. The proof of *this* machine is
   ccz181078/busycoq PR #58 (`verify/ShiftOverflowCounter_F1C.v`, 9,737 lines, 5 Nov 2026, Dennis Koshta), ending in
   `Lemma nonhalt: ~halts tm c0` with no Admitted/axioms; it reuses SOCSSv5's wall-invariant approach. Not yet
   compiled by us. Its 4 siblings in family 3b are all "Shift-overflow counter" in the tracker and all open with us.
2. **Our two proofs are new to the tracker:** 1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC and
   1RB0LE_1RC---_1RD1RE_1LA0RF_0RC0LA_0LC0RB are both unlabelled "Bell-like" there.
3. **G05's near-proof 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---** is "Unknown" there and on the not-simulated-to-10^14
   list; our result (C 7 reached at step 1.67·10^10, then C k → C k+1 forever, proved in Lean) goes beyond it.
4. **1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB** — tracker (nerdyjoe): "should be CTL-able". Ours: open, rewriting
   rule not decoded. Worth a CTL / regular-language attempt with larger windows.

## How the 1534 list shrank to 608 (where methods worked)

Classes almost fully cleared: Counter Class 1, Skelet 17-like, List merging, Bouncer + Complex Counter (100%),
Sync bouncer counter 92%, Chaotic Fractal 81–90%, Skelet 1-like Class 2 86%, Shift-overflow counter 78%,
Bell eats counter 76%. Barely touched: Chaotic Bell Class 3 and Chaotic 1dCA-like in bell (0%), Bell-like 14%,
Quadratic Mess 22%, Skelet 1-like Class 1 23%.

## Suggested next targets

1. **Import mxdys's `SOCSSv5.v` proof** for 1RB1LC_0RC0RB_..._1LA1LC, then try the same method on its family-3b
   siblings and the other 87 "Shift-overflow counter" machines (the class where that tooling cleared 78%).
2. **CTL attempt on 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB.**
3. **Finish G05's 1RB0RC_1LA0LD_..._1RC---** (only the reach to C 7 is unproved).
4. Leave the 18 cryptids and the "probviously halting" machines (1RB0LA_0RC0RB_..., 1RB1LC_1LC1RD_..., the
   tetrational ones) for last: both sources agree they are Collatz-hard.

---

# Update 12 Nov: the newer tracker (artifact, "as of November 3, 2026") and busycoq's open PRs

The newer tracker lists 607 machines: our 608 minus 1RB0LE_1RC1RE_0RD1RC_1LA0LB_1LF0RB_---1LD, proved and merged
in busycoq's BB6 branch (head 33209bc, 3 Nov; still the head today). It gives each machine a status (pattern 216,
lottery 120, rules 98, cryptid 54, little 52, reported 38, open PR 23, proof ready 6), a one-line note and the furthest
simulation. Its notes say they were written by AI agents and may be wrong. Classes are the spreadsheet's.

I read busycoq's open PRs #40 and #43–#68 (one shallow git fetch, no API calls). **46 of our 608 machines have a
Rocq proof in an open, unmerged PR: 12 halting, 34 nonhalting.** The per-machine join, including PR numbers, is in
[`bb6_new_tracker_vs_ours.csv`](bb6_new_tracker_vs_ours.csv).

- Halting: PR45 (1), PR47 (2), PR49 (2), PR59 (3), PR60 (2, incl. "Lopsided Camper" and 1RB0LF_1RC1RA_..., which we
  had as a one-number map), PR64 (1), PR66 (1).
- Nonhalting: PR43 (3), PR44 (3, incl. our 1RB0LE_1RC---_...), PR46, PR48, PR50 (2), PR51, PR52, PR53, PR54 (4),
  PR55 (7), PR56, PR57 (a family-3b sibling), PR58 (1RB1LC_..._1LA1LC), PR61–63 (3 translated cyclers), PR67 (2,
  both called cryptids by the new tracker), PR68.
- PRs after the tracker's 3 Nov date (PR55–PR68) add 26 machines it doesn't show as having a proof.
- PR44's latest commit removes its proof of 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---, which the tracker still credits
  to PR44, so that machine is open again.
- PR56 proves 1RB1RB_0LC0LD_... nonhalting, the claim the spreadsheet called "unlikely to be correct".

Ours vs. the newer tracker:
- **1RB0LF_1LC0LA_1RA0RD_---1RE_1LA1RC_0LB0RC** (our Lean nonhalting proof) is "some structure seen, no rule found"
  there and in no PR. This proof is ours alone.
- **1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC---** (G05 near-proof) is "a bouncer over a periodic texture" there, simulated
  to 1.2e13. It is in no PR either.
- 1RB1LB_1LC0RD_..._---0RB ("should be CTL-able") is "reported" there and in no PR.

Next targets that avoid duplicating others' work: skip the 46 PR-covered machines; finish and submit our two
machines above; then the family-3b siblings not yet in a PR (1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE,
1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC--- (PR40 only reduces it), 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB), using
the PR57/PR58 methods.
