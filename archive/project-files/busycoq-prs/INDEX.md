# Open busycoq PRs #40, #43–#68: files and machines

Copied 12 Nov 2026 from https://github.com/ccz181078/busycoq (refs/pull/N/head), files added or changed relative to the BB6 branch (head 33209bc).
**Status recheck, 17 Nov 2026 (git):** the BB6 branch is still at 33209bc, so none of these PRs is merged, and the copies here are byte-identical to the current PR heads for 44 and 47–53. Alex Havrilla commits with a google.com address: PRs 47–54, 56, 67 and 68 are DeepMind's. PRs 69–77 (14–16 Nov) are this project's own submissions (see `busycoq-submit/`). See `../notes/deepmind-busycoq-match.md`.

None of these PRs is merged or maintainer-reviewed. Files depend on the BB6 branch libraries (`verify/*.v`), which are not copied here.
"In our 608" names use our list's spelling; a file may define the machine as its left-right mirror image.

## PR 40: Add iteration theorems for the SOC25Model machines (TM90-TM97, TM135, TM187) (Andrew McKnight, 2026-10-24)
Claim: no holdout decided (supporting results)

- `40/verify/SOC25_Iter.v` (748 lines)
- `40/verify/SOC25_Iter_v3.v` (42 lines)

## PR 43: Prove three BB(6) machines nonhalting: translated cycles with huge periods (Alk, 2026-11-03)
Claim: never halts

- `43/verify/M_1RB1LA_1LA1RC_1RD0RB_1LE1LD_HHH1LF_1RA0LF.v` (536 lines)
  - in our 608: `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF`
- `43/verify/M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF.v` (536 lines)
  - in our 608: `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF`
- `43/verify/M_1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_HHH0LA.v` (978 lines)
  - in our 608: `1RB1LE_0RC1RA_0LD0RB_1LA1LF_0LC1RF_---0LA`

## PR 44: Remove the proof of 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA--- (Alk, 2026-11-05)
Claim: never halts. The latest commit removed the proof of 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---, so that machine is not covered.

- `44/verify/M_1RB0LE_1RCHHH_1RD1RE_1LA0RF_0RC0LA_0LC0RB.v` (509 lines)
  - in our 608: `1RB0LE_1RC---_1RD1RE_1LA0RF_0RC0LA_0LC0RB`
- `44/verify/M_1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_HHH0LD.v` (405 lines)
  - in our 608: `1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_---0LD`
- `44/verify/M_1RBHHH_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA.v` (177 lines)
  - in our 608: `1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA`

## PR 45: Replace the certificate with a segment-rule proof (Alk, 2026-11-05)
Claim: halts

- `45/verify/M_1RB0LE_0RCHHH_1RD0LA_1RE0RA_0LF1LD_1LC1RF.v` (572 lines)
  - in our 608: `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF`

## PR 46: Prove 1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF nonhalting: a binary counter with moving stoppers (Alk, 2026-11-03)
Claim: never halts

- `46/verify/M_1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RFHHH_0RA0RF.v` (953 lines)
  - in our 608: `1RB1RC_0LC1RE_1RA0LD_1LB0RD_0RF---_0RA0RF`

## PR 47: Add halting proofs for BB(6) symbolic-token sibling holdouts #230 and #563 (Alex Havrilla, 2026-11-03)
Claim: halts

- `47/verify/M_1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LBHHH.v` (2814 lines)
  - in our 608: `1RB0LC_1LC0RE_1RF1LD_1LA0LB_1RD1RA_1LB---`
- `47/verify/M_1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RCHHH_1LD0RA.v` (2723 lines)
  - in our 608: `1RB1RC_1LC0LF_1RF0LD_0RE1LB_1RC---_1LD0RA`

## PR 48: Add nonhalting proof for BB(6) DFA-guided transducer holdout #658 (Alex Havrilla, 2026-11-03)
Claim: never halts

- `48/verify/M_1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0REHHH.v` (2620 lines)
  - in our 608: `1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---`

## PR 49: Add halting proofs for BB(6) RLE tower sibling holdouts #35 and #474 (Alex Havrilla, 2026-11-03)
Claim: halts

- `49/verify/M_1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LAHHH.v` (2223 lines)
  - in our 608: `1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA---`
- `49/verify/M_1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RDHHH.v` (2227 lines)
  - in our 608: `1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD---`

## PR 50: Add nonhalting proofs for BB(6) twin excursion holdouts #177 and #574 (Alex Havrilla, 2026-11-03)
Claim: never halts

- `50/verify/M_1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_HHH1RA.v` (1849 lines)
  - in our 608: `1RB0RA_0RC0LD_1LA1RF_1LE1LD_1LB1RE_---1RA`
- `50/verify/M_1RB1RA_1RC1LB_0LD0RA_1RF1LE_HHH1LF_1LC0LF.v` (2009 lines)
  - in our 608: `1RB1RA_1RC1LB_0LD0RA_1RF1LE_---1LF_1LC0LF`

## PR 51: Add nonhalting proof for BB(6) affine RLE holdout #330 (Alex Havrilla, 2026-11-03)
Claim: never halts

- `51/verify/M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.v` (2106 lines)
  - in our 608: `1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---`

## PR 52: Add nonhalting proof for BB(6) cascade transducer holdout #94 (Alex Havrilla, 2026-11-03)
Claim: never halts

- `52/verify/M_1RB0LC_1LC0RB_0LE0LD_1LCHHH_0RA1LF_1LA1LF.v` (3945 lines)
  - in our 608: `1RB0LC_1LC0RB_0LE0LD_1LC---_0RA1LF_1LA1LF`

## PR 53: Add nonhalting proof for BB(6) block-stack holdout #199 (Alex Havrilla, 2026-11-03)
Claim: never halts

- `53/verify/M_1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_HHH1RA.v` (9581 lines)
  - in our 608: `1RB0RA_0RC0LE_1LD1RF_1LB1RD_1LD1LE_---1RA`

## PR 54: Prove nonhalting for four BEC collar BB(6) holdouts (#253, #432, #451, #567) (Alex Havrilla, 2026-11-03)
Claim: never halts

- `54/verify/M_1RB0LD_0RCHHH_0LD0RF_1LE1LD_0LA0RD_0RB1RA.v` (7182 lines)
  - in our 608: `1RB0LD_0RC---_0LD0RF_1LE1LD_0LA0RD_0RB1RA`
- `54/verify/M_1RB0LF_1LC0RD_1LA1LC_HHH0RE_0RB1RA_1LC1LF.v` (7182 lines)
  - in our 608: `1RB0LF_1LC0RD_1LA1LC_---0RE_0RB1RA_1LC1LF`
- `54/verify/M_1RB0LF_1LC0RE_0LD1LC_1LAHHH_0RB1RA_0LE1LF.v` (7182 lines)
  - in our 608: `1RB0LF_1LC0RE_0LD1LC_1LA---_0RB1RA_0LE1LF`
- `54/verify/M_1RB0LF_1LC0RE_0LD1LC_1LAHHH_0RB1RA_1LC1LF.v` (7182 lines)
  - in our 608: `1RB0LF_1LC0RE_0LD1LC_1LA---_0RB1RA_1LC1LF`

## PR 55: Prove seven BB(6) machines nonhalting (Alk, 2026-11-03)
Claim: never halts

- `55/verify/M_1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LAHHH.v` (1490 lines)
  - in our 608: `1RB0LB_0RC0LD_1LD1RE_0LA0RB_0RD1RF_1LA---`
- `55/verify/M_1RB0LD_0RCHHH_0RD0RF_1LE0LA_1LF1LE_1RA0RD.v` (1525 lines)
  - in our 608: `1RB0LD_0RC---_0RD0RF_1LE0LA_1LF1LE_1RA0RD`
  - in our 608: `1RB0RE_1RC0LE_0RD---_0RE0RA_1LF0LB_1LA1LF`
  - in our 608: `1RB0RD_1RC1RB_1LD0LA_1LE0RA_0LF---_0LA0LC`
- `55/verify/M_1RB0RC_1RCHHH_1LD1RE_1LE0LD_1RA0LF_0RC0RB.v` (832 lines)
  - in our 608: `1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB`
- `55/verify/M_1RB0RF_1LC1RA_0RD0LC_1LB1RE_HHH0RA_1RC1RA.v` (3367 lines)
  - in our 608: `1RB0RF_1LC1RA_0RD0LC_1LB1RE_---0RA_1RC1RA`
  - in our 608: `1RB1RF_0RC0LB_1LD1RE_1LB1RF_---0RF_1RD0RA`

## PR 56: Add nonhalting proof for BB(6) bimachine wave holdout #607 (Alex Havrilla, 2026-11-04)
Claim: never halts

- `56/verify/M_1RB1RB_0LC0LD_0LE1LD_1LB0RE_1RA0RF_1RDHHH.v` (3670 lines)
  - in our 608: `1RB1RB_0LC0LD_0LE1LD_1LB0RE_1RA0RF_1RD---`

## PR 57: Prove 1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC--- nonhalting (Alk, 2026-11-04)
Claim: never halts

- `57/verify/M_1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LCHHH.v` (4760 lines)
  - in our 608: `1RB1LE_1RC0RB_1LD1RC_1LA1LE_1LF0LA_1LC---`

## PR 58: Prove 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC nonhalting: a shift-overflow counter (Dennis Koshta, 2026-11-05)
Claim: never halts

- `58/verify/ShiftOverflowCounter_F1C.v` (9737 lines)
  - in our 608: `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC` (as mirror image)
  - in our 608: `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA1LC`

## PR 59: Prove three BB(6) machines halt (E1 = 1RF, 1RB or 0LC) (Alk, 2026-11-06)
Claim: halts

- `59/verify/M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RCHHH.v` (1626 lines)
  - in our 608: `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---`
  - in our 608: `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC---`
  - in our 608: `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD0LC_0RC---`

## PR 60: Prove two BB(6) holdouts halt: Lopsided Camper and 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA (Yeyito, 2026-11-07)
Claim: halts

870 files; the 836 small generated `jobs/*.v` files (5 lines each) are copied but not listed.
- `60/verify/Halt_1RB0LF_1RC1RA/Big.v` (215 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Check.v` (1021 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Cuts.v` (631 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Final.v` (957 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/HAbs.v` (442 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/HBand.v` (469 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/HCore.v` (702 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/HLines.v` (201 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/HTop.v` (1393 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Ints.v` (80 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Map.v` (169 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Num.v` (465 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Rules.v` (609 lines)
  - in our 608: `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`
- `60/verify/Halt_1RB0LF_1RC1RA/Step.v` (436 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Sweep.v` (601 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Vec.v` (176 lines)
- `60/verify/Halt_1RB0LF_1RC1RA/Walk.v` (134 lines)
- `60/verify/LopsidedCamper/Chain.v` (1052 lines)
- `60/verify/LopsidedCamper/Final273.v` (10 lines)
- `60/verify/LopsidedCamper/Halts273.v` (8 lines)
- `60/verify/LopsidedCamper/Kernel273.v` (176 lines)
- `60/verify/LopsidedCamper/Rules273.v` (392 lines)
  - in our 608: `1RB---_0RC0RD_1LD1RB_0LE0LC_1RA0LF_1LD1LE`

## PR 61: Translated cycler proof for 1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC--- (Thomas Reus, 2026-11-09)
Claim: never halts

- `61/verify/PR_LongTranslatedCycler.v` (403 lines)
  - in our 608: `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---`
- `61/verify/RWLAccT.v` (929 lines)
- `61/verify/RWLAccT62.v` (5 lines)

## PR 62: Nonhalting for two more starts of the long translated cycler table (Dennis Koshta, 2026-11-09)
Claim: never halts

- `62/verify/PR_LongTranslatedCycler.v` (403 lines)
  - in our 608: `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---`
- `62/verify/PR_LongTranslatedCycler_Siblings.v` (170 lines)
  - in our 608: `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---`
  - in our 608: `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---`
- `62/verify/RWLAccT.v` (929 lines)
- `62/verify/RWLAccT62.v` (5 lines)

## PR 63: Translated cycler proof for 1RB0LA_1LC0RD_0LD1LA_1LF0RE_1LB1RE_1RD--- (Dennis Koshta, 2026-11-09)
Claim: never halts

- `63/verify/PR_LongTranslatedCycler.v` (403 lines)
  - in our 608: `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---`
- `63/verify/PR_LongTranslatedCycler_2.v` (351 lines)
  - in our 608: `1RB0LA_1LC0RD_0LD1LA_1LF0RE_1LB1RE_1RD---`
- `63/verify/RWLAccT.v` (929 lines)
- `63/verify/RWLAccT62.v` (5 lines)

## PR 64: Halting proof for 1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA (Dennis Koshta, 2026-11-09)
Claim: halts

- `64/verify/Halt_1RB0RB_0LC1RA.v` (15177 lines)
  - in our 608: `1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA`

## PR 65: Add SOBCv5_TimeBound: explicit lower bounds on the halting time and the number of ones of the BB(6) champion (Dennis Koshta, 2026-11-09)
Claim: no holdout decided (supporting results)

- `65/verify/SOBCv5_TimeBound.v` (1460 lines)
  - defines 1 machine(s) not in our 608, e.g. `1RB1RA_1RC---_1LD0RF_1RA0LE_0LD1RC_1RA0RE`

## PR 66: Add Halt_1RB1LB_1RC0RD.v: 1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC halts (Dennis Koshta, 2026-11-10)
Claim: halts

- `66/verify/Halt_1RB1LB_1RC0RD.v` (14490 lines)
  - in our 608: `1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC`

## PR 67: Add nonhalting proofs for BB(6) subtower twin holdouts #56 and #445 (Alex Havrilla, 2026-11-07)
Claim: never halts

- `67/verify/M_1RB0LF_1LC0LD_1RD1LB_HHH1RE_0RA1RE_1LA0LE.v` (2297 lines)
  - in our 608: `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE`
- `67/verify/M_1RB0RE_1LC0RA_1RF0RD_HHH1LE_0LB1LE_1LE1RC.v` (1887 lines)
  - in our 608: `1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC`

## PR 68: Prove 1RB1LF_1RC1RB_1RD0RB_0LE0LF_---1LD_0LE1LA nonhalting (Alex Havrilla, 2026-11-09)
Claim: never halts

- `68/verify/M_1RB1LF_1RC1RB_1RD0RB_0LE0LF_HHH1LD_0LE1LA.v` (2773 lines)
  - in our 608: `1RB1LF_1RC1RB_1RD0RB_0LE0LF_---1LD_0LE1LA`

The whole BB6 branch (head 33209bc), needed to compile these files, is in `BB6-branch-33209bc.tar.gz`.
