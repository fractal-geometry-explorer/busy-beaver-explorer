# Group G10 (66 machines): first pass

All 66 folders are taken over by hand (README, status.json with family, claims and explainer sections, Lean rules).
All 66 Lean folders check (no sorry, no axioms). No machine is decided: all are "open".
Hand-backs: /mnt/project-files/repo/handback/G10-1 … G10-6 (apply in order).

## Collatz-like reductions (the strongest results)
- 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA: two-region bouncer; resets Z(2k) -> Z(3k+3) (k odd) / Z(3k+1) (k even);
  odd t halts exactly at t = 2^(j+1)-2j-7. The map is checked against direct runs for t < 400; blank orbit 44 -> 67 -> 99 ...
  avoids halting for 10^4 iterations. Lean: sweep rule and one cycle rule.
- 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA: halving at the wall; halts iff a halving chain starts at a power of 2.
  Lean: the final halting step.
- 1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---: halving cascade; halts iff an overflow carry is a power of 2 (the map
  matches all 1779 simulated transitions; 2·10^10 map steps without a halt).
- 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA: a one-number map X -> f(X); the blank run is the orbit of 13.
- 1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB: blocks split 1:3 by quarters (proved in Lean for odd M >= 11), mod-4 Collatz-like.
- 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE, 1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC: two-region bouncers with
  Collatz-like resets; the second halts from (10)^y 11 exactly at y = 2^j-j-5, and its run's tanks were 2^j-5 (near misses).
- 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---: a 4/3 width map per pass.
- 1RB1LA_1LC0RE_---0LD_*: two siblings with halving/splitting block cascades.

## Counters and structured bouncers
- 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB: bouncer with a nested ternary counter; the ternary step is proved in Lean for all n.
- 1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---: frozen blocks plus a live block; one inner bounce proved in Lean for all sizes.
- Base-3 lists: 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---, 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD.
- Base-2 or base-4 cascades: 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC, 1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA,
  1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC (runs of length 2^k-1).
- Sorted lists of runs 1^(6j+1): 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---, 1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD--- (same run),
  1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF, 1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE.

## Chaotic (defect gases in a periodic background, no rule found)
About 25 machines, including the wiki's "potential Cryptid" 1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF
(Lean, native_decide: every halt is within six cells of the left end).
