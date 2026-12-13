# Where the 13 December proofs could apply: a gear screen and a complement screen

Follow-up to [`outside-proofs-dec13.md`](outside-proofs-dec13.md), which explains busycoq's `SOC_Long49b.v` (gears,
ports, affine certificates) and `Eqv_Long45.v` (one stack machine, complementary frames). The question here: which
other open holdouts could these techniques reach? Two new screens over the 608 list, tools and outputs in
[`tools/gear-screen/`](tools/gear-screen/README.md). Everything below is heuristic (simulation) except the two Coq
files, which compile against busycoq BB6 `1db1e73` with Coq 8.20.1.

## Summary

1. **No new Eqv_Long45-type pair.** A complement-invariant tape screen (run lengths only, so frames written with 0s
   and 1s swapped look the same) recovers the Long45 / Long63 pair, which the raw, mirror and block-code screens
   could not see, and otherwise only pairs already in `related.json` or `EQUIVALENCES.md` (the slowed Pascal twin and
   the PR 82/93 cluster). Together with the exact model screen of 13 December, there is no open pair left that
   shares a stack model of this kind in a way simulation can detect.
2. **No third Long49-type machine.** Long49's letters (`t = 1010`, digit `01010` / `11010`) occur, with that hub,
   only in Long49 and the Long49b machine (both decided). So `SOC_Long49b.v` does not port as is.
3. **But the Long49 architecture is common.** A *gear screen* looks for a hub call under which the tape right of the
   hub is a word over doublers (a letter that passes 2 calls for each call) and digits (gears). 20 open machines
   parse at more than half of their calls, 6 at more than 85%. Calibration: Long49 0.87, Long49b and both Long56
   machines 1.00.
4. **Best new lead: `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`** (G12, page last revised 9 November: "the macro
   configuration has not been found"). Its right half-tape is a binary counter behind doublers: digit `000` / `010`,
   doubler `1110`, transparent `01110`, end `01`. At 98.8% of 7.4 million hub calls in 10^8 steps the whole right
   side parses. The letter laws are proved in busycoq style (`BinDblGears.v`, 0.8 s). This is the Long49 shape (a
   doubler in front of a binary digit chain) on a machine nobody has worked on since early November.
5. **The ternary table.** `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` and its two other starts
   (`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`, `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`) have a radix-3 gear
   (`0110 -> 0010 -> 1110`, one call passed per turn), a two-phase letter `00110 / 11110` (two calls per turn), a
   doubler `110110` and a transparent `1100`; 93 to 97% of calls parse. Proved as gears in `TernGears.v` (one
   `check_gear` line each). This is the only open radix-3 gear found. It does not touch the hard part of these
   machines (the B-overflow transients, see the first machine's page), so it is a tool, not a route.

## 1. The gear screen

`gear.c` enumerates, for both orientations, every hub `(qi, pre) -> (qo, post)` with `|pre| <= 2` (busycoq's
`sideRL` with hub `(qi, <pre)`, `(qo, post)`), and computes the single-call map `w -> (w', k)` on all words of length
1 to 9 with an opaque rest (a call reaching the rest counts as one passed call). Cycles of the map are gears; a fixed
point passing 2 is a doubler. For hubs with both, it parses the real run's right half-tape at hub calls. Ranking:
[`results/ranking.txt`](tools/gear-screen/results/ranking.txt); grouped by letter system:
[`results/clusters.txt`](tools/gear-screen/results/clusters.txt).

Open machines with at least half of their calls fully parsed (best hub):

| parsed | machine | letters (doubler; digits) | what is known |
|---|---|---|---|
| 0.97 | `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | `110110`; `0110/0010/1110`, `00110/11110`, `1100` | ternary table, start A; Lean steady steps, open at B-overflow transients |
| 0.97 | `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | same | same table, other start |
| 0.97 | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | `11`; `0111/0101` | clock family; the same letters as busycoq PR48's decided `1RB0RA_1RC0LC_0LD1RF_1RA1LE_1LD0LB_0RE---` |
| 0.93 | `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | as the ternary table | same table, third start |
| 0.93 (0.99 at 10^8) | `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | `1110`; `000/010`, `01110` | **little prior work; best lead** |
| 0.88 | `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | `1010`; `000/100` | family Y (PR59 visit law) |
| 0.79 | `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` | `1010`; `100/010/110` | |
| 0.75 to 0.76 | four clock machines, `1RB0RF_1RC0RA_…`, `1RB1RF_1RC0RA_…`, `1RB0RE_1LC1RA_…_1LA0LA…`, `…_0RE0LA…` | `1100`; `00/10` | clock family (two tables) |
| 0.71 | `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | `1010`; `000/100` | G11 two-ended counter |
| 0.60 | Long45 and Long63 (`Eqv_Long45` pair) | `1010`; `000/100` resp. `010`; `0010/1010` | tied by busycoq, open |
| 0.50 to 0.58 | `1RB0RB_1LC0LE_…`, two `1RB0LB_0RC0L…` family-Y machines, three base-2/base-3 machines | | known families |

Clusters that share a letter system across tables are all known families (clock, family Y, base 2 and base 3). The
two decided family-Y members (busycoq PR 44 and PR 55) and the decided clock machine (PR 48) are the natural
proof sources for their clusters; earlier notes explain why those ports stall (phases, rare rebuilds).

## 2. The complement-invariant skeleton screen

Eqv_Long45 writes one stack as `0 1^(n+1)` frames in one machine and `1 0^(n+1)` in the other, so raw tapes never
coincide. `skel.c` hashes, at each new cell, the sequence of lengths of runs of 3 or more (symbols ignored, mirror
folded) for 3·10^7 steps per machine. The Long45 pair shares all 8 of its informative hashes. Every other pair with
a high share is already recorded ([`results/skeleton-pairs.txt`](tools/gear-screen/results/skeleton-pairs.txt));
the remaining "new" lines are near-identical tables that share only an early prefix (similarity at most 0.05).

## 3. What carries over, concretely

- `gear`, `gear_one` and `check_gear` from `SOC_Long49b.v` work unchanged on other tables: each letter law of
  `TernGears.v` and `BinDblGears.v` is one line, including the radix-3 digit. A shared copy of these few lemmas in
  busycoq (rather than one per file) would serve every machine in the table above.
- The screen is a quick test for "is this a Long49-shaped machine?": a hub, a doubler, digit gears, and the fraction
  of calls whose tape parses. The fraction that does not parse is where a port needs new grammar (for Long49b it was
  the `xb`/`e` letters; the screen finds them as extra gears at full coverage).

## Next step

`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`: find the round (what sends calls into the letter zone from the left
end, where the left words `1110`, `11100`, `1100` and the travelling `0000` of its page live), then try Long49's
price on the right side (a doubler doubles the calls, a binary digit halves them). Its only halt is `1 1 1 F>0`.
