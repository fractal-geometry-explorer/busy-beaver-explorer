# Holdout equivalences that are not in busycoq (8 December 2026)

Question: which BB(6) holdouts are known to share a halting question (proved or strongly evidenced) but have no
busycoq/Coq proof of that link yet?

Sources read: busy-beaver-explorer main at 7723f8e0 (`holdouts/equivalences.json`, `EQUIVALENCES.md`,
`REDUCED_EQUIVALENCE_SCREEN.md`, `related.json`, every `lean/*.lean` theorem of the form `Halts X ↔ Halts Y`,
`bb6-vampire-family/lean/Orbits.lean`), the fork fractal-geometry-explorer/busycoq (BB6 and all `claude/*` branches),
upstream ccz181078/busycoq BB6 (head still 69c20cb, 2 Dec) and the heads of open PRs 120 to 138, plus the 4 December scan
`notes/busycoq-eqv-scan-20261204/` (every `Eqv*.v` pair up to PR #127: the only holdout–holdout link was the F09 pair).
"Open" means the machine's status.json verdict is still open.

## Already in busycoq (for reference)

| Machines | Link | busycoq |
|---|---|---|
| `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` / `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` (F09) | one tape = other + inserted word | **merged** (#77, Eqv_TailWord.v) |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` / `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` (F10) | block doubling, one list map | open PR #128 (Eqv_Doubling.v) |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` / `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` (R04) | joint 3-symbol tape | open PR #129 (Eqv_R04.v) |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` / `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` (F03) | same DeepMind macro step | open PR #131 (Eqv_F03.v) |

## A. Proved without conditions, no busycoq proof

| Machines | Link | Proof | busycoq |
|---|---|---|---|
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` / `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` (both open) | tables differ only in F0 (`0RB` / `1RC`); runs differ in 12 of 10^7 steps (one cell, re-sync); same DeepMind segmented map `next` | Lean (`tools/deepmind/segmented/pair-1RB1LA/`, `halts_iff_pair`, on DeepMind's library) **and Coq in this repo** (`holdouts/1RB1LA_..._0RB---/coq/SOC23_*.v`, both reduce to one corner condition) | **Merged upstream 9 Dec as `SOC23Pairs.eqv_141` (verify/Eqv_SOC23PairsShort.v, BB6 20f5933); see item29-twin-links/RESULT.md.** Earlier: not submitted. busycoq's Eqv_v2.v links each one only to a non-holdout relabel (TM402, TM1238); the pair itself is not linked. Easiest port: the Coq already exists. |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` / `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` (F11, both open) | one tape = other + inserted word `01010101`; the part left of a fixed cell is a finite shield (26 pairs, same answer to every visit) | Lean kernel, 9 Dec (`halts_iff_partner`, `lean/Shield.lean`; `tools/lean/TM/Shield.lean`); GoodPair no longer needed | **busycoq proof ready** (`verify/Eqv_F11Shield.v`, closed, 3 s; fork PR fractal-geometry-explorer/busycoq#7); submitted upstream as ccz181078/busycoq#142 (9 Dec) |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`, `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` (G07) and `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` (G05, mirror) | each `halts_iff` the same carry-wave digit map from the same digits (`lean/Wave.lean`) | Lean kernel | **in progress** in thread "Prove the three-machine equivalence in busycoq" |

## B. Proved in Lean under one stated condition (the tie is proved; the condition is checked, not proved)

| Machines | Link | Condition | busycoq |
|---|---|---|---|
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF`, `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`, `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` (vampire orbit O2) | E-event maps agree after a shift of n: one orbit, pass for pass (`bb6-vampire-family/lean/Orbits.lean`, `O2.halts_iff`) | `Settled`: the orbit stays in the 99-context table or meets a halting entry. The exact O2 run meets the halting rule at pass 731,899,010,930 with all 87 contexts in the table, so all three **halt by computation** (not yet a proof) | none |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` / `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` (vampire orbit O4 = the R15 pair of the reduced screen) | same orbit shifted by one pass (`O4.halts_iff`) | `Settled` (as above; O4's halt is only reported by Thomas Reus's repo) | none |
| T63 group: `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`, `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`, `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`, `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | one table, four starts; tapes differ by `1010` periods at the left end (`Lockstep.lean`, `one_question`) | Good40600 (checked to 10^14 steps). **Parked 2026-12-09:** reduced to "x1 and x2 never run out together" in the ternary counter, a coincidence question like halting itself; transfer rule [r0, r1, 2, y1, x2, y2, …] → [r0−1, y1+12, x2+2, y2+3, …] measured, 13 of 13 cases (README of `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`, merge-train patch t63-good40600-parked) | none |
| F05 twins, 10 pairs (all open): `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`/`…_1LB---`; `…0LE0LF_1LA0LB_0LE---`/`…_1LA---`; `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---`/`…_1LB---`; `…0LE1LF_1LA0LB_0LB---`/`…_1LD---`; `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---`/`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---`; `1RB0LC_0RC0RF_…_0RC---`/`1RB0LC_0RC1RF_…_0LA---`; `1RB0LC_0RC1RF_…_0RE---`/`…_1RB---`; `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---`/`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---`; `…0RA0RF_0LA---`/`…0RA0RF_1RC---`; `…0RA1RF_0RC---`/`…0RA1RF_1RE---` (full names in `holdouts/equivalences.json`) | tables differ in D1 and F0 only; runs re-sync after each D-reads-1 (`Twin.lean`, `halt_together`) | NoBad: every F-entry is in the window (checked to 10^200 steps). **9 Dec: not provable with current tools** — a bad entry needs a drift near 0 like a halt (`f05-twin-window/RESULT.md`, family README seventh pass); stays conditional | none (not a busycoq candidate) |
| F05 start twins, 7 pairs (all open), e.g. `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---` / `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---` (list in `equivalences.json`, label "F05 start twin") | one table started in A and C; (10)^16 inserted (`StartTwin.lean`) | RoundGood (checked at ~500 left-end events each) | none |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` / `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | same run step for step (`Twin.lean`, `halts_iff_of_noBreak`) | NoBreak (10^7 steps identical). **9 Dec: Lean `noBreak_iff_not_halts_both`: NoBreak ⟺ neither machine halts, so this is not a reduction** (both breaks are halting reads). Detector `1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE---` (Lean `noBreak_iff_det`): no break in 10^54 steps | none (nothing to port) |
| `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` / `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | same run (`Twin.lean`) | NoBreak. **9 Dec: Lean `noBreak_iff`: NoBreak ⟺ neither halts and the non-halting break B_B_1 never comes, so it contains both halting questions; not a reduction.** Detector `1RB1RE_1LC---_1RA1LD_1RG0LA_0LC1RF_---1RD_---0RC` (`noBreak_iff_det`): no break in 10^7585 steps | none (nothing to port) |
| `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` / `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` (Pascal machine) | slowed copy (`Twin.lean`); Lean shows the Pascal machine's list program also rules out every break, so a non-halting proof of the Pascal machine settles both | NoBreak (implied by the list program never failing). **Update 9 Dec:** `Joint.lean` proves unconditionally "one of the two halts ⇔ a break"; "halts iff" is probably false (60/60 perturbed Pascal halts leave the twin running, `c/pairfail.cpp`). Not an equivalence; nothing to port to busycoq | none |

## C. One-way or partial ties (not equivalences)

- `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` / `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`: Lean proves the first writes the
  second's tape until it halts, and halts first if the second halts (one way only).
- Pascal table from other starts: `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` and `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`
  are the Pascal machine's table started in C and D (`Mirror.lean`); same table, different questions.
- Same table, other start (Lean `halts_iff` to the other start; no lockstep, so separate questions): the four
  `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` table machines, the four `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` table
  machines, `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` / `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` (same block map, starts
  E and C; busycoq PR #127 proves a reduction for each, no link), `1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---` /
  `1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---` (two orbits of one 3/2 reset map).
- G12 star (`Family.lean`, `star_halts_iff`): `1RB1LB_1RC1LE_1RD0LF_0LA0RD_---1LD_0LD1LF`,
  `1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF`, `1RB1LC_1RC0LF_0LD0RC_1RA1LE_---1LA_0LC1LF`. Moot: open busycoq PRs #133–135
  prove all three never halt.
- Proved links from a holdout to a non-holdout table (could become busycoq Eqv lemmas but decide nothing):
  `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` ↔ DeepMind's nonhalting table started in C (`SyncDM.lean`);
  `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` ↔ `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` from B (`Twin.lean`).

## D. Observed only (runs or sampled tapes match; nothing proved)

From `related.json` same_tapes (10^7 steps) and the hash screen, pairs of open machines not covered above:
`1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` / `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---`;
`1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` / `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`;
`1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` / `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`;
`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` / `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`;
`1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` / `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` / `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`;
`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` / `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` (mirror; "stage law" relatives);
`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` / `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`;
`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` / `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`;
`1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` / `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`;
`1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` / `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` (tables differ only in A1);
`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0RD_0LB---` / `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`;
`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` / `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`;
plus the F05 hash-screen pairs in `equivalences.json` (kind "observed").
Open machines that follow a *decided halting* machine's run (PR 82/93 cluster: `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`,
`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`, `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`, `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`,
`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`): the reduced screen showed nothing local forces them to halt where the partner does.

## Ties that were tried and fail (for completeness)

F08 insertion pair (both now halt by outside computation), F06 insertion pair (coupling breaks near 10^22 steps), the mirror
pair `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` / `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` (Partner.lean shows the tables
alone cannot tie them), the map pair `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` / `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`,
and four F05 A/C pairs.

## Suggested next ports, cheapest first

1. The segmented pair `1RB1LA_…_0RB---` / `…_1RC---`: the Coq proof already exists in the repo; it needs packaging as an Eqv file.
2. The Pascal slowed twin, if NoBreak can be discharged. (The two NoBreak "same run" pairs are dropped: on 9 Dec Lean showed their NoBreak contains both machines' halting questions; see thread "Prove the step-for-step twins never break".)
3. The vampire O2 trio: a Coq port of the orbit shift plus one run of the checker would decide all three (they halt).
