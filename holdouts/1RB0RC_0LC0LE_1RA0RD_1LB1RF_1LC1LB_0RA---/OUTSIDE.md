# What others know about 1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 62): nonhalting. Files: `PR_LongTranslatedCycler_Siblings.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 19460](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L19460): proved to halt together with `1LB1RF_0LC0LE_1RD0RA_1RB0RC_1LC1LB_0RD---`
- [verify/PR_LongTranslatedCycler_Siblings.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L6): `nonhalt_from:  is_some (run T 2000 4900 2000 (cpre_from q)) = true -> ~ halts tm0 (blank_from q)`
- [verify/PR_LongTranslatedCycler_Siblings.v, line 145](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L145): `nonhalt:  ~ halts tm c0`
- [verify/PR_LongTranslatedCycler_Siblings.v, line 150](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L150): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Same table as another holdout, from another start.
- Tracker: simulated to: 1.6e46 steps
