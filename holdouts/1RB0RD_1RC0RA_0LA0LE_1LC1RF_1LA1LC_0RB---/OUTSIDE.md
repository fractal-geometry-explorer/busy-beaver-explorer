# What others know about 1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 62): nonhalting. Files: `PR_LongTranslatedCycler_Siblings.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/PR_LongTranslatedCycler_Siblings.v, line 5](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L5): `nonhalt_from:  is_some (run T 2000 4900 2000 (cpre_from q)) = true -> ~ halts tm0 (blank_from q)`
- [verify/PR_LongTranslatedCycler_Siblings.v, line 118](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L118): `nonhalt:  ~ halts tm c0`
- [verify/PR_LongTranslatedCycler_Siblings.v, line 123](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L123): `nonhalt:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 2.48e25 steps.
- Newer tracker: Same table as another holdout, from another start.
- Tracker: simulated to: 2.6e27 steps
