# What others know about 1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 61): nonhalting. Files: `PR_LongTranslatedCycler.v`, `PR_LongTranslatedCycler_Siblings.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/PR_LongTranslatedCycler.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler.v#L1): `cpre_c0:  to_config (Streams.const s0) 0 0 cpre = c0`
- [verify/PR_LongTranslatedCycler.v, line 14](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler.v#L14): `cpre_c0:  to_config (Streams.const s0) 0 0 cpre = c0`
- [verify/PR_LongTranslatedCycler.v, line 36](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler.v#L36): `cpre_c0:  to_config (Streams.const s0) 0 0 cpre = c0`
- [verify/PR_LongTranslatedCycler.v, line 216](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler.v#L216): `cpre_c0:  to_config (Streams.const s0) 0 0 cpre = c0`
- [verify/PR_LongTranslatedCycler.v, line 323](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler.v#L323): `cpre_c0:  to_config (Streams.const s0) 0 0 cpre = c0`
- [verify/PR_LongTranslatedCycler_Siblings.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/PR_LongTranslatedCycler_Siblings.v#L8): `nonhalt_from:  is_some (run T 2000 4900 2000 (cpre_from q)) = true -> ~ halts tm0 (blank_from q)`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m48](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m48) (6 files name this machine)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/mgen](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/mgen)

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 1.08e17  steps.
- Newer tracker: Exact sweep laws. A phase map picks (5b+d)/3, (7b+d)/5 or b+13 by residues. Built tapes can halt.
- Tracker: simulated to: 2.9e28 steps
