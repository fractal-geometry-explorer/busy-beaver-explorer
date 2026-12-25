# What others know about 1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 43): nonhalting. Files: .

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF.v#L1): `check_ok:  forall start f1 f2 X0, check start f1 f2 = true -> ~ halts tm (lift start X0)`
- [verify/M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF.v, line 19](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB1LC_1LA1RB_1LD0LA_1RE1RD_HHH1RF_1LB0RF.v#L19): `check_ok:  forall start f1 f2 X0, check start f1 f2 = true -> ~ halts tm (lift start X0)`

## Wiki and community tracker

- Wiki: no wiki page of its own; mentioned on the page Non-halting Turing machine.
- Wiki pages that name it (export of 17 November 2026): [Non-halting Turing machine](https://wiki.bbchallenge.org/wiki/Non-halting_Turing_machine).
- Tracker class: Shift-overflow counter.
- Newer tracker: Open PR 43, by Claude (Heron), proves that it never halts. Not merged yet.
- Tracker: simulated to: 1e352 steps
