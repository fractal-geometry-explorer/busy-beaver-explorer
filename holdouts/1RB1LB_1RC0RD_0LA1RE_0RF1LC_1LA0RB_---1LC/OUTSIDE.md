# What others know about 1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 66): halts. Files: `verify/Halt_1RB1LB_1RC0RD.v`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_WordPairs.v, line 230](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L230): `f_spec:  match f c with | Some c' => to_config b c -[machine b]->+ to_config b c' | None => halts (machine b) (to_config b c) end`
- [verify/Eqv_v3.v, line 8901](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8901): proved to halt together with `1LB1RB_1LC0LD_0RA1LE_1LF1RC_1RA0LB_---1RB`
- [verify/Halt_1RB1LB_1RC0RD.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Halt_1RB1LB_1RC0RD.v#L1): `halt_from_ticks:  tickN fuel n D0 = Some ds -> dpass Q4 [Words.W10] ds = PHalt -> halts tm c0`
- [verify/Halt_1RB1LB_1RC0RD.v, line 26](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Halt_1RB1LB_1RC0RD.v#L26): `halt_from_ticks:  tickN fuel n D0 = Some ds -> dpass Q4 [Words.W10] ds = PHalt -> halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: Lower levels hand back, then a tower. Some level endings halt.
- Tracker: simulated to: 1.0e17 steps
