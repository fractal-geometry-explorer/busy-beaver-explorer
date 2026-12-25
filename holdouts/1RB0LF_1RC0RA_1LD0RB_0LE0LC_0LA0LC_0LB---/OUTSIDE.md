# What others know about 1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 51): nonhalting. Files: .

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> Combines the six kernel-verified Entry milestone phases (`init [] ⊢* C(8)` in
> `752,265,440,525,431,967` steps) with the symbolic affine Return certificate (`C(k + 8) ⊢⁺ C(k + 9)`
> in `304,037,417,082 + 119,808 * k` steps for every `k : ℕ`) to establish `IsNotHalt target` and
> `¬ ConjectureMachines.Halts machine`.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CTLv2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CTLv2.v): the same table started in another state.
- [verify/M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.v#L1): `entry_to_c8:  c0 -->* evalEntryCfg entryMilestone8`
- [verify/M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.v, line 16](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LF_1RC0RA_1LD0RB_0LE0LC_0LA0LC_0LBHHH.v#L16): `entry_to_c8:  c0 -->* evalEntryCfg entryMilestone8`

## Wiki and community tracker

- Tracker class: Chaotic Ack-like Bell.
- Newer tracker: Open PR 51, by Dahoas, proves that it never halts. Not merged yet.
- Tracker: simulated to: 7.5e17 steps
