# What others know about 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 153): nonhalting. Files: `verify/Long56.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_1RB0RE.lean) (main at `b4d84c3`): proof that it never halts.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^3,766 steps (7 December snapshot, method not stated).

### Their description

> `IsNotHalt` proof for `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`.
>
> A *visit* `V s s'` enters the right half-tape `s` in state `B` on its first cell and
> leaves in state `C` one cell to its left, having replaced `s` by `s'`. Seven local rules
> (`v01` .. `v1101100`) express visits to longer half-tapes through visits to shorter ones.
> With the 4-cell blocks `D = 1100`, `o = 0110`, `i = 0010`, a visit acts on `{o, i}`-words as a
> binary increment, and `V (D x) = D (V (V x))`. At the top level one round maps the right
> half-tape `u` to `0 (V u)`; with `P = 00110` and `G = 0011100`, four rounds map
> `P^j G x` to `P^(j+1) G l` whenever `s = V x` and `V (110 s) = D l` (`epoch`).
>
> Half-tapes are represented by words over `{D, o, i}` in which each `D` also records one
> pending visit to the rest (`Rep`). If `t` represents `s` and the integer rewriting
> `paintw`/`painta` started at `a` is safe on `t`, then `V (110 s) = D l` exists and
> `V^(a-3) l` is represented by the rewritten word followed by the binary digits of the final
> integer (`visit_lemma`). Starting each epoch at `a = 4` gives the word map `Phi`. The words
> `Phi^n [o, o]` are safe for `n < 25` by kernel computation; from `n = 25` on they satisfy
> `InvW` (a fixed prefix of 1296 letters, a fixed suffix of 384 letters and a linear balance
> inequality), which is closed under `Phi` and implies safety.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 7980](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7980): proved to halt together with `1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_1RB1RA`
- [verify/Eqv_v3.v, line 927](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L927): proved to halt together with `1RB0RE_1RC0RA_0RD0LC_1LE1RF_1LC---_0LF1RA`
- [verify/Long56.v, line 1208](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Long56.v#L1208): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One doubling counter behaviour shared by three tables.
- Tracker: simulated to: 1e167 steps
