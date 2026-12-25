# What others know about 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 155): nonhalting. Files: `verify/Long56.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RBHHH_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE.lean) (main at `b4d84c3`): proof that it never halts.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^4,381 steps (7 December snapshot, method not stated).

### Their description

> A visit `Visit X Y` of a left half tape `X` starts in state `F` on the first cell of `X` and
> ends in state `B` one cell to the right, with `X` replaced by `Y` and everything to the right
> untouched. Seven local rules (`r1` .. `r7`) express visits of longer half tapes through visits of
> shorter ones. With the 4-cell letters `D = 1100`, `o = 0110`, `i = 0010`, a visit acts on a
> word over `{o, i}` as a binary increment, and `V (D X) = D (V (V X))`.
>
> At the top level the tape is `X <F] 111` and one round maps `X` to `0 (V X)` (`hround`). With
> `P = 00110` and a fixed 90-cell front `Fc`, four rounds map `P^m Fc B` to `P^(m+1) Fc B'`, where
> `S = V^2047 B`, `V (110 S) = D L` and `B' = V^253952 L` (`epoch`; the rounds are run by the
> evaluator `ev`).
>
> A half tape is represented by a word over `{D, o, i}` in which each `D` also records one pending
> visit of the rest (`Rep`). `visit_main` shows that if `T` represents `S` and the integer
> rewriting `paint`/`lastA` started at `a` keeps `a ≥ 7` at every cut (`safeb`), then
> `V (110 S) = D L` exists and `V^(a-3) L` is represented by the rewritten word followed by the
> binary digits of the last integer. Starting each epoch at `a = 256002` gives the word map
> `advance`.
>
> The first five words `T12` .. `T16` are safe by computation. From the sixth on the words
> satisfy `Inv`: a fixed prefix of 80 letters, a fixed suffix of 32 letters and a linear balance
> condition, which is closed under `advance` and implies safety (`closure`).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9855](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9855): proved to halt together with `1LB---_0RC0LB_1LA1RD_1RE1RF_1RB0RF_1RE0RA`
- [verify/Long56.v, line 1220](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Long56.v#L1220): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One doubling counter behaviour shared by three tables.
- Tracker: simulated to: 1.0e54 steps
