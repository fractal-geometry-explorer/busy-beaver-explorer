# What others know about 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 154): nonhalting. Files: `verify/Long56.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RBHHH_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA.lean) (main at `b4d84c3`): proof that it never halts.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^41.9 steps (7 December snapshot, method not stated).

### Their description

> `IsNotHalt` proof for `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`.
>
> A *visit* `Visit X Y` of a left half-tape `X` starts in state `E` on the first cell of `X` and
> ends in state `B` one cell to the right, with `X` replaced by `Y` and the right half untouched.
> Seven local rules (`r1` .. `r7`) express visits to longer half-tapes through visits to
> shorter ones. With the four-cell letters `D = 1100`, `o = 0110`, `i = 0010`, a visit acts on a
> word over `{o, i}` as a binary increment, and `V (D x) = D (V (V x))`.
>
> At the top level one round maps the half-tape `X` to `0 (V X)` (`round_top`). With
> `P = 00110` and a fixed 90-cell front `Fc`, four rounds map `P^m Fc B0` to `P^(m+1) Fc B1`,
> where `X = V^2047 B0`, `V (110 X) = D L` and `B1 = V^253952 L` (`epoch`). The rounds in front of
> the counter are computed by a batched evaluator of the visit rules (`ev`, `ev_sound`); the same
> evaluator reaches `P^11 Fc W12` from the blank tape (`base_reach`).
>
> A half-tape is represented by a word over `{D, o, i}` in which each `D` also records one pending
> visit to the rest (`Rep`). `visit_main` shows that if `T` represents `X` and the integer
> rewriting `paint` / `lastA` started at `a` stays `≥ 7` on `T` (`safeb`), then
> `V (110 X) = D L` exists and `V^(a-3) L` is represented by the rewritten word followed by the
> binary digits of the final integer. Joining the last 253952 visits of one epoch with the first
> 2047 visits of the next gives the word map `advance` with `a = 256002`.
>
> The first five words `T12` .. `T16` are safe by computation. From `T17` on the words satisfy
> `Inv`: a fixed prefix of 80 letters, a fixed suffix of 32 letters, and a linear balance
> condition, which is closed under `advance` and implies safety (`closure`).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Long56.v, line 1214](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Long56.v#L1214): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One doubling counter behaviour shared by three tables.
- Tracker: simulated to: 1.0e55 steps
