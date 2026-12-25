# What others know about 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 152): nonhalting. Files: `verify/Long56.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LCHHH_0LD0RE.lean) (main at `b4d84c3`): proof that it never halts.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^4,614 steps (7 December snapshot, method not stated).

### Their description

> Half-tapes are read from the head to the right.  A visit `V` starts in state `B` on the first
> cell of a half-tape `S` and ends in state `C` one cell to the left, the left side untouched and
> `S` replaced by `V(S)`.  With `D = 1100`, `o = 0110`, `i = 0010` the visits obey
>
>   `V(01 S) = 00 S`, `V(000 S) = 011 S`, `V(i S) = o V(S)`, `V(D S) = D V(V(S))`,
>   `V(00110 S) = 01100 V(S)`, `V(0011100 S) = 0110110 V(S)`, `V(1101100 S) = D V(110 V(S))`.
>
> At the top level the left side is `111` and a round sends `U` to `0 V(U)`; four rounds send
> `P^j 0011100 X` to `P^(j+1) 0011100 L` whenever `V(X) = S` and `V(110 S) = D L`, where
> `P = 00110`.
>
> A word over `{D, o, i}` represents a half-tape: `o` and `i` are themselves, and `D t` represents
> `D X` when `t` represents `V(X)`.  If `T` represents `S`, then `V(110 S) = D L` and
> `V^(a-3)(L)` is represented by `wOut a T ++ bits (wFin a T)`, where the reading of `T` with a
> counter `a` sends `a` to `2a - 2`, `2a`, `(a - 1) / 2` on `D`, `o`, `i` (`access`), provided the
> counter stays at least `3`, and at least `7` before an `i`.  From the blank tape the machine runs
> through `P^j 0011100 X_e` with `V(X_e)` represented by `T_e = Phi^e(oo)`, `Phi` reading from
> `a = 4`.  The side condition is checked by kernel computation for `e < 25` and proved for
> `e ≥ 25` by an invariant on words (`closure`): a fixed prefix `Q` and suffix `tau = bits b`, and a
> rational lower bound `xrun` run along the word.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Long56.v, line 1202](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Long56.v#L1202): `nonhalt:  ~halts tm c0`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One doubling counter behaviour shared by three tables.
- Tracker: simulated to: 1e157 steps
