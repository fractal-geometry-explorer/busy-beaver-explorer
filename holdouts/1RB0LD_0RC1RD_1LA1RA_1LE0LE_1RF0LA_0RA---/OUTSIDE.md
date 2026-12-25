# What others know about 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, merged into its BB6 branch, pull request 122): nonhalting. Files: `M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.v`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/NonHalt/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean) (main at `b4d84c3`): proof that it never halts.

### Their description

> `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` (1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---, `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---`).
> derived_from:
>   suspects/partial/accelerated/
>     m_1rb0ld_0rc1rd_1la1ra_1le0le_1rf0la_0rahhh/has_queried_acceleration.lean
>
> ## Proof Overview
>
> We prove `IsNotHalt target_tm` constructively (no excluded-middle bypass, no unverified native
> evaluation, no incomplete goals; axioms strictly inside `{propext, Quot.sound, Classical.choice}`)
> via **strong induction on step fuel** over a **topologically sorted 578-node tail-parametric
>   abstract
> fixed-point certificate**:
>
> 1. **Verified macro engine** (adapted from `has_queried_acceleration.lean`): encodes configurations
>    via `evalSegCfg m L R` over `SegMode ∈ {.mAR, .mA0R, .mEL}`, plus accelerated `seg_desc_run`,
>    `seg_W3_run`, `seg_T_run`, `seg_drain`, `seg_sea_enter`, `seg_era_mod0`, `seg_era_mod2`.
> 2. **Constructive fuel combinators (`SafeFrom`)**: a state is `SafeFrom P cfg fuel` if it either
>    runs `fuel` raw steps without halting or reaches a state satisfying `P` in `1 ≤ m ≤ fuel` steps.
>    Every `≥ 1`-step transition strictly decreases `fuel` (`Nat.strong_induction_on`), while every
>    `0`-step structural decomposition strictly decreases the node index (`0..577`) along a verified
>    topological order (`Nat.strong_induction_on`).
> 3. **Tail-parametric diode certificate (578 nodes, 174 deduplicated exit buckets)**:
>    checked in 19 pure-kernel `decide +kernel` chunks (`cert_chunk_0..18`) over `noncomputable def`
>    radix-8 lookup tables and pure-`Bool` equality. Soundness establishes:
>    - `E(6, ANY)` (node 576): `mAR (0 :: 0 :: 1^6 ++ L) R` exits ONLY as `MZ 0`
>      (`mA0R L (0 :: 1 :: _)`), draining `L = 1^m ++ [0]` directly to `mAR [] (2^(m + 2) ++ _)`.
>    - `S1(7, ANY)` (node 577): `mAR (0 :: 1^7 ++ L) R` exits ONLY as `MZ 0` with tail
>      `2^c ++ (h + 5) :: _` (`c ≥ 0`), draining `L = 1^m ++ [0]` directly to
>      `mAR [] (2^(m + 2 + c) ++ (h + 5) :: _)`.
> 4. **Universal `h ≥ 4` sweep & exponential loop closure**:
>    - Blank tape reaches `mAR [] (5 :: 1^2)` in 44 steps, then 8 deterministic Collatz eras
>      (`2 → 6 → 12 → 20 → 30 → 44 → 62 → 86 → 118`) reach `mAR (E 78) [1, 1]`.
>    - From any `mAR (E k) R` with `k ≥ 42` (`78 ≥ 42`): `E(6)` drains to `a = k - 4 ≥ 38` twos,
>      `seg_desc_run` enters `S1(7)` above `a - 8` ones, `S1(7)` drains to `a' = k - 10 + c ≥ 32`
>      twos before a digit `≥ 5`, `seg_sweep_ge4` + `seg_drain` + `seg_sea_enter` lift back to
>      `mAR (E (2 * ((2 * a') / 3))) _`, where `2 * ((2 * a') / 3) ≥ 42` strictly closes the loop.

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.v, line 1](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.v#L1): `sound:  ~ halts tm c0`
- [verify/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.v, line 28](https://github.com/ccz181078/busycoq/blob/2e09779/verify/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.v#L28): `sound:  ~ halts tm c0`

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Open PR 44, by Claude (Heron), proves that it never halts. Not merged yet.
- Tracker: simulated to: 1.4e79 steps
