# What others know about 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof or run:** halts, by shok-ing (github.com/shok-ing): https://github.com/shok-ing/bb6/tree/main/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LCHHH/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^4.4 steps (7 December snapshot, method not stated).

### Their description

> Self-contained baseline module for `1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`
> (`1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---`,
> `m_1rb0re_1lc0ra_1ld0lc_0le0lb_1ra1rf_0lchhh`).
>
> Provides:
> 1. Canonical transition table `tm172`, 6-state raw micro-step `step172` with `pushTrim`
>    (normalizing trailing blank `false` at empty half-tapes via `ListBlank.cons_default`),
>    and exact raw-TM soundness (`step172_sound`, `step172_reachesPlus`, `step172_halt`).
> 2. 1-step monotone global flips density potential `D172` (`D172_step_le`) verified over
>    all 108 boundary/state contexts (`cD_ok` by kernel `decide`), giving bilateral
>    `bs.length ≤ 4 * ones bs + 8` at both `l = []` and `r = []`.
> 3. Direct structural `List.rec` multi-step `C1` sweep at `r = []` (`sweep_C1_Rempty`).

## Other repositories

- [shok-ing/bb6: 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---) (2 files name this machine)
- [shok-ing/bb6: 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/rocq](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/rocq)
- [shok-ing/bb6: 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/sim](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA---/sim) (6 files name this machine)
- [shok-ing/bb6: 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---) (2 files name this machine)
- [shok-ing/bb6: 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/rocq](https://github.com/shok-ing/bb6/tree/a31f720/1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC---/rocq)
- [shok-ing/bb6: README.md](https://github.com/shok-ing/bb6/tree/a31f720/README.md)

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: Mirror twins: a shift-overflow bouncer counter whose block slowly erodes.
- Tracker: simulated to: 1.9e17 steps
