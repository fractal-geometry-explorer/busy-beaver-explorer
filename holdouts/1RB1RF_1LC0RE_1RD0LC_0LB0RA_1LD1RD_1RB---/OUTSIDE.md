# What others know about 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^1,081 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $E([])$ in 6 raw steps, where $E(R)$ has state `E` reading `0` between the blank left tape
> and $1\,\mathrm{encStack}(R)$.
>
> ## Accelerated Transition Rules
>
> ```text
> E([])           -> E([0, 0])
> E(0 :: R)       -> E(scanPass(false, [false, false], R))
> E(1 :: R)       -> E(scanPass(true, [false], R))
> E((d + 2) :: R) -> Halt
>
> scanPass scans right over digits in {0, 1, 2, 3} (halting on any digit >= 4) and then sweeps left
> via retPass + finishRet to produce the next right stack.
>
> Start: E([]), reached after 6 raw TM steps
> ```
>
> From step 1 onward (`E([0, 0])`), the leading stack digit is invariantly `0`, yielding a reduced
> single-stack transition system $E_{\mathrm{HL}}(R) := E(0 :: R)$ starting at $E_{\mathrm{HL}}([0])$
> that eliminates `finishRet` and the unreachable outer branches.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
finish_retEnd
    (d : ℕ) (R : List ℕ) {c : Cfg (Fin 2) (Fin 6)} (h : ReachesPlus target c (retEnd (d :: R))) : ReachesPlus target c (encode (.E (finishRet (d :: R))))
step_retPass
    ∀ (n : ℕ) (bs : List Bool), bs.length ≤ n → ∀ (carry : Bool) (R : List ℕ), ReachesPlus target (retCfg carry bs R) (encode (.E (retPass carry bs R)))
step_ret
    (carry : Bool) (bs : List Bool) (R : List ℕ) : ReachesPlus target (retCfg carry bs R) (encode (.E (retPass carry bs R)))
step_scanPass
    (R : List ℕ) : ∀ (isF : Bool) (bs : List Bool), match scanPass isF bs R with | some R' => ReachesPlus target (scanCfg isF bs R) (encode (.E R')) | none => ∃ cfg', ReachesStar target (scanCfg isF bs R) cfg' ∧ (step target cfg').isNone
step_accel
    (s : State) : match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 8650](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L8650): proved to halt together with `1RB---_1LC0RE_1RD0LC_0LB0RF_1LD1RD_1RB1RA`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Digit law proved in Rocq for all sizes: walls form a base-3 odometer. A far run is checking whether a real halt can be reached.
- Tracker: simulated to: 1.0e20 steps

## Used here

- DeepMind's map ran here for 65,535 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^124.1 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^292 bounces without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- DeepMind states a deeper reach (10^1,081).
