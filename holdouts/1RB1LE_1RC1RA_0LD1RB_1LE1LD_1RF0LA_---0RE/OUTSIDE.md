# What others know about 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_HHH0RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^10.8 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: partial; hazard: $P(\text{halt}) \lesssim 10^{-6}$ (convergent $\sum m^{-2}$ tail).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> We define the configuration for $b, d \ge 0$:
>
> $$
> E(b, d) := 0^\infty \ (10)^b \ 1111 \ \mathrm{E}{>} \ 1^{d+2} \ 0^\infty.
> $$
>
> Starting from $E(0, 1)$ (reached after 28 steps from the blank tape), with $c = d + 1$ and
> $m = \lfloor d / 2 \rfloor$, the machine follows the map $T$:
>
> $$
> T(E(b, d)) = \begin{cases}
>   E(0, 2c+3) & \text{if } b = m+1, \\
>   E(2, 2c+1) & \text{if } b = m+2, \\
>   E(b-m-3, 2c+5) & \text{if } b \ge m+3, \\
>   E(0, 2c+2) & \text{if } b \le m \text{ and } c - 2b \le 2, \\
>   \text{Halt} & \text{if } b \le m \text{ and } c - 2b = 3, \\
>   E(2b+2, 2(c-2b)-7) & \text{if } b \le m \text{ and } 4 \le c - 2b \le 6, \\
>   E(2b+4, c-2b-7) & \text{if } b \le m \text{ and } c - 2b \ge 7.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ (second-order coincidence)**, growth exponential ($2^n$
> cascade), shield partial (even-$c$ parity shield blocks 99.8% of visits).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \lesssim 10^{-6}$ (convergent $\sum m^{-2}$ tail)
>
> *Simulated horizon:* exact rule simulation
>
> *Why it is hard:* halting requires both $c = 2b-4$ and $c_{\text{odd}} = 2^{k+3}-2k-5$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 41 longer or further statements are only in the file.

```text
init_reaches_pat_D
    ReachesStar target (init []) (evalTapePattern pat_D fun k => match k with | 0 => 1 | 1 => 0 | 2 => 0 | _ => 0)
init_reaches_ps
    ∃ cfg₀, ReachesStar target (init []) cfg₀ ∧ IsInPatternSet ps cfg₀
step_base
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h_step : step target c₁ = some c₂) (h_in : IsInPatternSet ps c₂) : ∃ cfg', ReachesPlus target c₁ cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_chain
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h_step : step target c₁ = some c₂) (h_next : ∃ cfg', ReachesPlus target c₂ cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)) : ∃ cfg', ReachesPlus target c₁ cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_4
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_4 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_2
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_2 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_5
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_5 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_6
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_6 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_3
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_3 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_1
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_1 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_0
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_0 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_10
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_10 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_30
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_30 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_36
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_36 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_46
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_46 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_42
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_42 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_37
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_37 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_38
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_38 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_58
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_58 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_59
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_59 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_52
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_52 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_47
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_47 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_43
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_43 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_39
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_39 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_31
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_31 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_26
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_26 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_22
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_22 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_18
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_18 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_14
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_14 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_9
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_9 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_27
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_27 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_23
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_23 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_19
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_19 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_32
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_32 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_40
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_40 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_48
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_48 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_70
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_70 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_63
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_63 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_71
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_71 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_64
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_64 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_60
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_60 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_53
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_53 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_49
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_49 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_44
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_44 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_54
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_54 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_50
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_50 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_41
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_41 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_33
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_33 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_28
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_28 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_24
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_24 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_20
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_20 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_15
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_15 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_11
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_11 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_34
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_34 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_29
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_29 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_25
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_25 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_21
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_21 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_16
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_16 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_12
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_12 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_pat_17
    (vars : ℕ → ℕ) : ∃ cfg', ReachesPlus target (evalTapePattern pat_17 vars) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CubicCap.v, line 3204](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CubicCap.v#L3204)
- [verify/Eqv_v3.v, line 9027](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9027): proved to halt together with `1RB1LE_1RC1RA_0LD0LB_1LE1LD_1RF0LA_---0RE`

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1LE 1RC1RA 0LD1RB 1LE1LD 1RF0LA ---0RE](https://wiki.bbchallenge.org/wiki/1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE).
- Tracker class: Cubic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^23.9 steps (trusted).
- We have our own proved map: `lean/Phases.lean` (state frame map (2–3 per tag), halts when e(x, z) with z ≤ 1).
