# What others know about 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RBHHH_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Counter6. Their stated simulation reach: 10^4,429 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> We define the configuration for $a, d \ge 0$:
>
> $$
> P(a, d) := 0^\infty \ 1111 \ (01)^a \ 1 \ \mathrm{C}{>} \ 011 \ (01)^d \ 1 \ 0^\infty.
> $$
>
> Starting from $P(1, 1)$ (reached after 70 steps from the blank tape), the machine follows
> the map $T$:
>
> $$
> T(P(a, d)) = \begin{cases}
>   P(a-d-2, 2d+3) & \text{if } a \ge d+2, \\
>   \text{Halt} & \text{if } a = d+1, \\
>   P(2a+4, 1) & \text{if } a = d, \\
>   P(4a+6, d-3a) & \text{if } a < d \text{ and } 3a+1 \le d, \\
>   P(4a+6, 2) & \text{if } a < d < 3a+1 \text{ and } d - a \text{ is even}, \\
>   P(4a+6, 1) & \text{if } a < d < 3a+1 \text{ and } d - a \text{ is odd}.
> \end{cases}
> $$

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_P2
    (init []) [target]⊢* (cfg_P2 0 0 2)
rule_1
    (b c : Nat) : (cfg_P1 0 (2 * b) c 0) [target]⊢⁺ (cfg_P2 0 0 (b + c + 2))
rule_2
    (b c : Nat) : (cfg_P1 0 (2 * b + 1) c 0) [target]⊢⁺ (cfg_P1 (b + c) 4 1 2)
rule_3
    (c : Nat) : (cfg_P1 1 0 c 0) [target]⊢⁺ (cfg_P1 c 4 1 2)
rule_4
    (c : Nat) : (cfg_P1 1 1 c 0) [target]⊢⁺ (cfg_P1 0 0 1 (c + 2))
rule_5
    (c : Nat) : (cfg_P1 1 2 c 0) [target]⊢⁺ (cfg_P2 0 2 (c + 3))
rule_6_halt
    (b c : Nat) : ∃ cfg', ((cfg_P1 1 (b + 3) c 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_7
    (a b c : Nat) : (cfg_P1 (a + 2) b c 0) [target]⊢⁺ (cfg_P1 a b 1 (c + 2))
rule_8_halt
    (d : Nat) : ∃ cfg', ((cfg_P1 0 0 0 (d + 1)) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_9
    (c d : Nat) : (cfg_P1 0 0 (c + 1) (d + 1)) [target]⊢⁺ (cfg_P4 c 4 1 (d + 2))
rule_10
    (b c d : Nat) : (cfg_P1 0 (2 * b + 2) c (d + 1)) [target]⊢⁺ (cfg_P4 (b + c) 4 1 (d + 2))
rule_11
    (b c d : Nat) : (cfg_P1 0 (2 * b + 1) c (d + 1)) [target]⊢⁺ (cfg_P1 0 0 (b + c + 2) d)
rule_12
    (a b c d : Nat) : (cfg_P1 (a + 1) b c (d + 1)) [target]⊢⁺ (cfg_P1 a b (c + 2) d)
rule_13_halt
    ∃ cfg', ((cfg_P2 0 0 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_14
    (c : Nat) : (cfg_P2 0 0 (c + 1)) [target]⊢⁺ (cfg_P1 c 4 1 1)
rule_15
    (b c : Nat) : (cfg_P2 0 (2 * b + 2) c) [target]⊢⁺ (cfg_P1 (b + c) 4 1 1)
rule_16
    (b c : Nat) : (cfg_P2 0 (2 * b + 1) c) [target]⊢⁺ (cfg_P3 0 0 (b + c + 2))
rule_17
    (a b c : Nat) : (cfg_P2 (a + 1) b c) [target]⊢⁺ (cfg_P3 a b (c + 2))
rule_18_halt
    ∃ cfg', ((cfg_P3 0 0 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_19
    (c : Nat) : (cfg_P3 0 0 (c + 1)) [target]⊢⁺ (cfg_P1 c 4 1 2)
rule_20
    (b c : Nat) : (cfg_P3 0 (2 * b + 2) c) [target]⊢⁺ (cfg_P1 (b + c) 4 1 2)
rule_21
    (b c : Nat) : (cfg_P3 0 (2 * b + 1) c) [target]⊢⁺ (cfg_P2 0 0 (b + c + 2))
rule_22
    (a b c : Nat) : (cfg_P3 (a + 1) b c) [target]⊢⁺ (cfg_P2 a b (c + 2))
rule_23_halt
    ∃ cfg', ((cfg_P4 0 0 0 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_24
    (c : Nat) : (cfg_P4 0 0 (c + 1) 0) [target]⊢⁺ (cfg_P1 c 4 1 1)
rule_25
    (b c : Nat) : (cfg_P4 0 (2 * b + 2) c 0) [target]⊢⁺ (cfg_P1 (b + c) 4 1 1)
rule_26
    (b c : Nat) : (cfg_P4 0 (2 * b + 1) c 0) [target]⊢⁺ (cfg_P3 0 0 (b + c + 2))
rule_27
    (a b c : Nat) : (cfg_P4 (a + 1) b c 0) [target]⊢⁺ (cfg_P3 a b (c + 2))
rule_28_halt
    (d : Nat) : ∃ cfg', ((cfg_P4 0 0 0 (d + 1)) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_29
    (c d : Nat) : (cfg_P4 0 0 (c + 1) (d + 1)) [target]⊢⁺ (cfg_P1 c 4 1 (d + 2))
rule_30
    (b c d : Nat) : (cfg_P4 0 (2 * b + 2) c (d + 1)) [target]⊢⁺ (cfg_P1 (b + c) 4 1 (d + 2))
rule_31
    (b c d : Nat) : (cfg_P4 0 (2 * b + 1) c (d + 1)) [target]⊢⁺ (cfg_P4 0 0 (b + c + 2) d)
rule_32
    (a b c d : Nat) : (cfg_P4 (a + 1) b c (d + 1)) [target]⊢⁺ (cfg_P4 a b (c + 2) d)
step_P1_all
    (a b c d : Nat) : ∃ cfg', ((cfg_P1 a b c d) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_P2_all
    (a b c : Nat) : ∃ cfg', ((cfg_P2 a b c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_P3_all
    (a b c : Nat) : ∃ cfg', ((cfg_P3 a b c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_P4_all
    (a b c d : Nat) : ∃ cfg', ((cfg_P4 a b c d) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_all
    (cfg : Cfg (Fin 2) (Fin 6)) (h_in : IsInPatternSet ps cfg) : ∃ cfg', ((cfg) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_state
    ∀ s : State, match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone = true | .P_1 0 b c 0 => by simp only [next] split_ifs with h · have h_r
```

### Tapes they prove halting

- No tape obtained from: `rule_6_halt`, `rule_8_halt`, `rule_13_halt`, `rule_18_halt`, `rule_23_halt`, `rule_28_halt`. Read them in their file.
- Against our open condition "A near-power-of-2 chain": no tape obtained. No tape could be sampled. Their six halting rules are the stops of the map, which our halts-iff already covers.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 10510](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10510): proved to halt together with `1LB0LD_1LC1LF_1RD---_1RE1LA_0RF0RB_0RA0LC`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m46](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m46)

## Wiki and community tracker

- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Simulated to 1e2848
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^50,000,000 steps (native).
- We have our own proved map: `lean/MapThm.lean` (state (x, m, s), halts when m odd and x = 0).
