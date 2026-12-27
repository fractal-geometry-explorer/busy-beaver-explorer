# What others know about 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RF_1LCHHH_1LE1RD_1RA0RC_0LF0LA_0LD0RB.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^5,304 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: partial; hazard: $P(\text{halt}) \approx 1.7\times10^{-3422}$ after 23,083 cascades.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> We define the configuration for $b, c \ge 0$:
>
> $$
> P(b, c) := 0^\infty \ 11 \ (01)^b \ 10101 \ \mathrm{D}{>} \ (10)^c \ 1111 \ 0^\infty.
> $$
>
> Starting from $P(1, 0)$ (reached after 73 steps from the blank tape), the machine follows the
> map $T$:
>
> $$
> T(P(b, c)) = \begin{cases}
>   P(2b+4, c-b-3) & \text{if } c \ge b+3, \\
>   \text{Halt} & \text{if } c = b+2, \\
>   P(0, 2b+6) & \text{if } c = b+1, \\
>   P(b-3c, 4c+6) & \text{if } c \le b \text{ and } 3c+1 \le b, \\
>   P(1, 4c+6) & \text{if } b < 3c+1 \le 3b+1 \text{ and } b - c \text{ is odd}, \\
>   P(0, 4c+6) & \text{if } b < 3c+1 \le 3b+1 \text{ and } b - c \text{ is even}.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ ($2^n$ remainder coincidence)**, growth exponential
> ($\times1.4069$ per cascade), shield partial ($a\ge1$ kills `rule_1_halt`).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 1.7\times10^{-3422}$ after 23,083 cascades
>
> *Simulated horizon:* 23,083 cascades (exact)
>
> *Why it is hard:* `rule_8_halt` requires $P_2(a,0,2)$ at a cascade turnaround
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_P1
    (init []) [target]⊢* (cfg_P1 1 0 0)
rule_1_halt
    (b : Nat) : ∃ cfg', ((cfg_P1 0 b 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_2
    (a b : Nat) : (cfg_P1 (a + 1) b 0) [target]⊢⁺ (cfg_P2 2 (b + 1) a)
rule_3
    (a : Nat) : (cfg_P1 a 0 1) [target]⊢⁺ (cfg_P2 2 0 (a + 1))
rule_4
    (a c : Nat) : (cfg_P1 a 0 (c + 2)) [target]⊢⁺ (cfg_P1 (a + 4) 0 c)
rule_5
    (a b c : Nat) : (cfg_P1 a (b + 1) (c + 1)) [target]⊢⁺ (cfg_P1 (a + 2) b c)
rule_6
    (a b : Nat) : (cfg_P2 a b 0) [target]⊢⁺ (cfg_P1 1 (b + 2) (a + 1))
rule_7
    (a : Nat) : (cfg_P2 a 0 1) [target]⊢⁺ (cfg_P2 2 0 (a + 4))
rule_8_halt
    (a : Nat) : ∃ cfg', ((cfg_P2 a 0 2) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_9
    (a c : Nat) : (cfg_P2 a 0 (c + 3)) [target]⊢⁺ (cfg_P2 2 (a + 2) c)
rule_10
    (a b c : Nat) : (cfg_P2 a (b + 1) (c + 1)) [target]⊢⁺ (cfg_P2 (a + 2) b c)
step_P1_all
    (a b c : Nat) : ∃ cfg', ((cfg_P1 a b c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_P2_all
    (a b c : Nat) : ∃ cfg', ((cfg_P2 a b c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_all
    (cfg : Cfg (Fin 2) (Fin 6)) (h_in : IsInPatternSet ps cfg) : ∃ cfg', ((cfg) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

- No tape obtained from: `rule_1_halt`, `rule_8_halt`. Read them in their file.
- Against our open condition "A doubling leaves exactly one pair": no tape obtained. No tape could be sampled. Their rules 1 and 8 are the stops of the map, which our halts-iff already covers.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^1,051 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^14,000 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- We have our own proved map: `lean/Map.lean` (state (side, n, k), halts when n odd and k = 1).
