# What others know about 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_HHH0RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^10.9 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: leaky; hazard: $P(\text{halt}) \approx 6\times10^{-5}$, hazard $\propto 1/T$ squared by the shield to $\sum t^{-2} < \infty$.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> We define the configuration for $a, c \ge 0$:
>
> $$
> P_1(a, c) := 0^\infty \ 1^a \ \mathrm{A}{>} \ 1^c \ 0^\infty.
> $$
>
> Starting from $P_1(2, 1)$ (reached after 6 steps from the blank tape), the machine follows the map
> $T$:
>
> $$
> T(P_1(a, c)) = \begin{cases}
>   P_1(2, a+1) & \text{if } c = 0, \\
>   P_1(a+2, 0) & \text{if } c = 1, \\
>   P_1(a+3, c-2) & \text{if } c \ge 2 \text{ and } a \text{ is even}, \\
>   \text{Halt} & \text{if } c = 2 \text{ and } a \text{ is odd}, \\
>   G(\lfloor a/2 \rfloor, 1) & \text{if } c = 3 \text{ and } a \text{ is odd}, \\
>   G(\lfloor a/2 \rfloor + 1, c-2) & \text{if } c \ge 4 \text{ and } a \text{ is odd},
> \end{cases}
> $$
>
> where $G(k, c)$ (the outcome of the countdown configuration $P_2(k, 0, c)$, with its diagonal
> drain $P_2(k+1, m, c+2) \to P_2(k, m+2, c)$ collapsed) is defined recursively by:
>
> $$
> G(k, c) = \begin{cases}
>   P_1(0, 2c+3) & \text{if } 2k \le c \le 2k+1, \\
>   P_1(4k+4, c-2k-2) & \text{if } c \ge 2k+2, \\
>   G(k - \lfloor c/2 \rfloor - 1, 2c+3) & \text{if } c < 2k.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Problem 2 — trigger **EQ (shrinking target) with leaky parity shield**, growth
> linear (mass $2k+c$, drift $+2$/cycle), shield leaky (odd-$c$ regime blocks the coincidence).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 6\times10^{-5}$, hazard $\propto 1/T$ squared by the shield to
> $\sum t^{-2} < \infty$
>
> *Simulated horizon:* $7\times10^{16}$ TM steps (exact accelerated rules)
>
> *Why it is hard:* intermittent piecewise-Möbius ratio map $\rho\mapsto(\rho-1)/2$ or
> $2\rho/(1-\rho)$; coincidence $c_0-2k_0=6$ only in the rare even-source regime
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_P1
    (init []) [target]⊢* (cfg_P1 2 1)
shift_C_left
    (k : Nat) (l r : tape) : ((l <+ [1]^k) {{C}}> ([1] +> r)) [target]⊢* (l {{C}}> ([1]^k +> ([1] +> r)))
shift_ED_left
    (k : Nat) (l r : tape) : ((l <+ [11]^k) {{E}}> ([1] +> r)) [target]⊢* (l {{E}}> ([1] +> ([10]^k +> r)))
shift_AB_right
    (k : Nat) (l r : tape) : (l {{A}}> ([01]^k +> r)) [target]⊢* ((l <+ [11]^k) {{A}}> r)
shift_FE_right
    (k : Nat) (l r : tape) : (l {{F}}> ([10]^k +> r)) [target]⊢* ((l <+ [10]^k) {{F}}> r)
rule_1
    (a : Nat) : (cfg_P1 a 0) [target]⊢⁺ (cfg_P1 2 (a + 1))
rule_2
    (a : Nat) : (cfg_P1 a 1) [target]⊢⁺ (cfg_P1 (a + 2) 0)
rule_3
    (m d : Nat) : (cfg_P1 (2 * m) (d + 2)) [target]⊢⁺ (cfg_P1 (2 * m + 3) d)
odd_P1_to_E
    (m d : Nat) : (cfg_P1 (2 * m + 1) (d + 2)) [target]⊢⁺ ((default <+ [01]^(m + 2)) {{E}}> ([1]^d +> default))
rule_4_halt
    (m : Nat) : ∃ cfg', ((cfg_P1 (2 * m + 1) 2) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_5
    (m : Nat) : (cfg_P1 (2 * m + 1) 3) [target]⊢⁺ (cfg_P2 m 1 0)
rule_6
    (m d : Nat) : (cfg_P1 (2 * m + 1) (d + 4)) [target]⊢⁺ (cfg_P2 m 2 d)
rule_P2_c0
    (l : tape) (m : Nat) : (((((l << 1) << 0) <+ [11]^m) {{A}}> default)) [target]⊢⁺ (l {{A}}> ([1]^(2 * m + 3) +> default))
rule_7
    (m : Nat) : (cfg_P2 0 m 0) [target]⊢⁺ (cfg_P1 0 (2 * m + 3))
rule_8
    (k' m : Nat) : (cfg_P2 (k' + 1) m 0) [target]⊢⁺ (cfg_P2 k' 0 (2 * m + 3))
rule_9
    (k m : Nat) : (cfg_P2 k m 1) [target]⊢⁺ (cfg_P2 k (m + 1) 0)
rule_P2_c2
    (l : tape) (m d : Nat) : (((((l << 1) << 0) <+ [11]^m) {{A}}> ([1]^(d + 2) +> default))) [target]⊢⁺ ((l <+ [11]^(m + 2)) {{A}}> ([1]^d +> default))
rule_10
    (m d : Nat) : (cfg_P2 0 m (d + 2)) [target]⊢⁺ (cfg_P1 (2 * m + 4) d)
rule_11
    (k' m d : Nat) : (cfg_P2 (k' + 1) m (d + 2)) [target]⊢⁺ (cfg_P2 k' (m + 2) d)
step_P1_all
    (a c : Nat) : ∃ cfg', ((cfg_P1 a c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_P2_all
    (k m c : Nat) : ∃ cfg', ((cfg_P2 k m c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_state
    ∀ s : State, match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone = true | .P_1 a 0 => rule_1 a | .P_1 a 1 => rule_2 a | .P_1 a (c + 2) => by have ha : (∃ m, a = 2 * m) ∨ (∃ m, a = 2 * m + 1)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 A> 1 1 0 0` | 9 | 1 of 5 cells wrong, once; always the cell 2 to the left | `rule_4_halt` |
| `0 1 1 1 A> 1 1 0 0` | 13 | 1 of 7 cells wrong, once; always the cell 4 to the left | `rule_4_halt` |
| `0 1 1 1 1 1 A> 1 1 0 0` | 17 | 1 of 9 cells wrong, 2 times | `rule_4_halt` |
| `0 1 1 1 1 1 1 1 A> 1 1 0 0` | 21 | 1 of 11 cells wrong, once; always the cell 8 to the left | `rule_4_halt` |
| `0 1 1 1 1 1 1 1 1 1 A> 1 1 0 0` | 25 | 1 of 13 cells wrong, once; always the cell 10 to the left | `rule_4_halt` |
| `0 1 1 1 1 1 1 1 1 1 1 1 A> 1 1 0 0` | 29 | 1 of 15 cells wrong, once; always the cell 12 to the left | `rule_4_halt` |
| `0 1 1 1 1 1 1 1 1 1 1 1 1 1 A> 1 1 0 0` | 33 | 1 of 17 cells wrong, once; always the cell 14 to the left | `rule_4_halt` |
| `0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 A> 1 1 0 0` | 37 | 1 of 19 cells wrong, once; always the cell 16 to the left | `rule_4_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "E(x, 0) or E(x, 1)": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CubicCap.v, line 3446](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CubicCap.v#L3446)
- [verify/Eqv_Misc.v, line 307](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L307): proved to halt together with `1LB1RE_1LC1LA_0RD1LB_1RB1RD_1LF0RA_---0LE`
- [verify/Eqv_v2.v, line 20410](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L20410): proved to halt together with `1LB1LA_1RC1RD_0LA1RB_1RB1LE_1RF0LD_---0RE`
- [verify/Eqv_v3.v, line 7785](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7785): proved to halt together with `1LB1LD_0RC0RA_1RA1RC_1LA1RE_1LF0RD_---0LE`

## Wiki and community tracker

- Tracker class: Cubic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^23.7 steps (trusted).
- We have our own proved map: `lean/Phases.lean` (state frame map (2–3 per tag), halts when e(x, z) with z ≤ 1).
