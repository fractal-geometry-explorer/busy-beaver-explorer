# What others know about 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_HHH0RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^11.0 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: leaky; hazard: $P(\text{halt}) \approx 1.2\times10^{-4}$ ($\propto 1/T$).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $a, w \ge 0$ (the $k = 0$ Poincaré section of
> $0^\infty \ (10)^a \ 1^{2k+1} \ \mathrm{D}{>} \ 1^{w+1} \ 0^\infty$, along whose orbit only
> $k \in \lbrace 0, 2 \rbrace$ occurs):
>
> $$
> D(a, w) := 0^\infty \ (10)^a \ 1 \ \mathrm{D}{>} \ 1^{w+1} \ 0^\infty.
> $$
>
> Starting from $D(0, 1)$ (reached after 13 steps from the blank tape), with
> $m = \lfloor w / 2 \rfloor$, the machine follows the map $T$:
>
> $$
> T(D(a, w)) = \begin{cases}
>   D(a - m - 1, 2w + 3) & \text{if } a > m, \\
>   D(0, 2w + 2) & \text{if } a = m, \\
>   \text{Halt} & \text{if } w = 2a + 2, \\
>   D(2a + 2, 2w - 4a - 5) & \text{if } 2a + 3 \le w \le 2a + 5, \\
>   E(2a + 2, w - 2a - 6) & \text{if } w \ge 2a + 6,
> \end{cases}
> $$
>
> where $E(a, w)$ (`evalK2`) evaluates the $k = 2$ configuration
> $0^\infty \ (10)^a \ 1^5 \ \mathrm{D}{>} \ 1^{w+1} \ 0^\infty$ until returning to $k = 0$ or
> halting:
>
> $$
> E(a, w) = \begin{cases}
>   D(a - m - 1, 2w + 7) & \text{if } a > m, \\
>   D(0, 2w + 6) & \text{if } a = m, \\
>   \text{Halt} & \text{if } w = 2a + 2, \\
>   D(2a + 4, 2w - 4a - 5) & \text{if } 2a + 3 \le w \le 2a + 5, \\
>   E(2a + 4, w - 2a - 6) & \text{if } w \ge 2a + 6.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Problem 2 — trigger **EQ with leaky parity shield**, growth linear, shield leaky.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 1.2\times10^{-4}$ ($\propto 1/T$)
>
> *Simulated horizon:* $10^{16}$ TM steps
>
> *Why it is hard:* third sibling of `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`/`1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` with reset offset $+2$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_P1 1)
shift_E_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([11] ^ k) l) r) (Cfg.headLeft E l (append ([10] ^ k) r))
shift_B_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([10] ^ k) r)) (Cfg.headRight B (append ([11] ^ k) l) r)
shift_C_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft C (append ([1] ^ k) l) r) (Cfg.headLeft C l (append ([1] ^ k) r))
shift_F_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([10] ^ k) r)) (Cfg.headRight F (append ([10] ^ k) l) r)
shift_A_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ k) r)) (Cfg.headRight A (append ([11] ^ k) l) r)
step_P1_c1
    ReachesPlus target (cfg_P1 1) (cfg_P1 3)
step_P1_ge2
    (w : ℕ) : ReachesPlus target (cfg_P1 (w + 2)) (cfg_D1 0 1 w)
step_P2_c1
    (a : ℕ) : ReachesPlus target (cfg_P2 a 1) (cfg_P2 a 3)
step_P2_ge2
    (a w : ℕ) : ReachesPlus target (cfg_P2 a (w + 2)) (cfg_D1 (a + 1) 1 w)
sweep_case1
    (k w : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 1) w) (Cfg.headRight B (append ([1] ^ (2 * k + 2)) default) (append [1] (append ([1] ^ w) default)))
step_D1_case1_ge2
    (k w : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 1) (w + 2)) (cfg_D1 0 (2 * (k + 1) + 2) w)
step_D1_case1_w0
    (k : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 1) 0) (cfg_P1 (2 * k + 4))
step_D1_case1_w1
    (k : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 1) 1) (cfg_P1 (2 * k + 6))
sweep_case2
    (k w : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 2) w) (Cfg.headRight F (append [101] (append ([01] ^ k) default)) (append [1] (append ([1] ^ w) default)))
step_D1_case2_w0
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_D1 0 (2 * k + 2) 0) cfg' ∧ (step target cfg').isNone
step_D1_case2_w1
    (k : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 2) 1) (cfg_P2 k 3)
step_D1_case2_w2
    (k : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 2) 2) (cfg_P2 k 5)
step_D1_case2_w3
    (k : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 2) 3) (cfg_P2 k 7)
step_D1_case2_ge4
    (k w : ℕ) : ReachesPlus target (cfg_D1 0 (2 * k + 2) (w + 4)) (cfg_D1 (k + 1) (2 * 2 + 1) w)
sweep_case3
    (a k w : ℕ) : ReachesPlus target (cfg_D1 (a + 1) (2 * k + 1) w) (Cfg.headRight A (append ([1] ^ (2 * k + 2)) (append ([01] ^ a) default)) (append [01] (append ([1] ^ w) default)))
step_D1_case3_ge2
    (a k w : ℕ) : ReachesPlus target (cfg_D1 (a + 1) (2 * k + 1) (w + 2)) (cfg_D1 a (2 * (k + 2) + 1) w)
step_D1_case3_w0
    (a k : ℕ) : ReachesPlus target (cfg_D1 (a + 1) (2 * k + 1) 0) (Cfg.headLeft C (append ([01] ^ a) default) (append ([1] ^ (2 * k + 5)) default))
step_D1_case3_w1
    (a k : ℕ) : ReachesPlus target (cfg_D1 (a + 1) (2 * k + 1) 1) (Cfg.headLeft C (append ([01] ^ a) default) (append ([1] ^ (2 * k + 7)) default))
step_state
    ∀ s : State, match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesPlus target (encode s) cfg' ∧ (step target cfg').isNone | .P_1 0 => step_P1_c1 | .P_1 (w + 1) => step_P1_ge2 w | .P_2 a 0 => step_P2_c1 a | .P_2 a (w + 1) => step_P2_ge2 a w | .D_0_odd k 0 => step_D1_case1_w0 k | .D_0_odd k 1 => step_D1_case1_w1 k | .D_0_odd k (w + 2) => step_D1_case1_ge2 k w | .D_0_even k 0 => step_D1_case2_w0 k | .D_0_even k 1 => step_D1_case2_w1 k | .D_0_even k 2 => step_D1_case2_w2 k | .D_0_even k 3 => step_D1_case2_w3 k | .D_0_even k (w + 4) => step_D1_case2_ge4 k w | .D_succ_odd 0 k 0 => by have h
d1_closed_case1
    (w k : ℕ) (ih : ∀ m < w, IH_Prop m) : StepsToClosed target ps (cfg_D1 0 (2 * k + 1) w)
d1_closed_case2
    (w k : ℕ) (ih : ∀ m < w, IH_Prop m) : StepsToClosed target ps (cfg_D1 0 (2 * k + 2) w)
d1_closed_case3
    (w a k : ℕ) (ih : ∀ m < w, IH_Prop m) : StepsToClosed target ps (cfg_D1 (a + 1) (2 * k + 1) w)
step_P1_closed
    (c : ℕ) (hc : c ≥ 1) : StepsToClosed target ps (cfg_P1 c)
step_P2_closed
    (a c : ℕ) (hc : c ≥ 1) : StepsToClosed target ps (cfg_P2 a c)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 1 D> 1 0 0` | 8 | 1 of 5 cells wrong, 706 times | `step_D1_case2_w0` |
| `0 1 1 1 1 D> 1 0 0` | 12 | 1 of 7 cells wrong, 695 times | `step_D1_case2_w0` |
| `0 1 1 1 1 1 1 D> 1 0 0` | 16 | 1 of 9 cells wrong, 695 times | `step_D1_case2_w0` |
| `0 1 1 1 1 1 1 1 1 D> 1 0 0` | 20 | 1 of 11 cells wrong, 691 times | `step_D1_case2_w0` |
| `0 1 1 1 1 1 1 1 1 1 1 D> 1 0 0` | 24 | 1 of 13 cells wrong, 691 times | `step_D1_case2_w0` |
| `0 1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0 0` | 28 | 1 of 15 cells wrong, 688 times | `step_D1_case2_w0` |
| `0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0 0` | 32 | 1 of 17 cells wrong, 687 times | `step_D1_case2_w0` |
| `0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 D> 1 0 0` | 36 | 1 of 19 cells wrong, 673 times | `step_D1_case2_w0` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "E(x, 0) or E(x, 1)": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CubicCap.v, line 3562](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CubicCap.v#L3562)
- [verify/Eqv_v3.v, line 9927](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9927): proved to halt together with `1RB1RD_0LC0LA_0RA1LC_1RA1LE_1RF0LD_---0RE`

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1RD 0LC1RA 0RA1LC 1RA1LE 1RF0LD ---0RE](https://wiki.bbchallenge.org/wiki/1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE).
- Tracker class: Cubic Mess, listed as a cryptid.
- Tracker note: Similar to BMO 1?
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 167,772,159 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23.8 steps (trusted).
- We have our own proved map: `lean/Phases.lean` (state frame map (2–3 per tag), halts when e(x, z) with z ≤ 1).
