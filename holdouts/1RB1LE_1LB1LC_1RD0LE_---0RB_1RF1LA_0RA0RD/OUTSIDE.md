# What others know about 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1LB1LC_1RD0LE_HHH0RB_1RF1LA_0RA0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LE_1LB1LC_1RD0LE_HHH0RB_1RF1LA_0RA0RD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Counter6. Their stated simulation reach: 10^38,609 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD`
> ([bbchallenge Wiki](https://wiki.bbchallenge.org/wiki/1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD),
> `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD`, `suspect_122`, analyzed by Polygon).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$E(q, a, b, c) := 0^\infty\,\mathrm{E}{>}\,0\,0^q\,1^a\,0\,1^b\,0\,1^c\,0^\infty \quad (q < 2)$$
> at $E(1, 3, 0, 0)$ in 12 steps, and every $E(q, a, b, c)$ with $q \in \{0, 1\}$ advances in
> `ReachesPlus` either to another $E(q', a', b', c')$ with $q' \in \{0, 1\}$ or to a halting
> configuration (via the intermediate right-sweep family
> $F(d, a, b, c) := 0^\infty\,1^{d+1}\,\mathrm{F}{>}\,1^a\,0\,1^b\,0\,1^c\,0^\infty$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> E(q, a, b, c) = 0^inf E> 0 0^q 1^a 0 1^b 0 1^c 0^inf   (q in {0, 1})
> F(d, a, b, c) = 0^inf 1^(d+1) F> 1^a 0 1^b 0 1^c 0^inf
>
> E(0, a, b, c)         -> F(0, a, b, c)
> E(1, a+1, b, c)       -> F(1, a+1, b, c)
> E(1, 0, b+1, c)       -> F(2, b+1, c, 0)
> E(1, 0, 0, c+1)       -> E((c+2) % 2, c+2, 3, 0)
> E(1, 0, 0, 0)         -> Halt
>
> F(d, 2k+4, b, c)      -> F(d+1, 2k, b+3, c)
> F(d, 0, b+1, c)       -> F(d+1, b+1, c, 0)
> F(d, 0, 0, c+1)       -> F(d+1, 0, c+1, 0)
> F(d, 0, 0, 0)         -> E((d+1) % 2, d+1, 3, 0)
> F(d, 1, b, c)         -> Halt
> F(0, 2, b, c)         -> E((b+2) % 2, b+2, c+3, 0)
> F(1, 2, b, c)         -> E(1, b+4, c, 0)
> F(d+2, 2, b, c)       -> E((d+1) % 2, d+1, b+4, c)
> F(d, 3, b, c)         -> E((d+b+2) % 2, d+b+2, c+3, 0)
> F(0, 2k+5, b, c)      -> Halt
> F(1, 2k+5, b, c)      -> E(1, 2k+3, b+6, c)
> F(d, 2k+5, b, 0)      -> E((d+1) % 2, d+1, 2k+1, b+3)
>
> Start: E(1, 3, 0, 0), reached after 12 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Restricting to canonical parity $q = a \bmod 2$ (`E(a, b, c) := E(a \bmod 2, a, b, c)`),
> contracting the odd-$a$ drain $E(1, 2k + 5, b, c) \to E(1, 2k + 3, b + 6, c)$ in closed form, and
> eliminating the even-block $F$-sweeps via `evalF0`, `evalF1`, and `evalFGe2` yields a
> single-family, 3-counter map $T$ on $E(a, b, c)$ starting at $E(3, 0, 0)$:
>
> $$
> T(E(a, b, c)) = \begin{cases}
>   F_0(\lfloor a / 2 \rfloor, b, c) & \text{if } a \text{ is even}, \\
>   \text{Halt} & \text{if } a = 1, \\
>   E(b + 3a - 6, c + 3, 0) & \text{if } a \ge 3 \text{ is odd},
> \end{cases}
> $$
>
> where $F_0(k, b, c)$, $F_1(k, b, c)$, and $F_{\ge 2}(d, k, b, c)$ (`evalF0`, `evalF1`, and
> `evalFGe2`, corresponding to $F(0, 2k, b, c)$, $F(1, 2k, b, c)$, and $F(d + 2, 2k, b, c)$, with
> termination measure $5k + 3b + 4c$ on $F_{\ge 2}$) are defined by:
>
> $$
> \begin{aligned}
>   F_0(k, b, c) &= \begin{cases}
>     E(1, 3, 0) & \text{if } k = 0,\ b = 0,\text{ and } c = 0, \\
>     F_1(0, c, 0) & \text{if } k = 0,\ b = 0,\text{ and } c \ge 1, \\
>     F_1(b/2, c, 0) & \text{if } k = 0 \text{ and } b \ge 2 \text{ is even}, \\
>     \text{Halt} & \text{if } k = 0 \text{ and } b = 1, \\
>     E(c + 3, 3, 0) & \text{if } k = 0 \text{ and } b = 3, \\
>     E(2, b - 4, c + 3) & \text{if } k = 0 \text{ and } b \ge 5 \text{ is odd}, \\
>     E(b + 2, c + 3, 0) & \text{if } k = 1, \\
>     F_1(k - 2, b + 3, c) & \text{if } k \ge 2,
>   \end{cases} \\
>   F_1(k, b, c) &= \begin{cases}
>     E(2, 3, 0) & \text{if } k = 0,\ b = 0,\text{ and } c = 0, \\
>     F_{\ge 2}(0, 0, c, 0) & \text{if } k = 0,\ b = 0,\text{ and } c \ge 1, \\
>     F_{\ge 2}(0, b/2, c, 0) & \text{if } k = 0 \text{ and } b \ge 2 \text{ is even}, \\
>     \text{Halt} & \text{if } k = 0 \text{ and } b = 1, \\
>     E(c + 4, 3, 0) & \text{if } k = 0 \text{ and } b = 3, \\
>     E(3, b - 4, c + 3) & \text{if } k = 0 \text{ and } b \ge 5 \text{ is odd}, \\
>     E(b + 4, c, 0) & \text{if } k = 1 \text{ and } b \text{ is odd}, \\
>     F_{\ge 2}(0, b/2, c + 3, 0) & \text{if } k = 1 \text{ and } b \text{ is even}, \\
>     F_{\ge 2}(0, k - 2, b + 3, c) & \text{if } k \ge 2,
>   \end{cases} \\
>   F_{\ge 2}(d, k, b, c) &= \begin{cases}
>     E(d + 3, 3, 0) & \text{if } k = 0,\ b = 0,\text{ and } c = 0, \\
>     F_{\ge 2}(d + 1, 0, c, 0) & \text{if } k = 0,\ b = 0,\text{ and } c \ge 1, \\
>     F_{\ge 2}(d + 1, b/2, c, 0) & \text{if } k = 0 \text{ and } b \ge 2 \text{ is even}, \\
>     \text{Halt} & \text{if } k = 0 \text{ and } b = 1, \\
>     E(d + c + 5, 3, 0) & \text{if } k = 0 \text{ and } b = 3, \\
>     E(d + 4, b - 4, c + 3) & \text{if } k = 0 \text{ and } b \ge 5 \text{ is odd}, \\
>     E(d + 1, b + 4, c) & \text{if } k = 1, \\
>     F_{\ge 2}(d + 1, k - 2, b + 3, c) & \text{if } k \ge 2.
>   \end{cases}
> \end{aligned}
> $$

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_E 1 3 0 0)
shift_B_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B (append [0] l) (append ([1] ^ k) r)) (Cfg.headRight B (append [0] (append ([1] ^ k) l)) r)
shift_E_left_pair
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([11] ^ k) l) r) (Cfg.headLeft E l (append ([11] ^ k) r))
shift_E_left_even
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([1] ^ (2 * k)) l) r) (Cfg.headLeft E l (append ([1] ^ (2 * k)) r))
bounce_B_110
    (l r : tape) : ReachesPlus target (Cfg.headRight B (append [0] l) (append [110] r)) (Cfg.headLeft E l (append [0111] r))
sweep_B_right_bounce
    (m : ℕ) (l s : tape) : ReachesPlus target (Cfg.headRight B (append [0] l) (append ([1] ^ (m + 2)) (append [0] s))) (Cfg.headLeft E (append ([1] ^ m) l) (append [0111] s))
turn_E_zero_to_F
    (l r : tape) : ReachesPlus target (Cfg.headLeft E (append [0] l) r) (Cfg.headRight F (append [1] l) r)
turn_E_01_to_E
    (l r : tape) : ReachesPlus target (Cfg.headLeft E (append [1] (append [0] l)) r) (Cfg.headLeft E l (append [01] r))
turn_E_default_1_to_E
    (r : tape) : ReachesPlus target (Cfg.headLeft E (append [1] default) r) (Cfg.headRight E default (append [001] r))
finish_left_E_exact
    {cfg : Cfg (Fin 2) (Fin 6)} (n b c : ℕ) (h : ReachesPlus target cfg (Cfg.headLeft E (append ([1] ^ (n + 1)) default) (append [0] (append ([1] ^ b) (append [0] (append ([1] ^ c) default)))))) : ReachesPlus target cfg (cfg_E ((n + 1) % 2) (n + 1) b c)
step_B_ge2_to_E
    (d m' n p : ℕ) : ReachesPlus target (cfg_B d (m' + 2) n p) (cfg_E ((d + m' + 1) % 2) (d + m' + 1) (n + 3) p)
halt_F_a1
    (d b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_F d 1 b c) cfg' ∧ (step target cfg').isNone
step_F_a3_to_E
    (d b c : ℕ) : ReachesPlus target (cfg_F d 3 b c) (cfg_E ((d + b + 2) % 2) (d + b + 2) (c + 3) 0)
step_F_a2_d0_to_E
    (b c : ℕ) : ReachesPlus target (cfg_F 0 2 b c) (cfg_E ((b + 2) % 2) (b + 2) (c + 3) 0)
step_F_a2_d1_to_E
    (b c : ℕ) : ReachesPlus target (cfg_F 1 2 b c) (cfg_E 1 (b + 4) c 0)
step_F_a2_dge2_to_E
    (d b c : ℕ) : ReachesPlus target (cfg_F (d + 2) 2 b c) (cfg_E ((d + 1) % 2) (d + 1) (b + 4) c)
rule_F_a0_bsucc
    (d b c : ℕ) : ReachesPlus target (cfg_F d 0 (b + 1) c) (cfg_F (d + 1) (b + 1) c 0)
rule_F_a0_b0_csucc
    (d c : ℕ) : ReachesPlus target (cfg_F d 0 0 (c + 1)) (cfg_F (d + 1) 0 (c + 1) 0)
step_F_a0_b0_c0_to_E
    (d : ℕ) : ReachesPlus target (cfg_F d 0 0 0) (cfg_E ((d + 1) % 2) (d + 1) 3 0)
step_F_to_B2
    (d m b c : ℕ) : ReachesPlus target (cfg_F d (m + 2) b c) (Cfg.headRight B (append [0] (append [0] (append ([1] ^ (d + 1)) default))) (append ([1] ^ m) (append [0] (append ([1] ^ b) (append [0] (append ([1] ^ c) default))))))
rule_F_even_ge4
    (d k b c : ℕ) : ReachesPlus target (cfg_F d (2 * k + 4) b c) (cfg_F (d + 1) (2 * k) (b + 3) c)
sweep_F_odd_to_E
    (d k b c : ℕ) : ReachesPlus target (cfg_F d (2 * k + 5) b c) (Cfg.headLeft E (append ([1] ^ (d + 1)) default) (append [0] (append ([1] ^ (2 * k + 1)) (append [0] (append ([1] ^ (b + 3)) (append [0] (append ([1] ^ c) default)))))))
step_F_odd_c0_to_E
    (d k b : ℕ) : ReachesPlus target (cfg_F d (2 * k + 5) b 0) (cfg_E ((d + 1) % 2) (d + 1) (2 * k + 1) (b + 3))
halt_F_odd_d0
    (k b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_F 0 (2 * k + 5) b c) cfg' ∧ (step target cfg').isNone
step_F_odd_d1_to_E
    (k b c : ℕ) : ReachesPlus target (cfg_F 1 (2 * k + 5) b c) (cfg_E 1 (2 * k + 3) (b + 6) c)
step_E_q0_to_F
    (a b c : ℕ) : ReachesPlus target (cfg_E 0 a b c) (cfg_F 0 a b c)
step_E_q1_asucc_to_F
    (a b c : ℕ) : ReachesPlus target (cfg_E 1 (a + 1) b c) (cfg_F 1 (a + 1) b c)
step_E_q1_a0_bsucc_to_F
    (b c : ℕ) : ReachesPlus target (cfg_E 1 0 (b + 1) c) (cfg_F 2 (b + 1) c 0)
accel_E_q1_a0_b0_csucc
    (c : ℕ) : ReachesPlus target (cfg_E 1 0 0 (c + 1)) (cfg_E ((c + 2) % 2) (c + 2) 3 0)
halt_E_q1_a0_b0_c0
    ∃ cfg', ReachesPlus target (cfg_E 1 0 0 0) cfg' ∧ (step target cfg').isNone
enterF_d0_some
    {cfg : Cfg (Fin 2) (Fin 6)} {a b c : ℕ} {s' : State} (hreach : ReachesPlus target cfg (cfg_F 0 a b c)) (hnext : enterF_d0 a b c = some s') : ReachesPlus target cfg (encode s')
enterF_d1_some
    {cfg : Cfg (Fin 2) (Fin 6)} {a b c : ℕ} {s' : State} (hreach : ReachesPlus target cfg (cfg_F 1 a b c)) (hnext : enterF_d1 a b c = some s') : ReachesPlus target cfg (encode s')
enterF_c0_some
    {cfg : Cfg (Fin 2) (Fin 6)} {d a b : ℕ} {s' : State} (hreach : ReachesPlus target cfg (cfg_F d a b 0)) (hnext : enterF_c0 d a b = some s') : ReachesPlus target cfg (encode s')
stepsToClosed_of_E
    {cfg : Cfg (Fin 2) (Fin 6)} (q a b c : ℕ) (hq : ¬ (q ≥ 2)) (h : ReachesPlus target cfg (cfg_E q a b c)) : StepsToClosed target ps cfg
stepsToClosed_F_a2
    (d b c : ℕ) : StepsToClosed target ps (cfg_F d 2 b c)
stepsToClosed_F_c0_all
    (M : ℕ) : ∀ a b, 4 * a + 5 * b ≤ M → ∀ d, StepsToClosed target ps (cfg_F d a b 0)
stepsToClosed_F_c0
    (d a b : ℕ) : StepsToClosed target ps (cfg_F d a b 0)
stepsToClosed_F_even_all
    (K : ℕ) : ∀ k ≤ K, ∀ d b c, StepsToClosed target ps (cfg_F d (2 * k) b c)
stepsToClosed_F_d0
    (a b c : ℕ) : StepsToClosed target ps (cfg_F 0 a b c)
stepsToClosed_F_d1
    (a b c : ℕ) : StepsToClosed target ps (cfg_F 1 a b c)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `F> 1 0` | 1 | 1 of 1 cells wrong, 19,813 times | `halt_F_a1` |
| `0 0 E> 0 0 0 0 0` | 23 | 3 of 6 cells wrong, 6,784 times | `halt_E_q1_a0_b0_c0` |
| `0 0 1 F> 1 1 1 1 1 0` | 28 | 1 of 8 cells wrong, 33 times | `halt_F_odd_d0` |
| `0 0 1 F> 1 1 1 1 1 1 1 0` | 36 | 1 of 10 cells wrong, 31 times | `halt_F_odd_d0` |
| `0 0 1 F> 1 1 1 1 1 1 1 1 1 0` | 44 | 1 of 12 cells wrong, 30 times | `halt_F_odd_d0` |
| `0 0 1 F> 1 1 1 1 1 1 1 1 1 1 1 0` | 52 | 1 of 14 cells wrong, 29 times | `halt_F_odd_d0` |
| `0 0 1 F> 1 1 1 1 1 1 1 1 1 1 1 1 1 0` | 60 | 1 of 16 cells wrong, 28 times | `halt_F_odd_d0` |
| `0 0 1 F> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0` | 68 | 1 of 18 cells wrong, 27 times | `halt_F_odd_d0` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Epoch maps that halt when m runs out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1684](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1684): proved to halt together with `1LB1RE_1RB1RC_1LD0RE_---0LB_1LF1RA_1LF0LD`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m56](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m56)

## Wiki and community tracker

- Wiki: holdout simulated past 10^190000 steps without halting; rules by Polygon.
- Wiki pages that name it (export of 17 November 2026): [1RB1LE 1LB1LC 1RD0LE ---0RB 1RF1LA 0RA0RD](https://wiki.bbchallenge.org/wiki/1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Simulated to 10^190,000
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 127 macro steps (200 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^18,468 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^82,263 steps of the map without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
