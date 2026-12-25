# What others know about 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LF_1RC1RF_0LD1RE_HHH1LC_0RB1RE_1LA0LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^9.5 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: None; trigger: EQ; shield: None; hazard: not re-measured in our dossiers.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`
> (`1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` (`suspect_99`, listed on
> [`User:RobinCodes/Next_Steps`](https://wiki.bbchallenge.org/wiki/User:RobinCodes/Next_Steps))).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(a, b, c, d) := 0^\infty\,1^d\,(10)^c\,1^b\,\mathrm{C}{>}\,110\,(10)^a\,1\,0^\infty$$
> at $C(0, 3, 0, 0)$ in 33 steps, and every $C(a, b, c, d)$ advances in `ReachesPlus` either to
> another $C(a', b', c', d')$ or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(a, b, c, d)    = 0^inf 1^d (10)^c 1^b C> 110 (10)^a 1 0^inf
> W(k, b, c, d)    = 0^inf 1^d (10)^c 1^b E> 11110 (10)^k 1 0^inf
> M(k, u, b, c, d) = 0^inf 1^d (10)^c 1^{b+1} (01)^u 10 E> 01110 (10)^k 1 0^inf
> S(a, b, c, d)    = 0^inf 1^d (10)^c 1^{b+1} 0 A> 111 (11)^a 0^inf
> R(a, b, c, d)    = 0^inf 1^d (10)^c 1^{b+1} 0 A> 1111 (11)^a 0^inf
>
> C(a, 0, 0, d+1)    = C(a, d+1, 0, 0)
> C(0, 0, c, d)     -> C(0, 3, c, d)              if c >= 1 or d = 0
> C(1, 0, c, d)     -> S(0, 1, c, d)              if c >= 1 or d = 0
> C(k+2, 0, c, d)   -> W(k, 2, c, d)              if c >= 1 or d = 0
> C(0, 1, c, 0)     -> Halt
> C(0, 1, c, d+1)   -> C(c+2, d, 0, 0)
> C(0, b+2, c, d)   -> C(2, b, c, d)
> C(1, b+1, c, d)   -> S(0, b+2, c, d)
> C(k+2, b+1, c, d) -> M(k, 0, b, c, d)
>
> W(0, b, c, d)     -> C(2, b, c, d)
> W(1, b, c, d)     -> S(0, b+3, c, d)
> W(k+2, b, c, d)   -> M(k, 0, b+1, c, d)
>
> M(0, u, b, c, d)         -> S(u+2, b, c, d)
> M(1, u, 0, c, 0)         -> C(0, 0, u+c+5, 1)
> M(2, u, 0, c, 0)         -> C(0, 3, u+c+5, 1)
> M(3, u, 0, c, 0)         -> C(0, 4, u+c+5, 1)
> M(k+4, u, 0, c, 0)       -> W(k, 2, u+c+5, 1)
> M(k+1, u, 0, c, 1)       -> W(k, 2(u+c)+6, 0, 0)
> M(k+1, u, 0, c, d+2)     -> M(k, u+c+2, d, 0, 0)
> M(k+1, u, 1, 0, 0)       -> W(k, 2u+6, 0, 0)
> M(k+1, u, 1, 0, d+1)     -> M(k, u+2, d, 0, 0)
> M(k+1, u, 1, c+1, d)     -> W(k, 2u+6, c+1, d)
> M(k+1, u, b+2, c, d)     -> M(k, u+2, b, c, d)
>
> S(a, 0, c, 0)     -> C(a+c+2, 0, 0, 0)
> S(a, 0, c, 1)     -> C(0, 2(a+c)+4, 0, 0)
> S(a, 0, c, d+2)   -> R(a+c+1, d, 0, 0)
> S(a, 1, 0, 0)     -> C(0, 2a+4, 0, 0)
> S(a, 1, 0, d+1)   -> R(a+1, d, 0, 0)
> S(a, 1, c+1, d)   -> C(0, 2a+4, c+1, d)
> S(a, b+2, c, d)   -> R(a+1, b, c, d)
>
> R(a, 0, c, 0)     -> C(0, 2(a+c)+7, 0, 0)
> R(a, 0, c, 1)     -> C(0, 2(a+c)+5, 0, 0)
> R(a, 0, c, 2)     -> Halt
> R(a, 0, c, d+3)   -> C(a+c+3, d, 0, 0)
> R(a, 1, 0, 0)     -> C(0, 2a+5, 0, 0)
> R(a, 1, 0, 1)     -> Halt
> R(a, 1, 0, d+2)   -> C(a+3, d, 0, 0)
> R(a, 1, c+1, d)   -> C(0, 2a+5, c+1, d)
> R(a, 2, c, 0)     -> Halt
> R(a, 2, c, d+1)   -> C(a+c+3, d, 0, 0)
> R(a, b+3, c, d)   -> C(a+3, b, c, d)
>
> Start: C(0, 3, 0, 0), reached after 33 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Along the trajectory from $C(0, 3, 0, 0)$, every canonical return configuration has either
> $c = d = 0$ or $d = 1$. Eliminating the transient families $W$, $M$, $S$, and $R$ (via `evalCPos`,
> `evalW`, the recursive loop `evalM` decreasing in $k$, `evalS`, and `evalR`) yields a high-level
> Collatz-like acceleration `highLevelNext` on the two canonical families
> $$C_0(a, b) := C(a, b, 0, 0), \qquad C_1(a, b, c) := C(a, b, c, 1),$$
> starting from $C_0(0, 3)$:
>
> $$
> \begin{aligned}
>   T(C_0(a, b)) &= \begin{cases}
>     C_+(2, 1, 0, 0) & \text{if } a = 0 \text{ and } b = 0, \\
>     \text{Halt} & \text{if } a = 0 \text{ and } b = 1, \\
>     C_+(2, b - 2, 0, 0) & \text{if } a = 0 \text{ and } b \ge 2, \\
>     C_+(a, b, 0, 0) & \text{if } a \ge 1,
>   \end{cases} \\
>   T(C_1(a, b, c)) &= \begin{cases}
>     \text{Halt} & \text{if } a = 0,\ b = 0,\text{ and } c = 0, \\
>     C_+(2, 1, c, 1) & \text{if } a = 0,\ b = 0,\text{ and } c \ge 1, \\
>     C_0(c + 2, 0) & \text{if } a = 0 \text{ and } b = 1, \\
>     C_+(2, b - 2, c, 1) & \text{if } a = 0 \text{ and } b \ge 2, \\
>     C_+(a, b, c, 1) & \text{if } a \ge 1,
>   \end{cases}
> \end{aligned}
> $$
>
> where for $d \in \{0, 1\}$ (with $c = 0$ whenever $d = 0$), the helpers $C_+$ (`evalCPos`), $W$
> (`evalW`), $M$ (`evalM`, recursive on $k$), $S$ (`evalS`), and $R$ (`evalR`) are defined by:
>
> $$
> \begin{aligned}
>   C_+(a, b, c, d) &= \begin{cases}
>     S(0, 2, 0, 0) & \text{if } b = 0,\ d = 1,\ c = 0,\text{ and } a = 1, \\
>     M(a - 2, 0, 0, 0, 0) & \text{if } b = 0,\ d = 1,\ c = 0,\text{ and } a \ge 2, \\
>     S(0, 1, c, d) & \text{if } b = 0,\ (d = 0 \text{ or } c \ge 1),\text{ and } a = 1, \\
>     W(a - 2, 2, c, d) & \text{if } b = 0,\ (d = 0 \text{ or } c \ge 1),\text{ and } a \ge 2, \\
>     S(0, b + 1, c, d) & \text{if } b \ge 1 \text{ and } a = 1, \\
>     M(a - 2, 0, b - 1, c, d) & \text{if } b \ge 1 \text{ and } a \ge 2,
>   \end{cases} \\
>   W(k, b, c, d) &= \begin{cases}
>     C_0(2, b) & \text{if } k = 0 \text{ and } d = 0, \\
>     C_1(2, b, c) & \text{if } k = 0 \text{ and } d = 1, \\
>     S(0, b + 3, c, d) & \text{if } k = 1, \\
>     M(k - 2, 0, b + 1, c, d) & \text{if } k \ge 2,
>   \end{cases} \\
>   M(k, u, b, c, d) &= \begin{cases}
>     S(u + 2, b, c, d) & \text{if } k = 0, \\
>     C_1(0, 0, u + 5) & \text{if } k = 1,\ b = 0,\text{ and } d = 0, \\
>     C_1(0, 3, u + 5) & \text{if } k = 2,\ b = 0,\text{ and } d = 0, \\
>     C_1(0, 4, u + 5) & \text{if } k = 3,\ b = 0,\text{ and } d = 0, \\
>     C_1(2, 2, u + 5) & \text{if } k = 4,\ b = 0,\text{ and } d = 0, \\
>     S(0, 5, u + 5, 1) & \text{if } k = 5,\ b = 0,\text{ and } d = 0, \\
>     M(k - 6, 0, 3, u + 5, 1) & \text{if } k \ge 6,\ b = 0,\text{ and } d = 0, \\
>     W(k - 1, 2(u + c) + 6, 0, 0) & \text{if } k \ge 1,\ b = 0,\text{ and } d = 1, \\
>     W(k - 1, 2u + 6, 0, 0) & \text{if } k \ge 1,\ b = 1,\text{ and } d = 0, \\
>     M(k - 1, u + 2, 0, 0, 0) & \text{if } k \ge 1,\ b = 1,\ d = 1,\text{ and } c = 0, \\
>     W(k - 1, 2u + 6, c, 1) & \text{if } k \ge 1,\ b = 1,\ d = 1,\text{ and } c \ge 1, \\
>     M(k - 1, u + 2, b - 2, c, d) & \text{if } k \ge 1 \text{ and } b \ge 2,
>   \end{cases} \\
>   S(a, b, c, d) &= \begin{cases}
>     C_0(a + 2, 0) & \text{if } b = 0 \text{ and } d = 0, \\
>     C_0(0, 2(a + c) + 4) & \text{if } b = 0 \text{ and } d = 1, \\
>     C_0(0, 2a + 4) & \text{if } b = 1 \text{ and } d = 0, \\
>     R(a + 1, 0, 0, 0) & \text{if } b = 1,\ d = 1,\text{ and } c = 0, \\
>     C_1(0, 2a + 4, c) & \text{if } b = 1,\ d = 1,\text{ and } c \ge 1, \\
>     R(a + 1, b - 2, c, d) & \text{if } b \ge 2,
>   \end{cases} \\
>   R(a, b, c, d) &= \begin{cases}
>     C_0(0, 2a + 7) & \text{if } b = 0 \text{ and } d = 0, \\
>     C_0(0, 2(a + c) + 5) & \text{if } b = 0 \text{ and } d = 1, \\
>     C_0(0, 2a + 5) & \text{if } b = 1 \text{ and } d = 0, \\
>     \text{Halt} & \text{if } (b = 1,\ d = 1,\ c = 0) \text{ or } (b = 2,\ d = 0), \\
>     C_1(0, 2a + 5, c) & \text{if } b = 1,\ d = 1,\text{ and } c \ge 1, \\
>     C_0(a + c + 3, 0) & \text{if } b = 2 \text{ and } d = 1, \\
>     C_0(a + 3, b - 3) & \text{if } b \ge 3 \text{ and } d = 0, \\
>     C_1(a + 3, b - 3, c) & \text{if } b \ge 3 \text{ and } d = 1.
>   \end{cases}
> \end{aligned}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential, shield see family.
>
> *Verdict (heuristic; community analysis, see the wiki page):* wiki rediscovery (RobinCodes *Next
> Steps* list).
>
> *Hazard:* not re-measured in our dossiers
>
> *Simulated horizon:* —
>
> *Why it is hard:* 1st-order collapse of a false stack (unreachable non-zero second stack)
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 25 longer or further statements are only in the file.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 0 3 0 0)
reach_21
    (a : ℕ) : ∀ b c d, ReachesPlus target (cfg_21 a b c d) (cfg_C 0 (b + 2 * a + 1) c d)
shift_51_step
    (u : ℕ) : ∀ a b c d, ReachesStar target (cfg_51 a u b c d) (cfg_51 (a + u) 0 b c d)
step_51_succ
    (a b c d : ℕ) : ReachesPlus target (cfg_51 a 0 (b + 1) c d) (cfg_C (a + 2) b c d)
step_51_halt
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_51 a 0 0 0 0) cfg' ∧ (step target cfg').isNone
reach_51_succ
    (a u b c d : ℕ) : ReachesPlus target (cfg_51 a u (b + 1) c d) (cfg_C (a + u + 2) b c d)
reach_51_b0_succ
    (a u c d : ℕ) : ReachesPlus target (cfg_51 a u 0 c (d + 1)) (cfg_C (a + u + c + 2) d 0 0)
reach_51_b0_halt
    (a u c : ℕ) : ∃ cfg', ReachesPlus target (cfg_51 a u 0 c 0) cfg' ∧ (step target cfg').isNone
shift_31
    (a : ℕ) : ∀ u b c d, ReachesPlus target (cfg_31 a u b c d) (cfg_51 0 (u + a) b c d)
reach_31_succ
    (a u b c d : ℕ) : ReachesPlus target (cfg_31 a u (b + 1) c d) (cfg_C (u + a + 2) b c d)
reach_31_b0_succ
    (a u c d : ℕ) : ReachesPlus target (cfg_31 a u 0 c (d + 1)) (cfg_C (u + a + c + 2) d 0 0)
reach_31_b0_halt
    (a u c : ℕ) : ∃ cfg', ReachesPlus target (cfg_31 a u 0 c 0) cfg' ∧ (step target cfg').isNone
shift_8_step
    (u : ℕ) : ∀ a b c d, ReachesStar target (cfg_8 a u b c d) (cfg_8 (a + u) 0 b c d)
shift_99
    (a : ℕ) : ∀ u b c d, ReachesPlus target (cfg_99 a u b c d) (cfg_8 (u + a + 1) 0 b c d)
step_8_ge2
    (a b c d : ℕ) : ReachesPlus target (cfg_8 a 0 (b + 2) c d) (cfg_31 (a + 1) 0 b c d)
reach_8_ge3
    (a b c d : ℕ) : ReachesPlus target (cfg_8 a 0 (b + 3) c d) (cfg_C (a + 3) b c d)
reach_8_b2_succ
    (a c d : ℕ) : ReachesPlus target (cfg_8 a 0 2 c (d + 1)) (cfg_C (a + c + 3) d 0 0)
reach_8_b2_halt
    (a c : ℕ) : ∃ cfg', ReachesPlus target (cfg_8 a 0 2 c 0) cfg' ∧ (step target cfg').isNone
reach_8_b1_c_succ
    (a c d : ℕ) : ReachesPlus target (cfg_8 a 0 1 (c + 1) d) (cfg_C 0 (2 * a + 5) (c + 1) d)
reach_8_b1_c0_d0
    (a : ℕ) : ReachesPlus target (cfg_8 a 0 1 0 0) (cfg_C 0 (2 * a + 5) 0 0)
reach_8_b1_c0_halt
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_8 a 0 1 0 1) cfg' ∧ (step target cfg').isNone
reach_8_b1_c0_ge2
    (a d : ℕ) : ReachesPlus target (cfg_8 a 0 1 0 (d + 2)) (cfg_C (a + 3) d 0 0)
reach_8_b0_d0
    (a c : ℕ) : ReachesPlus target (cfg_8 a 0 0 c 0) (cfg_C 0 (2 * (a + c) + 7) 0 0)
reach_8_b0_d1
    (a c : ℕ) : ReachesPlus target (cfg_8 a 0 0 c 1) (cfg_C 0 (2 * (a + c) + 5) 0 0)
reach_8_b0_d2_halt
    (a c : ℕ) : ∃ cfg', ReachesPlus target (cfg_8 a 0 0 c 2) cfg' ∧ (step target cfg').isNone
reach_8_b0_ge3
    (a c d : ℕ) : ReachesPlus target (cfg_8 a 0 0 c (d + 3)) (cfg_C (a + c + 3) d 0 0)
shift_57_step
    (u : ℕ) : ∀ a b c d, ReachesStar target (cfg_57 a u b c d) (cfg_57 (a + u) 0 b c d)
reach_57_ge2
    (a b c d : ℕ) : ReachesPlus target (cfg_57 a 0 (b + 2) c d) (cfg_8 (a + 1) 0 b c d)
reach_57_b1_c_succ
    (a c d : ℕ) : ReachesPlus target (cfg_57 a 0 1 (c + 1) d) (cfg_C 0 (2 * a + 4) (c + 1) d)
reach_57_b1_c0_d0
    (a : ℕ) : ReachesPlus target (cfg_57 a 0 1 0 0) (cfg_C 0 (2 * a + 4) 0 0)
reach_57_b1_c0_succ
    (a d : ℕ) : ReachesPlus target (cfg_57 a 0 1 0 (d + 1)) (cfg_8 (a + 1) 0 d 0 0)
reach_57_b0_d0
    (a c : ℕ) : ReachesPlus target (cfg_57 a 0 0 c 0) (cfg_C (a + c + 2) 0 0 0)
reach_57_b0_d1
    (a c : ℕ) : ReachesPlus target (cfg_57 a 0 0 c 1) (cfg_C 0 (2 * (a + c) + 4) 0 0)
reach_57_b0_ge2
    (a c d : ℕ) : ReachesPlus target (cfg_57 a 0 0 c (d + 2)) (cfg_8 (a + c + 1) 0 d 0 0)
shift_89_step
    (a : ℕ) : ∀ k b c d, ReachesStar target (cfg_89 a k b c d) (cfg_89 0 k (b + 2 * a) c d)
reach_89_k0
    (b c d : ℕ) : ReachesPlus target (cfg_89 0 0 b c d) (cfg_C 2 b c d)
reach_89_k1
    (b c d : ℕ) : ReachesPlus target (cfg_89 0 1 b c d) (cfg_57 0 0 (b + 3) c d)
reach_89_ge2
    (k b c d : ℕ) : ReachesPlus target (cfg_89 0 (k + 2) b c d) (cfg_101 0 k 0 (b + 1) c d)
shift_65_sweep_step
    (a : ℕ) : ∀ k u, ReachesStar target (cfg_65_sweep a k u) (cfg_65_sweep 0 k (u + a))
reach_65_sweep_k0
    (u : ℕ) : ReachesPlus target (cfg_65_sweep 0 0 u) (cfg_C 0 0 (u + 4) 1)
reach_65_sweep_k1
    (u : ℕ) : ReachesPlus target (cfg_65_sweep 0 1 u) (cfg_C 0 3 (u + 4) 1)
reach_65_sweep_k2
    (u : ℕ) : ReachesPlus target (cfg_65_sweep 0 2 u) (cfg_C 0 4 (u + 4) 1)
reach_65_sweep_ge3
    (k u : ℕ) : ReachesPlus target (cfg_65_sweep 0 (k + 3) u) (cfg_89 0 k 2 (u + 4) 1)
shift_101_step
    (a : ℕ) : ∀ k u b c d, ReachesStar target (cfg_101 a k u b c d) (cfg_101 0 k (u + a) b c d)
shift_65_step
    (u : ℕ) : ∀ a k b c d, ReachesStar target (cfg_65 a k u b c d) (cfg_65 (a + u) k 0 b c d)
reach_101_k0
    (u b c d : ℕ) : ReachesPlus target (cfg_101 0 0 u b c d) (cfg_57 (u + 2) 0 b c d)
step_101_to_65
    (k u b c d : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u b c d) (cfg_65 (u + 1) k 0 b c d)
step_65_ge2
    (a k b c d : ℕ) : ReachesPlus target (cfg_65 a k 0 (b + 2) c d) (cfg_101 0 k (a + 1) b c d)
step_65_b1_c_succ
    (a k c d : ℕ) : ReachesPlus target (cfg_65 a k 0 1 (c + 1) d) (cfg_89 0 k (2 * a + 4) (c + 1) d)
step_65_b1_c0_d0
    (a k : ℕ) : ReachesPlus target (cfg_65 a k 0 1 0 0) (cfg_89 0 k (2 * a + 4) 0 0)
step_65_b0_d0_to_sweep
    (a k c : ℕ) : ReachesPlus target (cfg_65 a k 0 0 c 0) (cfg_65_sweep 0 k (a + c))
reach_101_succ_ge2
    (k u b c d : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u (b + 2) c d) (cfg_101 0 k (u + 2) b c d)
reach_101_succ_b1_c_succ
    (k u c d : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u 1 (c + 1) d) (cfg_89 0 k (2 * u + 6) (c + 1) d)
reach_101_succ_b1_c0_d0
    (k u : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u 1 0 0) (cfg_89 0 k (2 * u + 6) 0 0)
reach_101_succ_b1_c0_succ
    (k u d : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u 1 0 (d + 1)) (cfg_101 0 k (u + 2) d 0 0)
reach_101_succ_b0_ge2
    (k u c d : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u 0 c (d + 2)) (cfg_101 0 k (u + c + 2) d 0 0)
reach_101_succ_b0_d1
    (k u c : ℕ) : ReachesPlus target (cfg_101 0 (k + 1) u 0 c 1) (cfg_89 0 k (2 * (u + c) + 6) 0 0)
reach_101_succ_b0_d0_k0
    (u c : ℕ) : ReachesPlus target (cfg_101 0 1 u 0 c 0) (cfg_C 0 0 (u + c + 5) 1)
reach_101_succ_b0_d0_k1
    (u c : ℕ) : ReachesPlus target (cfg_101 0 2 u 0 c 0) (cfg_C 0 3 (u + c + 5) 1)
reach_101_succ_b0_d0_k2
    (u c : ℕ) : ReachesPlus target (cfg_101 0 3 u 0 c 0) (cfg_C 0 4 (u + c + 5) 1)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 0 D> 1` | 4 | 1 of 4 cells wrong, 229,531 times | `step_51_halt`, `reach_51_b0_halt` |
| `0 0 1 0 1 0 D> 1` | 6 | 1 of 6 cells wrong, 228,561 times | `reach_51_b0_halt` |
| `0 0 1 0 1 0 1 0 D> 1` | 8 | 1 of 8 cells wrong, 227,592 times | `reach_51_b0_halt` |
| `0 0 1 C> 1 1 0 1 0 0 0` | 29 | 1 of 9 cells wrong, 3 times | `reach_C_a0_b1_halt` |
| `0 0 1 0 1 E> 0 1 1 0 0` | 15 | 1 of 9 cells wrong, 949 times | `reach_31_b0_halt` |
| `0 0 1 0 1 0 1 0 1 0 D> 1` | 10 | 1 of 10 cells wrong, 226,644 times | `reach_51_b0_halt` |
| `0 0 1 1 1 0 A> 1 1 1 1 0 0` | 30 | 1 of 11 cells wrong, once; always the cell 1 to the left | `reach_8_b2_halt`, `reach_8_b1_c0_halt` and others |
| `0 0 1 0 1 C> 1 1 0 1 0 0 0` | 31 | 1 of 11 cells wrong, once; always the cell 2 to the left | `reach_C_a0_b1_halt` |

609 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A halting odd pool without a bracket": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m16](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m16) (5 files name this machine)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m19](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m19)

## Wiki and community tracker

- Tracker class: Cubic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 98,303 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23.1 steps (trusted).
- We have our own proved map: `lean/Map.lean` (state vis(c, a, b) | rs(n), halts when vis(none, 1, b)).
