# What others know about 1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_HHH0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_HHH0LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^86,544 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $r \in \lbrace 0, 1 \rbrace$, $b, c \ge 0$, and
> $d \in \lbrace 3, 6 \rbrace$:
>
> $$
> C_d(r, b, c) := 0^\infty \ 1^{r+1} \ \mathrm{C}{>} \ 00 \ 1^{b+4} \ (01)^c \ 1^d \ 011 \ 0^\infty.
> $$
>
> Starting from $C_3(0, 6, 0)$ (reached after 200 steps from the blank tape), writing $s = b + r$ and
> $k = \lfloor b / 2 \rfloor$, the intermediate map $T$ is:
>
> $$
> \begin{aligned}
> T(C_3(r, b, 0)) &= \begin{cases}
>   C_3(r, 0, k + 3) & \text{if } b \text{ is even}, \\
>   C_3(0, 12, k) & \text{if } b \text{ is odd and } r = 1, \\
>   \text{Halt} & \text{if } b \text{ is odd and } r = 0,
> \end{cases} \\
> T(C_3(r, b, 1)) &= \begin{cases}
>   C_6(r, 0, k + 3) & \text{if } b \text{ is odd}, \\
>   \text{Halt} & \text{if } b \text{ is even and } r = 0, \\
>   C_3(0, 9, 3) & \text{if } b = 0 \text{ and } r = 1, \\
>   C_6(0, 12, k - 1) & \text{if } b \ge 2 \text{ is even and } r = 1,
> \end{cases} \\
> T(C_3(r, b, c + 2)) &= C_3(s \bmod 2, 3\lfloor s / 2 \rfloor + 9, c), \\
> T(C_6(r, b, 0)) &= \begin{cases}
>   C_3(r, 0, k + 5) & \text{if } b \text{ is odd}, \\
>   C_3(0, 12, k + 1) & \text{if } b \text{ is even and } r = 1, \\
>   \text{Halt} & \text{if } b \text{ is even and } r = 0,
> \end{cases} \\
> T(C_6(r, b, 1)) &= C_3(s \bmod 2, 3\lfloor s / 2 \rfloor + 6, 3), \\
> T(C_6(r, b, c + 2)) &= C_6(s \bmod 2, 3\lfloor s / 2 \rfloor + 9, c).
> \end{aligned}
> $$
>
> Contracting the $\lfloor c / 2 \rfloor$-step Syracuse scan $(r, b) \mapsto (s \bmod 2,
> 3\lfloor s / 2 \rfloor + 9)$ via `syracuseScan` ($\Sigma(r, b, k)$) and resolving the terminal
> $c \bmod 2 \in \{0, 1\}$ step via `finishC3` ($F_3$) and `finishC6` ($F_6$) restricts the dynamics
> to a single `ℕ` counter $c$ on the $b \in \{0, 12\}$ Poincaré section (`HighLevelState`:
> `C3_0 r c`, `C3_12 c`, `C6_0 r c`, `C6_12 c`), starting from `highLevelStart = .C3_0 false 6`
> ($C_3(0, 0, 6)$, reached after 322 raw TM steps from the blank tape):
>
> $$
> \begin{aligned}
>   F_3(r, b, 0) &= \begin{cases}
>     C_{3,0}(r, \lfloor b/2 \rfloor + 3) & \text{if } b \text{ is even}, \\
>     C_{3,12}(\lfloor b/2 \rfloor) & \text{if } b \text{ is odd and } r = 1, \\
>     \text{Halt} & \text{if } b \text{ is odd and } r = 0,
>   \end{cases} \\
>   F_3(r, b, 1) &= \begin{cases}
>     C_{6,0}(r, \lfloor b/2 \rfloor + 3) & \text{if } b \text{ is odd}, \\
>     \text{Halt} & \text{if } b \text{ is even and } r = 0, \\
>     C_{6,0}(1, 13) & \text{if } b = 0 \text{ and } r = 1, \\
>     C_{6,12}(\lfloor b/2 \rfloor - 1) & \text{if } b \ge 2 \text{ is even and } r = 1,
>   \end{cases} \\
>   F_6(r, b, 0) &= \begin{cases}
>     C_{3,0}(r, \lfloor b/2 \rfloor + 5) & \text{if } b \text{ is odd}, \\
>     C_{3,12}(\lfloor b/2 \rfloor + 1) & \text{if } b \text{ is even and } r = 1, \\
>     \text{Halt} & \text{if } b \text{ is even and } r = 0,
>   \end{cases} \\
>   F_6(r, b, 1) &= F_3\bigl(s_1 \bmod 2,\ 3\lfloor s_1/2 \rfloor + 9,\ 1\bigr),
>     \quad s = b + r,\ s_1 = 3\lfloor s/2 \rfloor + 6 + (s \bmod 2).
> \end{aligned}
> $$

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 4 0 0 3)
shift_A_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight A l (append ([1] ^ k) (append [1] r)))
sweep_A_left
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight A l (append [0] (append ([1] ^ (k + 1)) r)))
shift_A_right_loop
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append [011] (append ([1] ^ k) r))) (Cfg.headRight A (append ([1] ^ k) l) (append [011] r))
sweep_A_right
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A l (append [0] (append ([1] ^ (k + 2)) r))) (Cfg.headRight A (append [1] (append [0] (append ([1] ^ (k + 1)) l))) r)
sweep_A_right_from_01
    (k : ℕ) (l₀ r : tape) : ReachesPlus target (Cfg.headRight A (append [1] (append [0] l₀)) (append [0] (append ([1] ^ (k + 2)) r))) (Cfg.headRight A (append [1] (append [0] (append ([1] ^ (k + 2)) (append [0] l₀)))) r)
shift_C_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([1] ^ (2 * k)) l) (append [1] r)) (Cfg.headRight C l (append [1] (append ([01] ^ k) r)))
sweep_C_00
    (m c : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ (c + 3)) (append [0] (append ([1] ^ m) default))) (append [00] r)) (Cfg.headRight C (append ([1] ^ (m + c + 1)) default) (append [00111] r))
rule_dec_a
    (a f g h : ℕ) : ReachesPlus target (cfg_C (a + 2) f g h) (cfg_C a (f + 3) g h)
step_C_a0_to_M
    (f g h : ℕ) : ReachesPlus target (cfg_C 0 f g h) (cfg_M 0 f g h)
step_C_a1_to_M
    (f g h : ℕ) : ReachesPlus target (cfg_C 1 f g h) (cfg_M 1 f g h)
step_M_g2
    (a f g h : ℕ) : ReachesPlus target (cfg_M a f (g + 2) h) (cfg_C (f + 4 + a) 3 g h)
step_M_g1_h6
    (a f : ℕ) : ReachesPlus target (cfg_M a f 1 6) (cfg_C (f + 4 + a) 0 3 3)
step_M_g0_h3
    (a f : ℕ) : ReachesPlus target (cfg_M a f 0 3) (cfg_L a (f + 1) 3)
step_M_g1_h3
    (a f : ℕ) : ReachesPlus target (cfg_M a f 1 3) (cfg_L a f 6)
step_L_odd
    (a k h : ℕ) : ReachesPlus target (cfg_L a (2 * k + 1) h) (cfg_C a 0 (k + 3) h)
step_L_even_a0_halt
    (k h : ℕ) : ∃ cfg', ReachesPlus target (cfg_L 0 (2 * k) h) cfg' ∧ (step target cfg').isNone
step_L_even_a1_zero
    ReachesPlus target (cfg_L 1 0 6) (cfg_C 6 0 3 3)
step_L_even_a1_succ
    (j h : ℕ) : ReachesPlus target (cfg_L 1 (2 * (j + 1)) h) (cfg_C 6 3 j h)
step_C_h3
    (a f g : ℕ) : ∃ cfg', ReachesPlus target (cfg_C a f g 3) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_C_h6
    (a f g : ℕ) : ∃ cfg', ReachesPlus target (cfg_C a f g 6) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 1 0 1 1 1 1 1 1 C> 1` | 20 | 1 of 12 cells wrong, 3 times | `step_L_even_a0_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 C> 1` | 22 | 1 of 14 cells wrong, once; always the cell 13 to the left | `step_L_even_a0_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 C> 1` | 24 | 1 of 16 cells wrong, once; always the cell 15 to the left | `step_L_even_a0_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 C> 1` | 26 | 1 of 18 cells wrong, once; always the cell 17 to the left | `step_L_even_a0_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 C> 1` | 28 | 1 of 20 cells wrong, once; always the cell 19 to the left | `step_L_even_a0_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 C> 1` | 30 | 1 of 22 cells wrong, once; always the cell 21 to the left | `step_L_even_a0_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 C> 1` | 32 | 1 of 24 cells wrong, 2 times | `step_L_even_a0_halt` |
| `00111011111111111111111111 C> 1` | 34 | 1 of 26 cells wrong, once; always the cell 25 to the left | `step_L_even_a0_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "A phase ends in the halting residue": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m63](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m63) (2 files name this machine)

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1LA 1LC0RE 1LF1LD 1RE0LC 1LB1RA ---0LA](https://wiki.bbchallenge.org/wiki/1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA).
- Tracker class: Bell-like, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 209,715,199 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^(2·10^100) steps (kernel).
- We have our own proved map: `lean/Reset.lean` (state (x, c, six), halts when a reset table at c ≤ 1).
