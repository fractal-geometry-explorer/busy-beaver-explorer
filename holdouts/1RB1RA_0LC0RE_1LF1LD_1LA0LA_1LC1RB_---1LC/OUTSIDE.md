# What others know about 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_HHH1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_HHH1LC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^9.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> We define the configuration for $a, k, d, c \ge 0$:
>
> $$
> C(a, k, d, c) := 0^\infty \ (10)^a \ (11)^k \ \mathrm{C}{>} \ (11)^d \ (10)^c \ 1111 \ 0^\infty.
> $$
>
> Starting from $C(0, 0, 0, 1)$ (reached after 27 steps from the blank tape), the machine visits only
> configurations in which $k$ and $d$ are not both nonzero. Writing
> $D(a, d, c) := C(a, 0, d, c)$ and $K(a, k, c) := C(a, k + 1, 0, c)$, the intermediate map $T$ is:
>
> $$
> \begin{aligned}
> T(K(a, k, c)) &= \begin{cases}
>   K(a, k - c, 2c + 1) & \text{if } c \le k, \\
>   D(a, 2k + 2, c - k - 1) & \text{if } c > k,
> \end{cases} \\
> T(D(a, d, c)) &= \begin{cases}
>   K(a - 1, d + 1, 0) & \text{if } a \ge 1,\ c = 0, \\
>   K(a - 1, d + 2 - c, 2c - 1) & \text{if } a \ge 1,\ 1 \le c \le d + 2, \\
>   D(a - 1, 2d + 4, c - d - 3) & \text{if } a \ge 1,\ c \ge d + 3, \\
>   D(d + 1, 0, c) & \text{if } a = 0,\ c \ge 1, \\
>   \text{Halt} & \text{if } a = 0,\ c = 0.
> \end{cases}
> \end{aligned}
> $$
>
> Contracting the terminating $K(a, k, c)$ loop via `evalK` (which preserves $a$ and returns the
> resulting $(d', c')$ of $D(a, d', c')$) and iterating the strictly decreasing $a$-drain via
> `drainD` until $a = 0$ restricts the dynamics (`HighLevelState`, `highLevelNext`) to the
> two-counter Poincaré section $D(a, c) := C(a, 0, 0, c)$, starting at `highLevelStart = .D 0 1` with
> `highLevelNext (.D a c) = drainD a 0 c`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_A
    (init []) [target]⊢* (cfg_A 0 0 0 1)
shift_A_11
    (k : Nat) (l r : tape) : (l {{A}}> ([11]^k +> r)) [target]⊢* ((l <+ [11]^k) {{A}}> r)
shift_B_11
    (k : Nat) (l r : tape) : (l {{B}}> ([11]^k +> r)) [target]⊢* ((l <+ [10]^k) {{B}}> r)
shift_E_11
    (k : Nat) (l r : tape) : (l {{E}}> ([11]^k +> r)) [target]⊢* ((l <+ [01]^k) {{E}}> r)
shift_C_left_01
    (k : Nat) (l r : tape) : ((l <+ [10]^k) {{C}}> (0 >> r)) [target]⊢* (l {{C}}> (0 >> ([11]^k +> r)))
shift_C_left_10
    (k : Nat) (l r : tape) : ((l <+ [10]^k) {{C}}> (1 >> r)) [target]⊢* (l {{C}}> ([10]^k +> (1 >> r)))
step_C_11_to_B
    (d : Nat) (l r : tape) : ((l <+ [11]) {{C}}> ([11]^d +> (1 >> r))) [target]⊢⁺ ((l <+ [11]) {{B}}> ([11]^d +> (1 >> r)))
step_C_default_to_E
    (d : Nat) (r : tape) : (default {{C}}> ([11]^d +> (1 >> r))) [target]⊢⁺ ((default <+ [01]) {{E}}> ([11]^d +> (1 >> r)))
step_C_01_to_A
    (d : Nat) (l r : tape) : ((l <+ [01]) {{C}}> ([11]^d +> (1 >> r))) [target]⊢⁺ (l {{A}}> ([11]^d +> ([11] +> (1 >> r))))
rule_1
    (a k d c : Nat) : (cfg_A a (k + 1) d (c + 1)) [target]⊢⁺ (cfg_A a k (d + 2) c)
rule_2
    (a k d : Nat) : (cfg_A a (k + 1) d 0) [target]⊢⁺ (cfg_A a (k + 1) 0 (d + 1))
rule_3
    (d : Nat) : ∃ cfg', ((cfg_A 0 0 d 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rule_4
    (d c : Nat) : (cfg_A 0 0 d (c + 1)) [target]⊢⁺ (cfg_A (d + 1) 0 0 (c + 1))
rule_5
    (a d : Nat) : (cfg_A (a + 1) 0 d 0) [target]⊢⁺ (cfg_A a (d + 2) 0 0)
rule_6
    (a d : Nat) : (cfg_A (a + 1) 0 d 1) [target]⊢⁺ (cfg_A a (d + 2) 0 1)
rule_7
    (a d c : Nat) : (cfg_A (a + 1) 0 d (c + 2)) [target]⊢⁺ (cfg_A a (d + 1) 2 c)
step_A_all
    (a k d c : Nat) : ∃ cfg', ((cfg_A a k d c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 0 C> 1 1 1 1 0` | 16 | 1 of 8 cells wrong, 12 times | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 0` | 20 | 1 of 10 cells wrong, 11 times | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 1 1 0` | 24 | 1 of 12 cells wrong, 10 times; always the cell 8 to the right | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 1 1 1 1 0` | 28 | 1 of 14 cells wrong, 9 times; always the cell 10 to the right | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 1 1 1 1 1 1 0` | 32 | 1 of 16 cells wrong, 9 times; always the cell 12 to the right | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0` | 36 | 1 of 18 cells wrong, 9 times; always the cell 14 to the right | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0` | 40 | 1 of 20 cells wrong, 10 times | `rule_3` |
| `0 0 0 0 C> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0` | 44 | 1 of 22 cells wrong, 8 times; always the cell 18 to the right | `rule_3` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "A reset with 2u = v": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^22.3 steps (trusted).
- We have our own proved map: `lean/Doubling.lean` (state (c, u, v), halts when c = 0 and 2u = v).
