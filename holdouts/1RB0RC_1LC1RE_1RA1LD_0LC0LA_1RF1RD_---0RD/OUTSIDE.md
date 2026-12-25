# What others know about 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_HHH0RD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^11.5 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: partial; hazard: $P(\text{halt}) \lesssim 10^{-5}$ per era.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $p \in \lbrace 0, 1 \rbrace$ and $k, c \ge 0$:
>
> $$
> S(p, k, c) := 0^\infty \ (1110)^p \ 1^k \ \mathrm{D}{>} \ 11 \ 1^c \ 0^\infty.
> $$
>
> Starting from $S(0, 2, 0)$ (reached after 10 steps from the blank tape), the machine follows the
> map $T$, writing $k = 3q + r$ with $r \in \lbrace 0, 1, 2 \rbrace$ and $d = c - q$:
>
> - If $c < q$: $T(S(p, k, c)) = S(p, k - 3c - 2, 4c + 5)$.
> - If $c \ge q$ and $r = 0$:
>   $$
>   T(S(p, 3q, c)) = \begin{cases}
>     S(0, 2, 3) & \text{if } p = 0,\ q = 0,\text{ and } c = 0, \\
>     S(0, 4, c - 1) & \text{if } p = 0,\ q = 0,\text{ and } c \ge 1, \\
>     S(1, 4q, 1) & \text{if } p = 0,\ q \ge 1,\text{ and } d = 0, \\
>     S(1, 4q - 1, d) & \text{if } p = 0,\ q \ge 1,\text{ and } d \ge 1, \\
>     S(0, 2, c + 2) & \text{if } p = 1 \text{ and } q = 0, \\
>     S(0, 4, 4q + 5) & \text{if } p = 1,\ q \ge 1,\text{ and } d = 0, \\
>     S(0, 1, 4q + 9) & \text{if } p = 1,\ q \ge 1,\text{ and } d = 1, \\
>     S(1, 4q + 8, 1) & \text{if } p = 1,\ q \ge 1,\text{ and } d = 2, \\
>     S(1, 4q + 7, d - 2) & \text{if } p = 1,\ q \ge 1,\text{ and } d \ge 3.
>   \end{cases}
>   $$
> - If $c \ge q$ and $r = 1$:
>   $$
>   T(S(p, 3q + 1, c)) = \begin{cases}
>     S(0, 0, 4q + 3) & \text{if } p = 0 \text{ and } d = 0, \\
>     S(0, 8, 4q + 1) & \text{if } p = 1 \text{ and } d = 0, \\
>     S(0, 4q + 3p + 4, 1) & \text{if } d = 1, \\
>     S(0, 4q + 3p + 3, d - 1) & \text{if } d \ge 2.
>   \end{cases}
>   $$
> - If $c \ge q$ and $r = 2$:
>   $$
>   T(S(p, 3q + 2, c)) = \begin{cases}
>     S(p, 0, 4q + 5) & \text{if } d = 0, \\
>     S(0, 0, 4q + 9) & \text{if } p = 1 \text{ and } d = 1, \\
>     \text{Halt} & \text{if } d = p + 1, \\
>     S(0, 4q + 4p + 6, 0) & \text{if } d = p + 2, \\
>     S(0, 4q + 4p + 6, 3) & \text{if } d = p + 3, \\
>     S(0, 4q + 4p + 8, d - p - 4) & \text{if } d \ge p + 4.
>   \end{cases}
>   $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential ($4^n$ inner cascades, $(4/3)^k$
> sweeps), shield partial (odd-$a$ invariant kills 2 of 4 halting rules and 12 of 34 rules).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \lesssim 10^{-5}$ per era
>
> *Simulated horizon:* exact rule simulation
>
> *Why it is hard:* remaining halts `rule_4/12_halt` need $c_{\text{rem}}=1$: a $(4/3)^k$ Mahler-type
> residue problem
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_D
    (init []) [target]⊢⁺ (cfg_D 1 1)
init_reaches_S
    (init []) [target]⊢* (cfg_A default 2 0 0)
shift_C_right
    (k : Nat) (l r : tape) : (l {{C}}> ([01] ^ k +> r)) [target]⊢* ((l <+ [01] ^ k) {{C}}> r)
shift_DC_left
    (k : Nat) (l r : tape) : ((l <+ [10] ^ k) {{D}}> ([0] +> r)) [target]⊢* (l {{D}}> ([0] +> ([10] ^ k +> r)))
shift_C_left_10
    (k : Nat) (l r : tape) : ((l <+ [10] ^ k) {{C}}> ([1] +> r)) [target]⊢* (l {{C}}> ([1] +> ([11] ^ k +> r)))
shift_E_0101
    (m : Nat) (l r : tape) : (l {{E}}> ([0101] ^ m +> r)) [target]⊢* ((l <+ [1111] ^ m) {{E}}> r)
step_C001_even_to_E
    (l : tape) (m : Nat) (r : tape) : (l {{C}}> ([001] +> ([01] ^ (2 * m) +> r))) [target]⊢⁺ ((l <+ [1] ^ (4 * m + 3)) {{E}}> r)
step_C001_even_b0_halt
    (l : tape) (m : Nat) : ∃ cfg', ((cfg_C001 l (2 * m) 0) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
step_C001_even_b1
    (l : tape) (m : Nat) : (cfg_C001 l (2 * m) 1) [target]⊢⁺ (cfg_A l (4 * m + 2) 0 0)
step_C001_even_b2
    (l : tape) (m : Nat) : (cfg_C001 l (2 * m) 2) [target]⊢⁺ (cfg_A l (4 * m + 2) 0 3)
step_C001_even_b3
    (l : tape) (m c : Nat) : (cfg_C001 l (2 * m) (c + 3)) [target]⊢⁺ (cfg_A l (4 * m + 4) 0 c)
step_C001_odd_b0
    (l : tape) (m : Nat) : (cfg_C001 l (2 * m + 1) 0) [target]⊢⁺ (cfg_A l (4 * m + 4) 0 1)
step_C001_odd_b1
    (l : tape) (m c : Nat) : (cfg_C001 l (2 * m + 1) (c + 1)) [target]⊢⁺ (cfg_A l (4 * m + 3) 0 (c + 1))
step_C001_all
    (l : tape) (hl : ∀ k j c, IsInPatternSet ps (cfg_A l k j c)) (a b : Nat) : ∃ cfg', ((cfg_C001 l a b) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_D_succ_to_cfg_C001
    (a b : Nat) : (cfg_D (a + 1) b) [target]⊢⁺ (cfg_C001 default a b)
step_S_def_k0_jsucc_to_cfg_C001
    (j c : Nat) : (cfg_A default 0 (j + 1) c) [target]⊢⁺ (cfg_C001 l_hat j c)
step_S_hat_k0_jsucc
    (j c : Nat) : (cfg_A l_hat 0 (j + 1) c) [target]⊢⁺ (cfg_A default 6 (j + 1) c)
step_S_hat_k1_c0
    (j : Nat) : (cfg_A l_hat 1 j 0) [target]⊢⁺ (cfg_A default 1 1 (2 * j + 5))
step_S_hat_k1_csucc_to_cfg_C001
    (j c : Nat) : (cfg_A l_hat 1 j (c + 1)) [target]⊢⁺ (cfg_C001 (default <+ [1] ^ 3) (j + 1) c)
step_SL_stride3
    (l : tape) (k j c : Nat) : (cfg_A l (k + 3) j (c + 1)) [target]⊢⁺ (cfg_A l k (j + 2) c)
step_SL_c0_k2
    (l : tape) (k j : Nat) : (cfg_A l (k + 2) j 0) [target]⊢⁺ (cfg_A l k 0 (2 * j + 5))
step_S_k1_c0
    (j : Nat) : (cfg_A default 1 j 0) [target]⊢⁺ (cfg_A default 0 0 (2 * j + 3))
step_S_k1_csucc
    (j c : Nat) : (cfg_A default 1 j (c + 1)) [target]⊢⁺ (cfg_D (j + 2) c)
step_S_k2_csucc
    (j c : Nat) : (cfg_A default 2 j (c + 1)) [target]⊢⁺ (cfg_D (j + 3) c)
step_S_k0_j0
    (c : Nat) : (cfg_A default 0 0 c) [target]⊢⁺ (cfg_D 1 (c + 2))
step_SL_hat_k2_csucc
    (j c : Nat) : (cfg_A l_hat 2 j (c + 1)) [target]⊢⁺ (cfg_A default 1 (j + 3) c)
step_SL_hat_k0_j0
    (c : Nat) : (cfg_A l_hat 0 0 c) [target]⊢⁺ (cfg_A default 2 0 (c + 2))
step_S_def_all
    (k j c : Nat) : ∃ cfg', ((cfg_A default k j c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_S_hat_all
    (k j c : Nat) : ∃ cfg', ((cfg_A l_hat k j c) [target]⊢⁺ cfg') ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0 1 0 0` | 4 | 1 of 4 cells wrong, 176,438 times | `step_C001_even_b0_halt` |
| `C> 0 0 1 0 1 0 1 0 0` | 10 | 1 of 8 cells wrong, 174,754 times | `step_C001_even_b0_halt` |
| `C> 0 0 1 0 1 0 1 0 1 0 1 0 0` | 16 | 1 of 12 cells wrong, 173,699 times | `step_C001_even_b0_halt` |
| `C> 0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0` | 22 | 1 of 16 cells wrong, 172,738 times | `step_C001_even_b0_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A zigzag starts on a halting row": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 130,023,423 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^34.3 steps (trusted).
- We have our own proved map: `lean/Phases.lean` (state frame map (2–3 per tag), halts when see Phases.lean).
