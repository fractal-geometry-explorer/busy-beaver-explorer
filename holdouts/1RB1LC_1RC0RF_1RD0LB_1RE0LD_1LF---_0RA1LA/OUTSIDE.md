# What others know about 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LFHHH_0RA1LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^15,070 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: undecided type; trigger: RES; shield: none; hazard: from $S_6(N_7)$: $P(\mathrm{HALT}) = 6.80\%$ vs. $P(\text{translated cycler } R_1(n)\mapsto R_1(n+5)) = 93.20\%$, decided at step $\sim 10^{771}$.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> We define the configurations for $n \ge 0$ (where $L(n) := 0^\infty \ (1100)^n$):
>
> $$
> \begin{aligned}
>   R_1(n) &:= L(n) \ 100 \ \mathrm{A}{>} \ 0^\infty, \\
>   R_2(n) &:= L(n) \ 100100 \ \mathrm{A}{>} \ 0^\infty, \\
>   Q(n)   &:= L(n) \ 111100 \ \mathrm{A}{>} \ 0^\infty, \\
>   S_4(n) &:= L(n) \ 111100100100 \ \mathrm{A}{>} \ 0^\infty, \\
>   S_6(n) &:= L(n) \ 11111100100100 \ \mathrm{A}{>} \ 0^\infty.
> \end{aligned}
> $$
>
> Starting from $S_6(1)$ (reached after 169 steps from the blank tape), the machine follows the map
> $T$ (with $w = \lfloor (n-1)/2 \rfloor = 5q + r$ for $n \ge 1$ and
> $r \in \lbrace 0, 1, 2, 3, 4 \rbrace$):
>
> $$
> \begin{aligned}
>   T(R_1(n)) &= \begin{cases}
>     R_1(4) & \text{if } n = 0, \\
>     R_1(6) & \text{if } n = 1, \\
>     R_1(n+5) & \text{if } n \ge 2,
>   \end{cases} \\
>   T(R_2(n)) &= \begin{cases}
>     R_1(4) & \text{if } n = 0, \\
>     R_1(31q + 8) & \text{if } n \ge 1 \text{ and } r = 0, \\
>     R_2(31q + 11) & \text{if } n \ge 1 \text{ and } r = 1, \\
>     Q(31q + 19) & \text{if } n \ge 1 \text{ and } r = 2, \\
>     R_2(31q + 26) & \text{if } n \ge 1 \text{ and } r = 3, \\
>     R_1(31q + 44) & \text{if } n \ge 1 \text{ and } r = 4,
>   \end{cases} \\
>   T(Q(0)) &= R_1(6), \quad T(S_4(0)) = R_1(10), \quad T(S_6(0)) = R_1(9), \quad
>     T(S_6(1)) = R_2(23), \\
>   T(Q(b+1)) &= \Phi_Q(2, b, 3), \quad T(S_4(b+1)) = \Phi_{S_4}(2, b, 3), \quad
>     T(S_6(b+2)) = \Phi_{S_6}(2, b, 3),
> \end{aligned}
> $$
>
> where for each $H \in \lbrace Q, S_4, S_6 \rbrace$, the scan transducer $\Phi_H(a, b, i)$ with
> prefix index $i \in \lbrace 0, 1, 2, 3, 4, 5, 6 \rbrace$ (corresponding to `[0]`,
> `[0,0,1,0,1,0]`, `[0,0,1,0]`, `[0,0,1,0,1,1,0]`, `[0,0]`, `[0,1,0]`, `[]`) is defined recursively
> on $b \ge 0$ (writing $\lfloor (a + 3)/2 \rfloor = 5q + r$ with
> $r \in \lbrace 0, 1, 2, 3, 4 \rbrace$) by:
>
> $$
> \begin{aligned}
>   \Phi_H(a, 0, i) &= \bigl(E_H^{(0)}(a)\bigr)_i, \\
>   \Phi_H(a, 1, 0) &= E_H^{(1)}(a), \quad \Phi_H(a, 1, 2) = E_H^{(2)}(a), \\
>   \Phi_H(a, b+2, 0) &= \Phi_H(31q + c_r, b, j_r), \quad
>     (c_r, j_r) = \bigl((4, 0), (7, 5), (16, 4), (22, 2), (28, 1)\bigr)_r, \\
>   \Phi_H(a, b+2, 2) &= \Phi_H(a + 5, b, 3), \\
>   \Phi_H(a, b+1, i) &= \begin{cases}
>     \Phi_H(a + 6, b, 0) & \text{if } i = 1, \\
>     \Phi_H(a + 9, b, 4) & \text{if } i = 3, \\
>     \Phi_H(a + 3, b, 5) & \text{if } i = 4, \\
>     \Phi_H(a + 4, b, 6) & \text{if } i = 5, \\
>     \Phi_H(a + 3, b, 0) & \text{if } i = 6,
>   \end{cases}
> \end{aligned}
> $$
>
> with base-case tables $E_H^{(0)}(a)$ (for $i = 0, \dots, 6$), $E_H^{(1)}(a)$, $E_H^{(2)}(a)$ and
> tail maps $\tau_3(w), \tau_4(w), \tau_5(w)$ (writing $w = 5q + r$ with
> $r \in \lbrace 0, 1, 2, 3, 4 \rbrace$):
>
> $$
> \begin{aligned}
>   E_Q^{(0)}(a) &= \bigl(R_1(a+4),\ S_6(a+6),\ R_2(a+4),\ S_6(a+8),\ R_1(a+4),\ S_6(a+5),\
>     S_6(a+3)\bigr), \\
>   E_{S_4}^{(0)}(a) &= \bigl(R_2(a+7),\ R_1(a+9),\ R_1(a+9),\ S_4(a+9),\ R_1(a+11),\ Q(a+9),\
>     R_1(a+6)\bigr), \\
>   E_{S_6}^{(0)}(a) &= \bigl(S_4(a+9),\ R_1(a+18),\ R_1(a+10),\ \text{Halt},\ R_2(a+11),\ R_1(a+14),\
>     R_1(a+15)\bigr), \\
>   E_Q^{(1)}(a) &= S_6(a+2), \quad E_Q^{(2)}(a) = R_1(a+9), \\
>   E_{S_4}^{(1)}(a) &= \tau_5(\lfloor (a+1)/2 \rfloor + 1), \quad E_{S_4}^{(2)}(a) = R_1(a+13), \\
>   E_{S_6}^{(1)}(a) &= \tau_4(\lfloor (a+1)/2 \rfloor + 1), \quad
>     E_{S_6}^{(2)}(a) = \tau_3(\lfloor (a+8)/2 \rfloor), \\
>   \tau_3(5q + r) &= \bigl(R_1(31q+10),\ Q(31q+16),\ R_2(31q+23),\ \text{Halt},\
>     R_2(31q+37)\bigr)_r, \\
>   \tau_4(5q + r) &= \bigl(R_1(31q+16),\ R_2(31q+15),\ R_1(31q+25),\ S_6(31q+28),\
>     R_2(31q+41)\bigr)_r, \\
>   \tau_5(5q + r) &= \bigl(R_1(31q+12),\ R_1(31q+15),\ R_2(31q+26),\ Q(31q+34),\
>     R_1(31q+45)\bigr)_r.
> \end{aligned}
> $$
>
> ## Hardness
>
> *Hardness class:* Problem 1 — trigger **RES + competing sinks**, growth tetrational
> ($10 \uparrow\uparrow k$, $N_7 \approx 2.86\times10^{771}$), shield none.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* undecided type
> (second known after Racheline's `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`).
>
> *Hazard:* from $S_6(N_7)$: $P(\mathrm{HALT}) = 6.80\%$ vs.
> $P(\text{translated cycler } R_1(n)\mapsto R_1(n+5)) = 93.20\%$, decided at step $\sim 10^{771}$
>
> *Simulated horizon:* exact trajectory to $N_7$; the deciding residue is a digit of a
> $10^{771}$-digit number
>
> *Why it is hard:* base-$31/10$ Erdős–Graham floor recurrence inside a tetration tower; not
> computable, not provable with current tools
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 84 longer or further statements are only in the file.

```text
init_to_S6_1
    (init []) [target]⊢* (S6_cfg 1)
step_trigger_1_0349
    (l r : tape) : ((l <+ U4) {{A}}> (1 >> r)) [target]⊢⁺ (l {{C}}> ([11110] +> r))
step_C_left_U4_0349
    (l r : tape) : ((l <+ U4) {{C}}> ([11110] +> r)) [target]⊢⁺ (l {{C}}> ([11110] +> (V4 +> r)))
shift_C_left_U4_0349
    (k : Nat) (l r : tape) : ((l <+ (U4 ^ k)) {{C}}> ([11110] +> r)) [target]⊢* (l {{C}}> ([11110] +> ((V4 ^ k) +> r)))
step_C_bounce_0349
    (r : tape) : (blank {{C}}> ([11110] +> r)) [target]⊢⁺ (blank {{A}}> (V4 +> (V4 +> r)))
step_A_right_V4_0349
    (l r : tape) : (l {{A}}> (V4 +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> r)
shift_A_right_V4_0349
    (k : Nat) (l r : tape) : (l {{A}}> ((V4 ^ k) +> r)) [target]⊢* ((l <+ (U4 ^ k)) {{A}}> r)
rewrite_10_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([0101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([1110] +> r))
rewrite_12_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([0011] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([1110] +> r))
rewrite_28_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([00101101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([11100110] +> r))
rewrite_22_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([0010101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([1110110] +> r))
rewrite_92_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([001011101] +> r)) [target]⊢⁺ (l {{A}}> ([1110110110010] +> r))
step_halt_00001_0349
    (l r : tape) : (l {{A}}> ([00001] +> r)) [target]⊢⁺ ((l <+ [1111]) {{E}}> (1 >> r))
step_drain_entry_48_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([011101110] +> r)) [target]⊢⁺ (l {{D}}> ([10000110101] +> ([10] +> r)))
step_drain_2U4_98_0349
    (l r : tape) : (((l <+ U4) <+ U4) {{D}}> ([10000110101] +> r)) [target]⊢⁺ (l {{D}}> ([10000110101] +> (W8 +> r)))
shift_drain_2m_0349
    (m : Nat) (l r : tape) : ((l <+ (U4 ^ (2 * m))) {{D}}> ([10000110101] +> r)) [target]⊢* (l {{D}}> ([10000110101] +> ((W8 ^ m) +> r)))
step_drain_odd_end_66_0349
    (r : tape) : (blank {{D}}> ([10000110101] +> r)) [target]⊢⁺ (blank {{A}}> ([1110110110110] +> r))
step_drain_even_end_70_0349
    (r : tape) : ((blank <+ U4) {{D}}> ([10000110101] +> r)) [target]⊢⁺ (blank {{A}}> ([1110110110110] +> r))
step_drain_prefix_269_0349
    (r : tape) : (blank {{A}}> ([1110110110110] +> r)) [target]⊢⁺ (LA 7 {{A}}> r)
drain_LA_odd_to_LA7_0349
    (m : Nat) (r : tape) : (LA (2 * m + 1) {{A}}> ([011101110] +> r)) [target]⊢⁺ (LA 7 {{A}}> ((W8 ^ m) +> ([10] +> r)))
drain_LA_even_to_LA7_0349
    (m : Nat) (r : tape) : (LA (2 * m + 2) {{A}}> ([011101110] +> r)) [target]⊢⁺ (LA 7 {{A}}> ((W8 ^ m) +> ([10] +> r)))
rewrite_24_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([0010011] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([1110110] +> r))
rewrite_24_LA
    (a : Nat) (r : tape) : (LA (a + 1) {{A}}> ([0010011] +> r)) [target]⊢⁺ (LA (a + 1) {{A}}> ([1110110] +> r))
rewrite_20_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([0100101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([1110110] +> r))
rewrite_20_LA
    (a : Nat) (r : tape) : (LA (a + 1) {{A}}> ([0100101] +> r)) [target]⊢⁺ (LA (a + 1) {{A}}> ([1110110] +> r))
rewrite_38a_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([00101100101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([11100110110] +> r))
rewrite_38a_LA
    (a : Nat) (r : tape) : (LA (a + 1) {{A}}> ([00101100101] +> r)) [target]⊢⁺ (LA (a + 1) {{A}}> ([11100110110] +> r))
rewrite_38b_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([00101001101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([11101100110] +> r))
rewrite_38b_LA
    (a : Nat) (r : tape) : (LA (a + 1) {{A}}> ([00101001101] +> r)) [target]⊢⁺ (LA (a + 1) {{A}}> ([11101100110] +> r))
rewrite_26_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([01001101] +> r)) [target]⊢⁺ ((l <+ U4) {{A}}> ([11100110] +> r))
rewrite_26_LA
    (a : Nat) (r : tape) : (LA (a + 1) {{A}}> ([01001101] +> r)) [target]⊢⁺ (LA (a + 1) {{A}}> ([11100110] +> r))
rewrite_56_0349
    (l r : tape) : ((l <+ U4) {{A}}> ([000110101] +> r)) [target]⊢⁺ (l {{A}}> ([1110110110110] +> r))
rewrite_56_LA
    (a : Nat) (r : tape) : (LA (a + 1) {{A}}> ([000110101] +> r)) [target]⊢⁺ (LA a {{A}}> ([1110110110110] +> r))
drain_D_even_to_LA7
    (m : Nat) (r : tape) : (LA (2 * m) {{D}}> ([10000110101] +> r)) [target]⊢⁺ (LA 7 {{A}}> ((W8 ^ m) +> r))
drain_D_odd_to_LA7
    (m : Nat) (r : tape) : (LA (2 * m + 1) {{D}}> ([10000110101] +> r)) [target]⊢⁺ (LA 7 {{A}}> ((W8 ^ m) +> r))
drain_D_any_to_LA7
    (k : Nat) (r : tape) : (LA k {{D}}> ([10000110101] +> r)) [target]⊢⁺ (LA 7 {{A}}> ((W8 ^ (k / 2)) +> r))
drain_A_any_to_LA7
    (k : Nat) (r : tape) : (LA (k + 1) {{A}}> ([011101110] +> r)) [target]⊢⁺ (LA 7 {{A}}> ((W8 ^ (k / 2)) +> ([10] +> r)))
Q_entry_40
    (l : tape) : ((l <+ [001111]) {{A}}> default) [target]⊢⁺ (l {{D}}> ([1000000110] +> (r_Q +> default)))
S4_entry_100
    (l : tape) : ((l <+ [001001001111]) {{A}}> default) [target]⊢⁺ (l {{D}}> ([1000000110] +> (r_S4 +> default)))
S6_entry_152
    (l : tape) : (((l <+ U4) <+ [00100100111111]) {{A}}> default) [target]⊢⁺ (l {{D}}> ([1000000110] +> (r_S6 +> default)))
step_D_B4_50
    (l r : tape) : ((l <+ U4) {{D}}> ([1000000110] +> r)) [target]⊢⁺ (l {{D}}> ([1000000110] +> (B4 +> r)))
shift_D_B4
    (n : Nat) (l r : tape) : ((l <+ (U4 ^ n)) {{D}}> ([1000000110] +> r)) [target]⊢* (l {{D}}> ([1000000110] +> ((B4 ^ n) +> r)))
step_D_B4_bounce_58
    (r : tape) : (blank {{D}}> ([1000000110] +> r)) [target]⊢⁺ (LA 1 {{A}}> ([0001101110] +> r))
step_D_B4_bounce_125
    (r : tape) : (LA 1 {{A}}> ([00011011101] +> r)) [target]⊢⁺ (LA 1 {{A}}> ([110110110010] +> r))
step_D_B4_bounce_to_LA6
    (r : tape) : (blank {{D}}> ([1000000110] +> ([1] +> r))) [target]⊢⁺ (LA 6 {{A}}> ([0010] +> r))
sweep_D_B4_to_Scan
    (n : Nat) (rend : List (Fin 2)) : (LA (n + 1) {{D}}> ([1000000110] +> (rend +> default))) [target]⊢⁺ (Scan 6 n [0010110] rend)
rem_halt_1
    (k : Nat) : ∃ cfg', ((LA k {{A}}> ([00001] +> default)) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rem_halt_2
    (k : Nat) : ∃ cfg', ((LA k {{A}}> ([00001101011001] +> default)) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
rem_to_Q_0001_raw
    (l : tape) : ((l <+ U4) {{A}}> ([0001] +> default)) [target]⊢⁺ ((l <+ [001111]) {{A}}> default)
rem_to_Q_0001
    (k : Nat) : (LA (k + 1) {{A}}> ([0001] +> default)) [target]⊢⁺ (Q_cfg k)
rem_to_S6_0001011001_raw
    (l : tape) : ((l <+ U4) {{A}}> ([0001011001] +> default)) [target]⊢⁺ ((l <+ [00100100111111]) {{A}}> default)
rem_to_S6_0001011001
    (k : Nat) : (LA (k + 1) {{A}}> ([0001011001] +> default)) [target]⊢⁺ (S6_cfg k)
rem_to_S4_00011001_raw
    (l : tape) : ((l <+ U4) {{A}}> ([00011001] +> default)) [target]⊢⁺ ((l <+ [001001001111]) {{A}}> default)
rem_to_S4_00011001
    (k : Nat) : (LA (k + 1) {{A}}> ([00011001] +> default)) [target]⊢⁺ (S4_cfg k)
rem_to_R1_001
    (k : Nat) : (LA k {{A}}> ([001] +> default)) [target]⊢⁺ (R1_cfg k)
rem_to_R1_0010
    (k : Nat) : (LA k {{A}}> ([0010] +> default)) [target]⊢⁺ (R1_cfg k)
rem_to_R1_01
    (k : Nat) : (LA k {{A}}> ([01] +> default)) [target]⊢⁺ (R1_cfg k)
rem_to_R2_001001
    (k : Nat) : (LA k {{A}}> ([001001] +> default)) [target]⊢⁺ (R2_cfg k)
rem_to_R2_00101
    (k : Nat) : (LA k {{A}}> ([00101] +> default)) [target]⊢⁺ (R2_cfg k)
rem_to_R2_01001
    (k : Nat) : (LA k {{A}}> ([01001] +> default)) [target]⊢⁺ (R2_cfg k)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 0 0 0 1` | 4 | 1 of 4 cells wrong, 18,735,865 times | `rem_halt_1`, `rem_halt_2` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The base 31/10 walk runs out at the wrong place": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 5520](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L5520): proved to halt together with `1RB0LF_1RC0LB_1LD---_0RE1LE_1RF1LA_1RA0RD`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m69](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m69)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m87](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m87) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^(5·10^769) steps (kernel).
