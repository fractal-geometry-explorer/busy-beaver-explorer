# What others know about 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_HHH1RA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^7,201 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: none; hazard: $P(\text{halt}) \approx 10^{-380.6}$.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $p \in \{0, 1\}$ (representing `false` and `true`) and $k, c \ge 0$:
>
> $$
> E(p, k, c) := 0^\infty \ 1^{3 + p} \ \mathrm{A}{>} \ 0 \ (11)^k \ 0 \ 1^c \ 0^\infty.
> $$
>
> Starting from $E(0, 0, 2)$ (i.e., $0^\infty \ 1^3 \ \mathrm{A}{>} \ 0 \ 0 \ 1^2 \ 0^\infty$,
> reached after 23 steps from the blank tape), every return to the $E$-family after draining the
> intermediate $k = 1$ / even-$c$ accumulation phases lands back in $a \in \{3, 4\}$
> ($p \in \{0, 1\}$), following the closed-form map $T$:
>
> $$
> T(E(p, k, c)) = \begin{cases}
>   E(1 - p,\ 3\lfloor k / 2 \rfloor + 2,\ c)
>     & \text{if } c \equiv 1 \pmod 2,\ k \equiv 0 \pmod 2, \\
>   \text{Halt}
>     & \text{if } c = 1,\ k \equiv 1 \pmod 2, \\
>   E(0,\ 0,\ 6\lfloor k / 2 \rfloor + 10 + p)
>     & \text{if } c = 3,\ k \equiv 1 \pmod 2, \\
>   E(p,\ 3\lfloor k / 2 \rfloor + 5 + p,\ c - 5)
>     & \text{if } c \ge 5,\ c \equiv 1 \pmod 2,\ k \equiv 1 \pmod 2, \\
>   E(0,\ 0,\ 6k + 5 + p)
>     & \text{if } c \equiv 0 \pmod 2,\ c = 2k, \\
>   E(0,\ 0,\ 6k + 2 + p)
>     & \text{if } c \equiv 0 \pmod 2,\ 2k = c + 2, \\
>   E(1 - p,\ 3(c / 2) + 3,\ 2k - c - 3)
>     & \text{if } c \equiv 0 \pmod 2,\ 2k \ge c + 4, \\
>   E(1 - p,\ 3,\ c - 2)
>     & \text{if } c \equiv 0 \pmod 2,\ c \ge 2,\ k = 0, \\
>   E(p,\ 3k + 1 + p,\ c - 2k - 1)
>     & \text{if } c \equiv 0 \pmod 2,\ c \ge 2k + 2,\ k \ge 1.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Problem 5 — trigger **EQ (rebound trap)**, growth exponential
> ($\gamma\approx1.9538$ per era), shield none.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 10^{-380.6}$
>
> *Simulated horizon:* $> 3.22\times10^{762}$ TM steps
>
> *Why it is hard:* odd-$c$ Antihydra rounds $k\mapsto\tfrac32 k+2$ ((3/2)^{\nu_2(k+4)} 2-adic bursts,
> the expanding dual of Tao's Syracuse step) alternating with even-$c$ subtraction drains; halts iff
> $c_j - 2k_j \in \lbrace -4,+2 \rbrace$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_E 3 0 2)
shift_C_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([11] ^ k) r)) (Cfg.headRight C (append ([11] ^ k) l) r)
shift_L1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append [0] (append [1] (append ([1] ^ k) l))) (append [0] r)) (Cfg.headRight C (append [0] (append [1] l)) (append [0] (append ([1] ^ k) r)))
shift_L2
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append [1] (append ([11] ^ k) l)) (append [00] r)) (Cfg.headRight C (append [1] l) (append [00] (append ([11] ^ k) r)))
bounce_z2
    (l : tape) : ReachesPlus target (Cfg.headRight C (append [0] (append [1] l)) (append ([1] ^ 2) default)) (Cfg.headRight C (append [1] l) (append [00] (append ([1] ^ 2) default)))
bounce_odd
    (l : tape) (j : ℕ) : ReachesPlus target (Cfg.headRight C (append [0] (append [1] l)) (append ([1] ^ (2 * j + 1)) default)) (Cfg.headRight C (append [1] l) (append [00] (append ([11] ^ 0) (append [0] (append ([1] ^ (2 * j + 1)) default)))))
bounce_even4
    (l : tape) (j : ℕ) : ReachesPlus target (Cfg.headRight C (append [0] (append [1] l)) (append ([1] ^ (2 * j + 4)) default)) (Cfg.headRight C (append [1] l) (append [00] (append ([11] ^ 1) (append [0] (append ([1] ^ (2 * j + 2)) default)))))
sweep_L2_odd
    (a k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append [1] (append ([11] ^ k) (append [0] (append ([1] ^ a) default)))) (append [00] r)) (Cfg.headRight A (append ([1] ^ a) default) (append [0110] (append ([11] ^ k) r)))
sweep_L2_even
    (m : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append [11] (append ([11] ^ m) default)) (append [00] r)) (Cfg.headRight A (append [1] default) (append [0110] (append ([11] ^ (m + 1)) r)))
finish_A_0110
    (a m d : ℕ) : ReachesPlus target (Cfg.headRight A (append ([1] ^ a) default) (append [0110] (append ([11] ^ m) (append [0] (append ([1] ^ d) default))))) (cfg_E (a + 3) m d)
step_M1_odd
    (a kp j : ℕ) : ReachesPlus target (cfg_M1 a kp (2 * j + 1)) (cfg_E (a + 3) kp (2 * j + 1))
step_M1_z2
    (a kp : ℕ) : ReachesPlus target (cfg_M1 a kp 2) (cfg_E a 1 (2 * kp + 2))
step_M1_even4
    (a kp j : ℕ) : ReachesPlus target (cfg_M1 a kp (2 * j + 4)) (cfg_E (a + 3) (kp + 1) (2 * j + 2))
step_M1
    (a kp d : ℕ) : ∃ cfg', ReachesPlus target (cfg_M1 a kp (d + 1)) cfg' ∧ IsInPatternSet ps cfg'
step_M0_z0
    (n : ℕ) : ReachesPlus target (cfg_M0 n 0) (cfg_E 3 0 (n + 2))
step_M0_odd_odd
    (m j : ℕ) : ReachesPlus target (cfg_M0 (2 * m + 1) (2 * j + 1)) (cfg_E 4 (m + 1) (2 * j + 1))
step_M0_odd_z2
    (m : ℕ) : ReachesPlus target (cfg_M0 (2 * m + 1) 2) (cfg_E 1 1 (2 * (m + 1) + 2))
step_M0_odd_even4
    (m j : ℕ) : ReachesPlus target (cfg_M0 (2 * m + 1) (2 * j + 4)) (cfg_E 4 (m + 2) (2 * j + 2))
step_M0
    (n z : ℕ) : ∃ cfg', ReachesPlus target (cfg_M0 n z) cfg' ∧ IsInPatternSet ps cfg'
step_E_k0
    (a c : ℕ) : ReachesPlus target (cfg_E a 0 c) (cfg_M0 a c)
step_E_k1_even
    (a m : ℕ) : ReachesPlus target (cfg_E a 1 (2 * m)) (cfg_E (a + 3) m 0)
step_E_k1_c1
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_E a 1 1) cfg' ∧ (step target cfg').isNone
step_E_k1_odd3
    (a j : ℕ) : ReachesPlus target (cfg_E a 1 (2 * j + 3)) (cfg_M0 (a + 5) (2 * j))
step_E_k2_c0
    (a kp : ℕ) : ReachesPlus target (cfg_E a (kp + 2) 0) (cfg_M0 (a + 2) (2 * kp + 1))
step_E_k2_succ
    (a kp d : ℕ) : ReachesPlus target (cfg_E a (kp + 2) (d + 1)) (cfg_M1 (a + 3) kp (d + 1))
step_E
    (a k c : ℕ) : ∃ cfg', ReachesPlus target (cfg_E a k c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 1 0 1 0` | 5 | 1 of 5 cells wrong, 8,705 times | `step_E_k1_c1` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A Euclid coincidence": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 86](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L86): proved to halt together with `1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA`
- [verify/Eqv_v2.v, line 87](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L87): proved to halt together with `1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA`
- [verify/Eqv_v3.v, line 8973](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8973): proved to halt together with `1LB0RC_0LC1LF_1RD1LE_0RA1RA_0LC1LC_---1LA`

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB0LC 0LC1RF 1LE1RD 0RC1RC 0LA1LA ---1RA](https://wiki.bbchallenge.org/wiki/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 2,621,439 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 253,354 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^50,000,000 steps (native).
- We have our own proved map: `lean/` (state (tag, a, b), halts when map sound; Lean proves only "orbit never stops ⇒ no halt").
