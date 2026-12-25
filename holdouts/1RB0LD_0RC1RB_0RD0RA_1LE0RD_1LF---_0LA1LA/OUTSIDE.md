# What others know about 1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LFHHH_0LA1LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Lucy's Moonlight. Their stated simulation reach: 10^11.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`
> (BMO base-3 holdout (`1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`, `suspect_48`), see
> <https://wiki.bbchallenge.org/wiki/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA>).
>
> Starting from the blank tape (`init []`), the trajectory reaches the five-pattern configuration
> system (`P`, `Q`, `R`, `U`, `T`):
> $$\begin{aligned}
> P(b, k, c) &:= 0^\infty\,1111\,0^b\,\mathrm{F}{>}\,(111)^k\,0\,1^c\,011\,0^\infty, \\
> Q(m) &:= 0^\infty\,\mathrm{F}{>}\,(111)^m\,1^9\,011\,0^\infty, \\
> R(m) &:= 0^\infty\,\mathrm{F}{>}\,(111)^m\,1^{12}\,0^\infty, \\
> U(m) &:= 0^\infty\,1111\,\mathrm{F}{>}\,(111)^m\,1^9\,011\,0^\infty, \\
> T(m) &:= 0^\infty\,1111\,0^{12}\,(000)^m\,\mathrm{F}{>}\,01111\,0^\infty
> \end{aligned}$$
> at $P(4, 0, 11)$ in 233 steps, and every member configuration advances in `ReachesPlus` either to
> another member configuration or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> P(b, k, c) = 0^inf 1111 0^b F> (111)^k 0 1^c 011 0^inf
> Q(m)       = 0^inf F> (111)^m 1^9 011 0^inf
> R(m)       = 0^inf F> (111)^m 1^12 0^inf
> U(m)       = 0^inf 1111 F> (111)^m 1^9 011 0^inf
> T(m)       = 0^inf 1111 0^12 (000)^m F> 01111 0^inf
>
> P(0, k, c)     -> P(3k+3, 0, c+2)
> P(b+1, k, c+2) -> P(b, k+1, c)
> P(b+2, k, 0)   -> P(b, 0, 3k+5)
> P(b+2, k, 1)   -> P(b, 0, 3k+8)
> P(1, k, 0)     -> Q(k)
> P(1, k, 1)     -> Q(k+1)
>
> Q(m)           -> R(m)
> R(m)           -> U(m)
> U(m)           -> T(m)
> T(2)           -> P(7, 2, 18)
> T(m)           -> Halt if m != 2
>
> Start: P(4, 0, 11), reached after 233 raw TM steps
> ```
>
> Composing transitions through $Q(m) \to R(m) \to U(m) \to T(m)$ collapses the system to the single
> canonical family $P(b, k, c)$:
>
> ```text
> Consider:
> P(b, k, c) = 0^inf 1111 0^b F> (111)^k 0 1^c 011 0^inf
>
> P(0, k, c)     -> P(3k+3, 0, c+2)
> P(b+1, k, c+2) -> P(b, k+1, c)
> P(b+2, k, 0)   -> P(b, 0, 3k+5)
> P(b+2, k, 1)   -> P(b, 0, 3k+8)
> P(1, 2, 0)     -> P(7, 2, 18)
> P(1, k, 0)     -> Halt if k != 2
> P(1, 1, 1)     -> P(7, 2, 18)
> P(1, k, 1)     -> Halt if k != 1
>
> Start: P(4, 0, 11), reached after 233 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_P
    ReachesStar target (init []) (cfg_P 4 0 11)
runPState_sound
    (n : ℕ) (s s' : PState) (l_tail : tape) (h : runPState n s = some s') : multiStep target (toCfg s l_tail) n = some (toCfg s' l_tail)
runPStateChunk_sound
    (chunk k : ℕ) (s s' : PState) (l_tail : tape) (h : runPStateChunk chunk k s = some s') : multiStep target (toCfg s l_tail) (chunk * k) = some (toCfg s' l_tail)
runPStateFast_sound
    (chunk k rem : ℕ) (s s' : PState) (l_tail : tape) (h : runPStateFast chunk k rem s = some s') : multiStep target (toCfg s l_tail) (chunk * k + rem) = some (toCfg s' l_tail)
runPStateFast_halt
    (chunk k rem : ℕ) (h_pos : chunk * k + rem > 0) (s s' : PState) (l_tail : tape) (h_run : runPStateFast chunk k rem s = some s') (h_q : s'.q = some E) (h_h : s'.h = 1) : ∃ cfg', ReachesPlus target (toCfg s l_tail) cfg' ∧ (step target cfg').isNone
checkHalt_sound
    (chunk k rem : ℕ) (h_pos : chunk * k + rem > 0) (s : PState) (l_tail : tape) (h : (match runPStateFast chunk k rem s with | some s' => decide (s'.q = some E ∧ s'.h = 1) | none => false) = true) : ∃ cfg', ReachesPlus target (toCfg s l_tail) cfg' ∧ (step target cfg').isNone
shift_B_111
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([111] ^ k) r)) (Cfg.headRight B (append ([111] ^ k) l) r)
shift_D_111
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight D l (append ([111] ^ k) r)) (Cfg.headRight D (append ([000] ^ k) l) r)
shift_E_111
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E (append ([111] ^ k) l) (append [01] r)) (Cfg.headRight E l (append [01] (append ([111] ^ k) r)))
step_F_zero
    (l r : tape) : ReachesPlus target (Cfg.headRight F (append [0] l) r) (Cfg.headRight B (append [1] l) r)
step_F_to_A
    (l r : tape) : ReachesPlus target (Cfg.headRight F (append [1] l) r) (Cfg.headRight A l (append [1] r))
turnaround_b0_from_A
    (r : tape) : ReachesPlus target (Cfg.headRight A (append [111] default) (append [1] r)) (Cfg.headRight D (append [00000] (append [1111] default)) r)
turnaround_b0
    (r : tape) : ReachesPlus target (Cfg.headRight F (append [1111] default) r) (Cfg.headRight D (append [00000] (append [1111] default)) r)
turnaround_c0
    (l : tape) : ReachesPlus target (Cfg.headRight B (append [1] l) (append [0011] default)) (Cfg.headRight E l (append [01] (append [111011] default)))
turnaround_c1
    (l : tape) : ReachesPlus target (Cfg.headRight B (append [1] l) (append [01011] default)) (Cfg.headRight E l (append [01] (append [111111011] default)))
step_bounce_111
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight F (append [0] l) (append ([111] ^ k) (append [011] r))) (Cfg.headRight F l (append ([111] ^ (k + 1)) (append [0] r)))
step_bounce_b0
    (k : ℕ) (s : tape) : ReachesPlus target (Cfg.headRight F (append [1111] default) (append ([111] ^ k) (append [0] s))) (Cfg.headRight F (append ([000] ^ k) (append [000] (append [1111] default))) (append [011] s))
step_bounce_c
    (k : ℕ) (l tail_c r_after : tape) (h_turn : ∀ l' : tape, ReachesPlus target (Cfg.headRight B (append [1] l') tail_c) (Cfg.headRight E l' (append [01] r_after))) : ReachesPlus target (Cfg.headRight F (append [0] (append [0] l)) (append ([111] ^ k) tail_c)) (Cfg.headRight F l (append [011] (append ([111] ^ k) r_after)))
step_bounce_b1_c
    (k : ℕ) (tail_c r_after : tape) (h_turn : ∀ l' : tape, ReachesPlus target (Cfg.headRight B (append [1] l') tail_c) (Cfg.headRight E l' (append [01] r_after))) : ReachesPlus target (Cfg.headRight F (append [0] (append [1111] default)) (append ([111] ^ k) tail_c)) (Cfg.headRight F default (append [111] (append ([111] ^ (k + 1)) r_after)))
step_P_b0
    (k c : ℕ) : ReachesPlus target (cfg_P 0 k c) (cfg_P (3 * k + 3) 0 (c + 2))
step_P_b_pos_c_ge2
    (b k c : ℕ) : ReachesPlus target (cfg_P (b + 1) k (c + 2)) (cfg_P b (k + 1) c)
step_P_b_ge2_c0
    (b k : ℕ) : ReachesPlus target (cfg_P (b + 2) k 0) (cfg_P b 0 (3 * k + 5))
step_P_b_ge2_c1
    (b k : ℕ) : ReachesPlus target (cfg_P (b + 2) k 1) (cfg_P b 0 (3 * k + 8))
step_P_b1_c0
    (k : ℕ) : ReachesPlus target (cfg_P 1 k 0) (cfg_Q k)
step_P_b1_c1
    (k : ℕ) : ReachesPlus target (cfg_P 1 k 1) (cfg_Q (k + 1))
step_Q
    (m : ℕ) : ReachesPlus target (cfg_Q m) (cfg_R m)
step_R
    (m : ℕ) : ReachesPlus target (cfg_R m) (cfg_U m)
step_U
    (m : ℕ) : ReachesPlus target (cfg_U m) (cfg_T m)
step_T0
    ∃ cfg', ReachesPlus target (cfg_T 0) cfg' ∧ (step target cfg').isNone
step_T1
    ∃ cfg', ReachesPlus target (cfg_T 1) cfg' ∧ (step target cfg').isNone
step_T2
    ReachesPlus target (cfg_T 2) (cfg_P 7 2 18)
step_T3
    ∃ cfg', ReachesPlus target (cfg_T 3) cfg' ∧ (step target cfg').isNone
step_T4
    ∃ cfg', ReachesPlus target (cfg_T 4) cfg' ∧ (step target cfg').isNone
step_T_ge5
    (d : ℕ) : ∃ cfg', ReachesPlus target (cfg_T (d + 5)) cfg' ∧ (step target cfg').isNone
step_T_halt_ne2
    (m : ℕ) (hm : m ≠ 2) : ∃ cfg', ReachesPlus target (cfg_T m) cfg' ∧ (step target cfg').isNone
step_state
    (b k c : ℕ) : match next (.P b k c) with | some s' => ReachesPlus target (encode (.P b k c)) (encode s') | none => ∃ cfg', ReachesPlus target (encode (.P b k c)) cfg' ∧ (step target cfg').isNone
countdown_P
    ∀ j b k c : ℕ, ReachesStar target (encode (.P (b + j) k (c + 2 * j))) (encode (.P b (k + j) c))
triple_P
    (b c : ℕ) : ReachesPlus target (encode (.P b 0 (c + 2 * b))) (encode (.P (3 * b + 3) 0 (c + 2)))
accel_P_even
    (b m : ℕ) : ReachesPlus target (encode (.P (b + m + 2) 0 (2 * m))) (encode (.P b 0 (3 * m + 5)))
accel_P_odd
    (b m : ℕ) : ReachesPlus target (encode (.P (b + m + 2) 0 (2 * m + 1))) (encode (.P b 0 (3 * m + 8)))
exp3_step_P
    (n b c : ℕ) : ReachesStar target (encode (.P (b + 1) 0 (c + (((2 * b + 5) * 3 ^ n - 2 * b - 10 * n - 5) / 2) + 2))) (encode (.P (((2 * b + 5) * 3 ^ n - 3) / 2) 0 (c + 2)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1` | 0 | never in this state on this cell | `runPStateFast_halt`, `checkHalt_sound` |
| `1 D> 0` | 1 | 1 of 1 cells wrong, 37,500,403 times | `runPStateFast_halt`, `checkHalt_sound` |
| `1 0 A> 1` | 2 | 1 of 2 cells wrong, 37,498,827 times | `runPStateFast_halt`, `checkHalt_sound` |
| `1 C> 1 1` | 3 | 1 of 2 cells wrong, 168,804 times; always the cell 1 to the left | `runPStateFast_halt`, `checkHalt_sound` |
| `1 0 1 F> 0` | 3 | 1 of 3 cells wrong, 897 times | `checkHalt_sound` |
| `1 0 1 F> 1` | 3 | 1 of 3 cells wrong, 37,329,806 times | `runPStateFast_halt` |
| `1 0 1 0 E> 0` | 4 | 1 of 4 cells wrong, 897 times | `checkHalt_sound` |
| `1 0 A> 0 0 0 0` | 8 | 1 of 5 cells wrong, once; always the cell 2 to the left | `checkHalt_sound` |

93 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CPS_LRU_v3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CPS_LRU_v3.v): the same table started in another state.
- [verify/Eqv.v, line 1108](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1108): proved to halt together with `1LB0RD_0LC0LF_0LD0LA_1RE0LD_1RF---_0RA1RA`

## Wiki and community tracker

- Wiki: **BMO8**, potential Cryptid, chaotic; Beaver Math Olympiad problem 8, unsolved.
- Wiki pages that name it (export of 17 November 2026): [1RB0LD 0RC1RB 0RD0RA 1LE0RD 1LF--- 0LA1LA](https://wiki.bbchallenge.org/wiki/1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA), [1RB0LD 0RC0RF 0RD0RA 1LE0RD 1LF--- 0LA1LA](https://wiki.bbchallenge.org/wiki/1RB0LD_0RC0RF_0RD0RA_1LE0RD_1LF---_0LA1LA), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Beaver Math Olympiad](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad).
- Tracker class: Cubic Mess, listed as a cryptid.
- Tracker note: BMO 8
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 188,743,679 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23.4 steps (trusted).
