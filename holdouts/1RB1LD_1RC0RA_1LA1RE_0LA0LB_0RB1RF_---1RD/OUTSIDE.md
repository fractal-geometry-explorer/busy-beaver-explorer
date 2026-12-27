# What others know about 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_HHH1RD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^3,562 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: none; hazard: $P(\text{halt}) \approx 4.4\times10^{-207}$.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $a, b, d \ge 0$:
>
> $$
> C(a, b, d) := 0^\infty \ 1^a \ (10)^b \ \mathrm{A}{>} \ 1^d \ 0^\infty.
> $$
>
> Starting from $C(0, 0, 0)$ (the blank tape, 0 steps), the intermediate map $T$ on $C(a, b, d)$ is:
>
> $$
> T(C(a, b, d)) = \begin{cases}
>   C(a+1, 0, 2b+2) & \text{if } d = 0, \\
>   C(a-3m, b+2m, d-m) & \text{if } a \ge 3,\ d \ge 1, \\
>   C(0, b+1, d-1) & \text{if } a = 2,\ d \ge 1, \\
>   C(1, b+2d, 0) & \text{if } a = 1,\ b \ge 1,\ d \ge 1, \\
>   C(0, 0, d+2) & \text{if } a = 1,\ b = 0,\ d \ge 1, \\
>   C(0, 2, 5) & \text{if } a = 0,\ b = 0,\ d = 1, \\
>   C(0, 2, 2b+1) & \text{if } a = 0,\ b \ge 1,\ d = 1, \\
>   C(3d-4, 3, 2b-2d+3) & \text{if } a = 0,\ d \ge 2,\ b \ge d-1, \\
>   \text{Halt} & \text{if } a = 0,\ d = b+2, \\
>   C(3b+2, 0, 6) & \text{if } a = 0,\ d = b+3, \\
>   C(3b+4, 0, 4) & \text{if } a = 0,\ d = b+4, \\
>   C(3b+3, 2, d-b-5) & \text{if } a = 0,\ d \ge b+5,
> \end{cases}
> $$
>
> where $m = \min(\lfloor a/3 \rfloor, d)$.
>
> Every state with $a \ge 1$ inevitably drains $a$ back to $0$ without halting via `drainA`.
> Restricting to the two-counter Poincaré section $a = 0$ gives `HighLevelState`
> $C(b, d) := C(0, b, d) = 0^\infty\,(10)^b\,\mathrm{A}{>}\,1^d\,0^\infty$ starting at
> `highLevelStart = .C 0 0`, governed by `highLevelNext`:
>
> $$
> \begin{aligned}
> T_{\mathrm{HL}}(C(b, 0)) &= C(0, 2b + 4), \\
> T_{\mathrm{HL}}(C(0, 1)) &= C(2, 5), \\
> T_{\mathrm{HL}}(C(b + 1, 1)) &= C(2, 2b + 3), \\
> T_{\mathrm{HL}}(C(b, d + 2)) &= \begin{cases}
>   \mathrm{drainA}(3d + 2, 3, 2b - 2d - 1) & \text{if } b \ge d + 1, \\
>   \text{Halt} & \text{if } d = b, \\
>   \mathrm{drainA}(3b + 2, 0, 6) & \text{if } d = b + 1, \\
>   \mathrm{drainA}(3b + 4, 0, 4) & \text{if } d = b + 2, \\
>   \mathrm{drainA}(3b + 3, 2, d - b - 3) & \text{if } d \ge b + 3.
> \end{cases}
> \end{aligned}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential (two-base: $2^n$ doubling then $4^n$
> quadrupling, $\times2.3917$ per launch), shield none.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 4.4\times10^{-207}$
>
> *Simulated horizon:* $1.51\times10^{415}$ TM steps
>
> *Why it is hard:* halts iff $d_j = b_j + 2$ at $A(0,b_j,0,d_j)$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
shift_A_01_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ k) r)) (Cfg.headRight A (append ([01] ^ k) l) r)
shift_B_10_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([10] ^ k) r)) (Cfg.headRight B (append ([10] ^ k) l) r)
shift_D_01_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft D (append ([01] ^ k) l) r) (Cfg.headLeft D l (append ([10] ^ k) r))
shift_D_10_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft D (append ([10] ^ k) l) r) (Cfg.headLeft D l (append ([1] ^ (2 * k)) r))
shift_A_10_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append ([10] ^ k) l) (append [1] r)) (Cfg.headRight A l (append ([1] ^ (2 * k)) (append [1] r)))
rule_1
    (a b c d : ℕ) : ReachesPlus target (cfg_A a b (c + 1) d) (cfg_A a (b + 1) c d)
rule_2
    (a b : ℕ) : ReachesPlus target (cfg_A a b 0 0) (cfg_A (a + 1) 0 0 (2 * b + 2))
rule_3
    (a b d : ℕ) : ReachesPlus target (cfg_A (a + 3) b 0 (d + 1)) (cfg_A a (b + 2) 0 d)
rule_4
    (b d : ℕ) : ReachesPlus target (cfg_A 2 b 0 (d + 1)) (cfg_A 0 0 (b + 1) d)
rule_5
    (b d : ℕ) : ReachesPlus target (cfg_A 1 (b + 1) 0 (d + 1)) (cfg_A 1 1 (b + 2) d)
rule_6
    (d : ℕ) : ReachesPlus target (cfg_A 1 0 0 (d + 1)) (cfg_A 0 0 0 (d + 3))
rule_7
    ReachesPlus target (cfg_A 0 0 0 1) (cfg_A 0 0 2 5)
rule_8
    (b : ℕ) : ReachesPlus target (cfg_A 0 (b + 1) 0 1) (cfg_A 0 0 2 (2 * b + 3))
to_bounce
    (b d : ℕ) : ReachesPlus target (cfg_A 0 b 0 (d + 1)) (cfg_Bounce 0 b (d + 1))
bounce_step
    (a b k : ℕ) : ReachesStar target (cfg_Bounce a (b + 2) (k + 2)) (cfg_Bounce (a + 3) (b + 1) (k + 1))
bounce_loop
    (n a b d : ℕ) (hb : b ≥ 1) (hd : d ≥ 1) : ReachesStar target (cfg_Bounce a (b + n) (d + n)) (cfg_Bounce (a + 3 * n) b d)
bounce_halt_0
    (a : ℕ) : ∃ cfg', ReachesStar target (cfg_Bounce a 0 2) cfg' ∧ (step target cfg').isNone
bounce_halt_1
    (a : ℕ) : ∃ cfg', ReachesStar target (cfg_Bounce a 1 3) cfg' ∧ (step target cfg').isNone
rule_13
    (b : ℕ) : ∃ cfg', ReachesPlus target (cfg_A 0 b 0 (b + 2)) cfg' ∧ (step target cfg').isNone
bounce_phase1a
    (a m : ℕ) : ReachesStar target (cfg_Bounce a (m + 1) 2) (cfg_Bounce (a + 3) (m + 1) 0)
bounce_phase1b
    (a m : ℕ) : ReachesStar target (cfg_Bounce (a + 3) (m + 1) 0) (cfg_A (a + 5) 1 0 (2 * (m + 1)))
step_c0_10_to_12
    (a d : ℕ) : ReachesStar target (cfg_A (a + 3) 1 0 (d + 1)) (cfg_A a 1 2 d)
rule_9
    (b d : ℕ) (h : b ≥ d + 1) : ReachesPlus target (cfg_A 0 b 0 (d + 2)) (cfg_A (3 * d + 2) 1 2 (2 * b - 2 * d - 1))
underflow_step
    (b k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft D (append ([01] ^ (b + 1)) (append [00] (append ([1] ^ k) l))) (append [11] r)) (Cfg.headLeft D (append ([01] ^ b) (append [00] (append ([1] ^ (k + 3)) l))) (append [1] r))
underflow_loop
    (b k d : ℕ) (l : tape) : ReachesStar target (Cfg.headLeft D (append ([01] ^ b) (append [00] (append ([1] ^ k) l))) (append ([1] ^ (d + b + 1)) default)) (Cfg.headLeft D (append [00] (append ([1] ^ (k + 3 * b)) l)) (append ([1] ^ (d + 1)) default))
to_underflow
    (b d : ℕ) : ReachesPlus target (cfg_A 0 b 0 (d + 1)) (Cfg.headLeft D (append ([01] ^ b) (append [00] (append ([1] ^ 0) default))) (append ([1] ^ (d + 1)) default))
rule_10
    (b : ℕ) : ReachesPlus target (cfg_A 0 b 0 (b + 3)) (cfg_A (3 * b + 2) 0 0 6)
rule_11
    (b : ℕ) : ReachesPlus target (cfg_A 0 b 0 (b + 4)) (cfg_A (3 * b + 4) 0 0 4)
rule_12
    (b d : ℕ) (h : d ≥ b + 5) : ReachesPlus target (cfg_A 0 b 0 d) (cfg_A (3 * b + 3) 2 0 (d - b - 5))
step_A_closed
    (a b c d : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a b c d) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 0 1 1 0` | 4 | 1 of 4 cells wrong, 5,399 times | `bounce_halt_0` |
| `0 0 A> 1 1 0` | 6 | 1 of 4 cells wrong, 5,421 times | `rule_13` |
| `A> 0 0 1 0 1 1 1 0` | 11 | 1 of 7 cells wrong, 19,487 times | `bounce_halt_1` |
| `0 0 1 0 A> 1 1 1 0` | 15 | 1 of 7 cells wrong, 24,836 times | `rule_13` |
| `0 0 1 0 1 0 A> 1 1 1 1 0` | 28 | 1 of 10 cells wrong, 58 times | `rule_13` |
| `0 0 1 0 1 0 1 0 A> 1 1 1 1 1 0` | 45 | 1 of 13 cells wrong, 56 times | `rule_13` |
| `0 0 1 0 1 0 1 0 1 0 A> 1 1 1 1 1 1 0` | 66 | 1 of 16 cells wrong, 56 times | `rule_13` |
| `0 0 1 0 1 0 1 0 1 0 1 0 A> 1 1 1 1 1 1 1 0` | 91 | 1 of 19 cells wrong, 56 times | `rule_13` |

24 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m41](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m41) (4 files name this machine)

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1LD 1RC0RA 1LA1RE 0LA0LB 0RB1RF ---1RD](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 54,525,951 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 3,516 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^3,513 steps (trusted).
- DeepMind states a deeper reach (10^3,562).
- We have our own proved map: `lean/Model.lean` (state X(a,b,c) | Y(a,b,c) | Z(a,c), halts when Z(a, 2)).
