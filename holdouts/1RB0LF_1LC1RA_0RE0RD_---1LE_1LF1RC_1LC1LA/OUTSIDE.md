# What others know about 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^6,785 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: partial; hazard: $P(\text{halt}) \approx 10^{-294}$ after 1,253 cascades.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $a \ge 0$, $b \ge 1$:
>
> $$
> C(a, b) := 0^\infty \ \mathrm{E}{>} \ (10)^a \ 1^b \ 0^\infty.
> $$
>
> Starting from $C(0, 3)$ (reached after 7 steps from the blank tape), the machine follows the map
> $T$:
>
> $$
> T(C(a, b)) = \begin{cases}
>   C(2a+2, b-2a-2) & \text{if } b > 2a+2, \\
>   C(2, 2a+2) & \text{if } b = 1, \\
>   \text{Halt} & \text{if } b = 2, \\
>   C(\lfloor(6a+2k+2)/4\rfloor, (6a+2k+2) \bmod 4 + 1)
>     & \text{if } a \ge 1,\ b = 2k,\ 2 \le k \le a+1, \\
>   C(\lfloor(6a+2k+6)/4\rfloor, (6a+2k+6) \bmod 4 + 1)
>     & \text{if } a \ge 1,\ b = 2k+1,\ 1 \le k \le a.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential ($2^n$ cascade + base-$3/2$ underflow
> drain), shield partial (exact even-$c$ invariant).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 10^{-294}$ after 1,253 cascades
>
> *Simulated horizon:* 1,253 cascades (exact)
>
> *Why it is hard:* halting iff the $(3/2)^m$ underflow map lands in the target set
> $\lbrace 4\cdot2^n - n - 6 \rbrace$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_A 0 3)
shift_E_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([10] ^ k) r)) (Cfg.headRight E (append ([01] ^ k) l) r)
shift_B_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([10] ^ k) r)) (Cfg.headRight B (append ([11] ^ k) l) r)
shift_A_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft A (append ([11] ^ k) l) r) (Cfg.headLeft A l (append ([10] ^ k) r))
shift_F_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F (append [1] (append ([01] ^ k) l)) (append [0] r)) (Cfg.headRight F (append [1] l) (append [0] (append ([11] ^ k) r)))
step_A_one
    (a : ℕ) : ReachesPlus target (cfg_A a 1) (cfg_A 2 (2 * a + 2))
step_A_two
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a 2) cfg' ∧ (step target cfg').isNone
step_A_to_P
    (a d : ℕ) : ReachesPlus target (cfg_A a (d + 3)) (cfg_P a 0 (d + 3))
cfg_P_succ_ge2
    (k n p : ℕ) : ReachesPlus target (cfg_P (k + 1) n (p + 2)) (cfg_P k (n + 2) p)
cfg_P_succ_two
    (k n : ℕ) : ReachesPlus target (cfg_P (k + 1) n 2) (cfg_P k (n + 1) 1)
cfg_P_succ_one
    (k n : ℕ) : ReachesPlus target (cfg_P (k + 1) n 1) (cfg_P k (n + 1) 3)
cfg_P_zero_ge2
    (n p : ℕ) : ReachesPlus target (cfg_P 0 n (p + 2)) (cfg_A (n + 2) p)
cfg_P_zero_two
    (n : ℕ) : ReachesPlus target (cfg_P 0 n 2) (cfg_A (n + 1) 1)
cfg_P_zero_one
    (n : ℕ) : ReachesPlus target (cfg_P 0 n 1) (cfg_A (n + 1) 3)
step_P_closed
    (k n p : ℕ) (hp : p ≥ 1) : ∃ cfg', ReachesPlus target (cfg_P k n p) cfg' ∧ IsInPatternSet ps cfg'
step_A_closed
    (a b : ℕ) (hb : b ≥ 1) : ∃ cfg', ReachesPlus target (cfg_A a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1 1 0` | 2 | 1 of 2 cells wrong, 119 times | `step_A_two` |
| `E> 1 0 1 1 0` | 4 | 1 of 4 cells wrong, 106 times | `step_A_two` |
| `E> 1 0 1 0 1 1 0` | 6 | 1 of 6 cells wrong, 106 times | `step_A_two` |
| `E> 1 0 1 0 1 0 1 1 0` | 8 | 1 of 8 cells wrong, 92 times | `step_A_two` |
| `E> 1 0 1 0 1 0 1 0 1 1 0` | 10 | 1 of 10 cells wrong, 92 times | `step_A_two` |
| `E> 1 0 1 0 1 0 1 0 1 0 1 1 0` | 12 | 1 of 12 cells wrong, 92 times | `step_A_two` |
| `E> 1 0 1 0 1 0 1 0 1 0 1 0 1 1 0` | 14 | 1 of 14 cells wrong, 91 times | `step_A_two` |
| `E> 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 0` | 16 | 1 of 16 cells wrong, 79 times | `step_A_two` |

22 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m14](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m14) (3 files name this machine)

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB0LF 1LC1RA 0RE0RD ---1LE 1LF1RC 1LC1LA](https://wiki.bbchallenge.org/wiki/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 176,160,767 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 4,969 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20,000,000 steps (native).
- We have our own proved map: `lean/Reset.lean` (state z(t) | rs(d), halts when the set H: d+s+a+3 = 2^s·(a+3)).
