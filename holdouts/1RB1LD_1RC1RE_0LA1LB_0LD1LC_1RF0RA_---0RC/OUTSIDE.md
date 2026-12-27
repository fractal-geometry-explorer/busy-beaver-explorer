# What others know about 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_HHH0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_HHH0RC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^74,707 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 37 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC`
> (see <https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC>)
> (`cryptid_7`, `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC`, `suspect_90`).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$Q(a, c) := 0^\infty\,\mathrm{D}{>}\,(10)^a\,(110)^c\,11\,0^\infty$$
> at $Q(0, 0)$ in 4 steps, and every $Q(a, c)$ advances in `ReachesPlus` either to another
> $Q(a', c')$ or to a halting configuration (when $a \equiv 6 \pmod{9}$ and $c = 0$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> Q(a, c) = 0^inf D> (10)^a (110)^c 11 0^inf
>
> Q(3m, c+1)   -> Q(4m+3, c)
> Q(3m+1, c)   -> Q(3m, c+2)
> Q(3m+2, c)   -> Q(4m+4, c+1)
> Q(9k, 0)     -> Q(12k+3, 0)
> Q(9k+3, 0)   -> Q(12k+6, 1)
> Q(9k+6, 0)   -> Halt
>
> Start: Q(0, 0), reached after 4 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_Q 0 0)
shift_C_right
    (m : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append [11] l) (append ([10] ^ (3 * m)) r)) (Cfg.headRight C (append [11] (append ([111011] ^ m) l)) r)
shift_D_left
    (m : ℕ) (l u : tape) : ReachesStar target (Cfg.headRight D (append ([111011] ^ m) l) (append [1] u)) (Cfg.headRight D l (append ([10] ^ (3 * m)) (append [1] u)))
bounce_B
    (c : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight B l (append ([110] ^ c) (append [11] default))) (Cfg.headRight A l (append [10] (append ([110] ^ c) (append [11] default))))
enter_D_to_C_pow
    (k : ℕ) (u : tape) : ReachesPlus target (Cfg.headRight D default (append ([10] ^ k) (append [1] u))) (Cfg.headRight C (append [11] default) (append ([10] ^ k) (append [1] u)))
step_prefix_succ
    (m : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight D default (append ([10] ^ (3 * (m + 1))) (append [110] r))) (Cfg.headRight D default (append ([10] ^ (3 * m)) (append [110] (append ([10] ^ 4) r))))
drain_prefix
    (m : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight D default (append ([10] ^ (3 * m)) (append [110] r))) (Cfg.headRight D default (append ([10] ^ (4 * m + 3)) r))
step_Q_mod0_c_succ
    (m c : ℕ) : ReachesPlus target (cfg_Q (3 * m) (c + 1)) (cfg_Q (4 * m + 3) c)
step_Q_mod1
    (m c : ℕ) : ReachesPlus target (cfg_Q (3 * m + 1) c) (cfg_Q (3 * m) (c + 2))
step_Q_mod2_c0
    (m : ℕ) : ReachesPlus target (cfg_Q (3 * m + 2) 0) (cfg_Q (4 * m + 4) 1)
step_Q_mod2_c_succ
    (m c : ℕ) : ReachesPlus target (cfg_Q (3 * m + 2) (c + 1)) (cfg_Q (4 * m + 4) (c + 2))
step_Q_mod2
    (m c : ℕ) : ReachesPlus target (cfg_Q (3 * m + 2) c) (cfg_Q (4 * m + 4) (c + 1))
step_Q_mod0_c0_to_R
    (m : ℕ) : ReachesPlus target (cfg_Q (3 * m) 0) (cfg_R (4 * m + 2))
step_R_mod1_halt
    (j : ℕ) : ∃ cfg', ReachesPlus target (cfg_R (3 * j + 1)) cfg' ∧ (step target cfg').isNone
step_R_mod2
    (j : ℕ) : ReachesPlus target (cfg_R (3 * j + 2)) (cfg_Q (3 * j + 3) 0)
step_R_mod0
    (j : ℕ) : ReachesPlus target (cfg_R (3 * (j + 1))) (cfg_Q (3 * j + 3) 1)
step_Q_mod9_0
    (k : ℕ) : ReachesPlus target (cfg_Q (9 * k) 0) (cfg_Q (12 * k + 3) 0)
step_Q_mod9_3
    (k : ℕ) : ReachesPlus target (cfg_Q (9 * k + 3) 0) (cfg_Q (12 * k + 6) 1)
step_Q_mod9_6
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_Q (9 * k + 6) 0) cfg' ∧ (step target cfg').isNone
step_Q
    (a c : ℕ) : ∃ cfg', ReachesPlus target (cfg_Q a c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 D> 1 0 1 0 0` | 10 | 1 of 6 cells wrong, 11,703 times | `step_R_mod1_halt` |
| `0 0 D> 1 0 1 0 1 0 1 0 1 0 0` | 20 | 1 of 12 cells wrong, 11,676 times; always the cell 10 to the right | `step_R_mod1_halt` |
| `0 0 D> 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0` | 30 | 1 of 18 cells wrong, 11,652 times | `step_R_mod1_halt` |
| `0 0 D> 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0` | 40 | 1 of 24 cells wrong, 11,628 times; always the cell 22 to the right | `step_R_mod1_halt` |
| `0 0 0 0 0 0 0 0 0 D> 1 0 1 0 1 0 1 0 1 0 1 0 1 1 0 0` | 155 | 1 of 24 cells wrong, 25 times | `step_Q_mod9_6` |
| `00 D> 10101010101010101010101010100` | 50 | 1 of 30 cells wrong, 11,605 times; always the cell 28 to the right | `step_R_mod1_halt` |
| `00 D> 10101010101010101010101010101010100` | 60 | 1 of 36 cells wrong, 11,583 times | `step_R_mod1_halt` |
| `00 D> 10101010101010101010101010101010101010100` | 70 | 1 of 42 cells wrong, 11,561 times; always the cell 40 to the right | `step_R_mod1_halt` |

52 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.v#L6): `RInc1':  halts tm (S0 0 (m*3+1) 0)`
- [verify/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.v, line 168](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC.v#L168)

## Wiki and community tracker

- Wiki: **Antihydra-like**, Cryptid, probviously non-halting: a random walk of the Antihydra kind (mxdys, August 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB1LD 1RC1RE 0LA1LB 0LD1LC 1RF0RA ---0RC](https://wiki.bbchallenge.org/wiki/1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously nonhalting cryptid, similar to Antihydra
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 3,145,727 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 294,827 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^714,734,353 steps (native).
- We have our own proved map: `lean/Round.lean` (state (m, k), halts when m ≡ 2 (mod 3) and k = 0).
