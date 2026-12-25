# What others know about 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0LC0RF_1RD1LC_0RA1LE_HHH0LD_1LF1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LC_0LC0RF_1RD1LC_0RA1LE_HHH0LD_1LF1LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^57,048 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA`
> (see <https://wiki.bbchallenge.org/wiki/1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA>)
> (cryptid_14 (`1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA`, suspect_56)).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$H(a, b, c) := 0^\infty\,1^a\,\mathrm{A}{>}\,1^b\,(01)^c\,0^\infty$$
> at $H(0, 0, 1)$ in 7 steps (and is already at $H(0, 0, 0)$ at step 0), and every $H(a, b, c)$
> advances in `ReachesPlus` either to another $H(a', b', c')$ or to a halting configuration (when
> $a = 0$, $c = 0$, and $b = 2k + 1$ is odd).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> H(a, b, c) = 0^inf 1^a A> 1^b (01)^c 0^inf
>
> H(0, 2k, 0)      -> H(0, 0, k+1)
> H(0, 2k+1, 0)    -> Halt
> H(0, b, 1)       -> H(b+2, 0, 1)
> H(0, b, d+2)     -> H(b+3, 0, d+1)
> H(a+1, 0, 0)     -> H(a+1, 0, 1)
> H(a+1, 0, 1)     -> H(a, 4, 0)
> H(a+1, 0, d+2)   -> H(a, 5, d)
> H(a+1, 1, 0)     -> H(a, 0, 1)
> H(1, 1, d+1)     -> H(2, 0, d+2)
> H(a+2, 1, d+1)   -> H(a, 4, d+1)
> H(a+1, 2, c)     -> H(a, 0, c+2)
> H(1, m+3, c)     -> H(m+4, 0, c+1)
> H(a+2, m+3, c)   -> H(a, m+6, c)
>
> Start: H(0, 0, 1), reached after 7 raw TM steps (from init [] = H(0, 0, 0))
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_H 0 0 1)
shift_C
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft C (append ([1] ^ k) l) r) (Cfg.headLeft C l (append ([1] ^ k) r))
shift_ABF
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append [01] (append ([1] ^ k) r))) (Cfg.headRight A (append ([1] ^ k) l) (append [01] r))
shift_ACD
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append [0] l) (append ([1] ^ k) r)) (Cfg.headRight A (append [0] (append ([1] ^ k) l)) r)
shift_DE
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight D (append ([11] ^ k) l) (append [1] r)) (Cfg.headRight D l (append [1] (append ([01] ^ k) r)))
rule_1
    (k : ℕ) : ReachesPlus target (cfg_H 0 (2 * k) 0) (cfg_H 0 0 (k + 1))
rule_2_halt
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_H 0 (2 * k + 1) 0) cfg' ∧ (step target cfg').isNone
rule_3
    (b : ℕ) : ReachesPlus target (cfg_H 0 b 1) (cfg_H (b + 2) 0 1)
rule_4
    (b d : ℕ) : ReachesPlus target (cfg_H 0 b (d + 2)) (cfg_H (b + 3) 0 (d + 1))
rule_5
    (a : ℕ) : ReachesPlus target (cfg_H (a + 1) 0 0) (cfg_H (a + 1) 0 1)
rule_6
    (a : ℕ) : ReachesPlus target (cfg_H (a + 1) 0 1) (cfg_H a 4 0)
rule_7
    (a d : ℕ) : ReachesPlus target (cfg_H (a + 1) 0 (d + 2)) (cfg_H a 5 d)
rule_8
    (a : ℕ) : ReachesPlus target (cfg_H (a + 1) 1 0) (cfg_H a 0 1)
rule_9
    (d : ℕ) : ReachesPlus target (cfg_H 1 1 (d + 1)) (cfg_H 2 0 (d + 2))
rule_10
    (a d : ℕ) : ReachesPlus target (cfg_H (a + 2) 1 (d + 1)) (cfg_H a 4 (d + 1))
rule_11
    (a c : ℕ) : ReachesPlus target (cfg_H (a + 1) 2 c) (cfg_H a 0 (c + 2))
rule_12
    (m c : ℕ) : ReachesPlus target (cfg_H 1 (m + 3) c) (cfg_H (m + 4) 0 (c + 1))
rule_13
    (a m c : ℕ) : ReachesPlus target (cfg_H (a + 2) (m + 3) c) (cfg_H a (m + 6) c)
step_H
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_H a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 A> 1 0 0` | 10 | 1 of 4 cells wrong, 4 times; always the cell 2 to the left | `rule_2_halt` |
| `0 0 A> 1 1 1 0 0` | 18 | 1 of 6 cells wrong, 4 times; always the cell 2 to the left | `rule_2_halt` |
| `0 0 A> 1 1 1 1 1 0 0` | 26 | 1 of 8 cells wrong, 4 times; always the cell 2 to the left | `rule_2_halt` |
| `0 0 A> 1 1 1 1 1 1 1 0 0` | 34 | 1 of 10 cells wrong, 8 times | `rule_2_halt` |
| `0 0 A> 1 1 1 1 1 1 1 1 1 0 0` | 42 | 1 of 12 cells wrong, 5 times | `rule_2_halt` |
| `0 0 A> 1 1 1 1 1 1 1 1 1 1 1 0 0` | 50 | 1 of 14 cells wrong, 4 times | `rule_2_halt` |
| `0 0 A> 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0` | 58 | 1 of 16 cells wrong, 3 times; always the cell 2 to the left | `rule_2_halt` |
| `0 0 A> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0` | 66 | 1 of 18 cells wrong, 3 times; always the cell 2 to the left | `rule_2_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Three- and four-counter budgets": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid (Racheline, July 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LC 0LC0RF 1RD1LC 0RA1LE ---0LD 1LF1LA](https://wiki.bbchallenge.org/wiki/1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting tetrational cryptid, Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 159,383,551 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^136,781 steps (trusted).
- We have our own proved map: `lean/Map.lean` (state (a, b, c), halts when a = 2, c = 0, b odd).
