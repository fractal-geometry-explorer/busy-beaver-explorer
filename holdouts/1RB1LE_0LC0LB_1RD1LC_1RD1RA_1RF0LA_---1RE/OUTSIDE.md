# What others know about 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_HHH1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_HHH1RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^19,378 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, `IsCryptid`, and `IsValidAcceleration`
> proofs for the 6-state, 2-symbol Busy Beaver holdout `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`
> (bbchallenge `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE`, discovered by Racheline).
>
> Starting from the blank tape (`init []`), the trajectory enters the closed 2-pattern system
> `ps = [(pat_A, .true), (pat_Run, .true)]` at `A(2, 0, 1)` in 12 steps, where:
> $$A(a, c, d) := 0^\infty\,1^a\,\mathrm{A}{>}\,(10)^c\,1^{d+1}\,0^\infty, \qquad
>   \mathrm{Run}(a) := 0^\infty\,1^a\,\mathrm{D}{>}\,0^\infty.$$
>
> ## Collatz-like Acceleration Rules
>
> - `Run(a) -> Run(a + 1)`
> - `A(a + 2, c, d) -> A(a, c + 1, d)`
> - `A(0, c, 0) -> Halt`
> - `A(0, c, 1) -> A(2*c + 1, 0, 0)`
> - `A(0, c, d + 2) -> A(2*c + 1, 1, d)`
> - `A(1, 2*k, 0) -> Run(1)`
> - `A(1, 2*k + 1, 0) -> A(2, 0, 6*k + 7)`
> - `A(1, 2*k, 1) -> A(2, 0, 6*k + 6)`
> - `A(1, 2*k + 1, d + 1) -> A(6*k + 8, 0, d)`
> - `A(1, 2*k, d + 2) -> A(6*k + 7, 0, d)`

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesPlus target (init []) (encode start)
reachesStar_F_10
    ∀ (c n : ℕ) (L R : tape), ReachesStar target (Cfg.headRight F ([1] ^ n +> L) ([10] ^ c +> R)) (Cfg.headRight F ([1] ^ (n + 2 * c) +> L) R)
sweep_B_left
    ∀ (n : ℕ) (L R : tape), ReachesStar target (Cfg.headLeft B ([1] ^ n +> L) R) (Cfg.headLeft B L ([0] ^ n +> R))
sweep_D_right
    ∀ (n m : ℕ) (L R : tape), ReachesStar target (Cfg.headRight D ([1] ^ m +> L) ([0] ^ n +> R)) (Cfg.headRight D ([1] ^ (m + n) +> L) R)
sweep_C_left
    ∀ (n : ℕ) (L R : tape), ReachesStar target (Cfg.headLeft C ([1] ^ n +> L) R) (Cfg.headLeft C L ([1] ^ n +> R))
loop_0101_step
    (m : ℕ) (R : tape) : ReachesPlus target (Cfg.headRight A ([1] ^ m +> default) ([0101] +> R)) (Cfg.headRight A ([1] ^ (m + 6) +> default) R)
loop_0101
    ∀ (k m : ℕ) (R : tape), ReachesStar target (Cfg.headRight A ([1] ^ m +> default) ([0101] ^ k +> R)) (Cfg.headRight A ([1] ^ (m + 6 * k) +> default) R)
step_Run
    (a : ℕ) : ReachesPlus target (encode (.Run a)) (encode (.Run (a + 1)))
step_A_ge2
    (a c d : ℕ) : ReachesPlus target (encode (.A (a + 2) c d)) (encode (.A a (c + 1) d))
step_A0_to_F
    (c : ℕ) (R : tape) : ReachesPlus target (Cfg.headRight A default ([10] ^ c +> (1 >> R))) (Cfg.headRight F ([1] ^ (2 * c + 1) +> default) (1 >> R))
step_A0_c0_halt
    (c : ℕ) : ∃ cfg', ReachesPlus target (encode (.A 0 c 0)) cfg' ∧ (step target cfg').isNone
step_A0_c1
    (c : ℕ) : ReachesPlus target (encode (.A 0 c 1)) (encode (.A (2 * c + 1) 0 0))
step_A0_cd2
    (c d : ℕ) : ReachesPlus target (encode (.A 0 c (d + 2))) (encode (.A (2 * c + 1) 1 d))
step_A1_preamble
    (c d : ℕ) : ReachesPlus target (encode (.A 1 c d)) (Cfg.headRight A ([1] ^ 2 +> default) ([01] ^ (c + 1) +> ([1] ^ d +> default)))
end_odd_0
    (n : ℕ) : ReachesPlus target (Cfg.headRight A ([1] ^ (n + 1) +> default) default) (encode (.A 2 0 n))
end_even_tail_to_D
    (m : ℕ) (R : tape) : ReachesPlus target (Cfg.headRight A ([1] ^ m +> default) (0 >> (1 >> R))) (Cfg.headRight D ([1] ^ 1 +> default) ([0] ^ (m + 3) +> R))
step_A1_even_0
    (k : ℕ) : ReachesPlus target (encode (.A 1 (2 * k) 0)) (encode (.Run 1))
step_A1_odd_0
    (k : ℕ) : ReachesPlus target (encode (.A 1 (2 * k + 1) 0)) (encode (.A 2 0 (6 * k + 7)))
step_A1_even_1
    (k : ℕ) : ReachesPlus target (encode (.A 1 (2 * k) 1)) (encode (.A 2 0 (6 * k + 6)))
step_A1_even_d2
    (k d : ℕ) : ReachesPlus target (encode (.A 1 (2 * k) (d + 2))) (encode (.A (6 * k + 7) 0 d))
step_A1_odd_d1
    (k d : ℕ) : ReachesPlus target (encode (.A 1 (2 * k + 1) (d + 1))) (encode (.A (6 * k + 8) 0 d))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 A> 1 0 0` | 4 | 1 of 3 cells wrong, 20 times | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 0` | 6 | 1 of 5 cells wrong, 17 times | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 1 0 0` | 8 | 1 of 7 cells wrong, 15 times; always the cell 6 to the right | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 1 0 1 0 0` | 10 | 1 of 9 cells wrong, 15 times; always the cell 8 to the right | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 1 0 1 0 1 0 0` | 12 | 1 of 11 cells wrong, 15 times; always the cell 10 to the right | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 1 0 1 0 1 0 1 0 0` | 14 | 1 of 13 cells wrong, 15 times; always the cell 12 to the right | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0` | 16 | 1 of 15 cells wrong, 15 times; always the cell 14 to the right | `step_A0_c0_halt` |
| `0 A> 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0` | 18 | 1 of 17 cells wrong, 15 times; always the cell 16 to the right | `step_A0_c0_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Epoch maps that halt when m runs out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [rwst/bbchallenge: 1RB0RC_0LC0LB_0LD1LC_0LE1LA_0LF---_1RF1RA/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0RC_0LC0LB_0LD1LC_0LE1LA_0LF---_1RF1RA/previous-work)
- [rwst/bbchallenge: 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE) (4 files name this machine)
- [rwst/bbchallenge: 1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/previous-work)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m69](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m69) (3 files name this machine)

## Wiki and community tracker

- Wiki: **probviously decidable**, estimated 3/5 chance of becoming a translated cycler and 2/5 of halting (Racheline, July 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB1LE 0LC0LB 1RD1LC 1RD1RA 1RF0LA ---1RE](https://wiki.bbchallenge.org/wiki/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE), [1RB0RC 0LC0LB 0LD1LC 0LE1LA 0LF--- 1RF1RA](https://wiki.bbchallenge.org/wiki/1RB0RC_0LC0LB_0LD1LC_0LE1LA_0LF---_1RF1RA), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Tetrational cryptid (3/5 of becoming TC, 2/5 of halting), see source 2 for more exact chances and refinements, Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 285,212,671 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^(6·10^1,136) steps (kernel).
