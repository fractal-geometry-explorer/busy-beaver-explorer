# What others know about 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_HHH1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_HHH1LB.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^99,528 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 41 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`
> (see <https://wiki.bbchallenge.org/wiki/1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB>)
> (`cryptid_13`, `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`, `suspect_84`).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$A(n, m) := 0^\infty\,(01)^{3n+2}\,\mathrm{A}{>}\,(01)^m\,0^\infty$$
> at $A(0, 0)$ in 22 steps, and every $A(n, m)$ advances in `ReachesPlus` either to another
> $A(n', m')$ or to a halting configuration (when $n = 2k$ and $m = 1$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> A(n, m) = 0^inf (01)^(3n+2) A> (01)^m 0^inf
>
> A(n, 0)      -> A(0, 3n+2)
> A(2k, 1)     -> Halt
> A(2k, m+2)   -> A(3k+1, m)
> A(2k+1, m+1) -> A(3k+2, m)
>
> Start: A(0, 0), reached after 22 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_A 0 0)
shift_AE
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([1] ^ (2 * k)) r)) (Cfg.headRight A (append ([10] ^ k) l) r)
sweep_D_to_A
    (p q : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight D (append ([10] ^ p) default) (append [0] (append ([1] ^ q) r))) (Cfg.headRight A default (append ([1] ^ (2 * p + q + 2)) r))
shift_A_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append ([10] ^ k) l) (append [00] r)) (Cfg.headRight A l (append [00] (append ([01] ^ k) r)))
inner_step
    (p m : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A default (append ([1] ^ (2 * (p + 2))) (append [0] (append ([1] ^ (m + 1)) r)))) (Cfg.headRight A default (append ([1] ^ (2 * (p + 1))) (append [0] (append ([1] ^ (m + 4)) r))))
inner_loop
    (j m : ℕ) (r : tape) : ReachesStar target (Cfg.headRight A default (append ([1] ^ (2 * (j + 1))) (append [0] (append ([1] ^ (m + 1)) r)))) (Cfg.headRight A default (append [11] (append [0] (append ([1] ^ (m + 3 * j + 1)) r))))
post_inner_turnaround
    (m : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A default (append [11] (append [0] (append ([1] ^ (m + 1)) r)))) (Cfg.headRight A default (append ([1] ^ (m + 4)) r))
prelude_even
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append ([10] ^ (6 * k + 2)) default) (append [010] r)) (Cfg.headRight A default (append ([1] ^ (2 * (6 * k + 1))) (append [0] (append ([1] ^ 4) (append [0] r)))))
phase2
    (r : tape) : ReachesPlus target (Cfg.headRight A default (append [000] r)) (Cfg.headRight A (append ([10] ^ (3 * 0 + 2)) default) (append [0] r))
step_A_reset
    (n : ℕ) : ReachesPlus target (cfg_A n 0) (cfg_A 0 (3 * n + 2))
step_A_even
    (k m : ℕ) : ReachesPlus target (cfg_A (2 * k) (m + 2)) (cfg_A (3 * k + 1) m)
step_A_odd
    (k m : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (m + 1)) (cfg_A (3 * k + 2) m)
step_A_halt
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_A (2 * k) 1) cfg' ∧ (step target cfg').isNone
step_A
    (n m : ℕ) : ∃ cfg', ReachesPlus target (cfg_A n m) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 1 0 1 A> 0 1 0 0` | 33 | 1 of 9 cells wrong, 6 times | `step_A_halt` |
| `000000000101010101010101 A> 0100` | 225 | 1 of 27 cells wrong, 3 times; always the cell 3 to the right | `step_A_halt` |
| `000000000000000101010101010101010101010101 A> 0100` | 561 | 1 of 45 cells wrong, 3 times | `step_A_halt` |
| `000000000000000000000101010101010101010101010101010101010101 A> 0100` | 1041 | 2 of 63 cells wrong, 21 times | `step_A_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [rwst/bbchallenge: 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB) (5 files name this machine)
- [rwst/bbchallenge: 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB/previous-work)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid (Racheline, July 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0RE 1LC1LD 0RA0LD 1LB0LA 1RF1RA ---1LB](https://wiki.bbchallenge.org/wiki/1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting tetrational cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 2,621,439 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 461,588 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^(1.9·10^21) steps (kernel).
- We have our own proved map: `lean/Macro.lean` (state (k, z), halts when k odd and z = 0).
