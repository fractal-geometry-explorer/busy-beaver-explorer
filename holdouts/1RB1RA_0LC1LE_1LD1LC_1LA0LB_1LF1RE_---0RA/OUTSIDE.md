# What others know about 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^202,134 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`
> (see <https://wiki.bbchallenge.org/wiki/Antihydra>)
> (**Antihydra**).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$P(a, b, c) := 0^\infty\,1^a\,0\,1^b\,\mathrm{F}{>}\,1\,1^c\,0^\infty$$
> at $P(0, 3, 1)$ in 11 steps, and every $P(a, b, c)$ advances in `ReachesPlus` either to another
> $P(a', b', c')$ or to a halting configuration (when $a = 0$ and $b = 2$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> P(a, b, c) = 0^inf 1^a 0 1^b F> 1 1^c 0^inf
>
> P(a, b+3, c) -> P(a, b+1, c+3)
> P(0, 0, c)   -> P(0, c+3, 1)
> P(a+1, 0, c) -> P(0, a+c+7, 1)
> P(a, 1, c)   -> P(a+2, c+3, 1)
> P(0, 2, c)   -> Halt
> P(a+1, 2, c) -> P(a, c+4, 1)
>
> Start: P(0, 3, 1), reached after 11 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_P 0 3 1)
shift_A_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([1] ^ k) r)) (Cfg.headRight A (append ([1] ^ k) l) r)
shift_E_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([1] ^ k) r)) (Cfg.headRight E (append ([1] ^ k) l) r)
shift_C_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight C l (append [1] (append ([1] ^ k) r)))
sweep_C_0
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight C l (append [0] (append ([1] ^ (k + 1)) r)))
sweep_C_default
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ k) default) (append [1] r)) (Cfg.headRight C default (append [0] (append ([1] ^ (k + 1)) r)))
sweep_F_to_C
    (l : tape) (c : ℕ) : ReachesPlus target (Cfg.headRight F l (append [1] (append ([1] ^ c) default))) (Cfg.headRight C l (append [0] (append ([1] ^ (c + 1)) default)))
sweep_E_to_F
    (l : tape) (k : ℕ) : ReachesPlus target (Cfg.headRight E l (append ([1] ^ (k + 1)) default)) (Cfg.headRight F (append ([1] ^ k) l) (append [1] (append ([1] ^ 1) default)))
sweep_C_default_to_P
    (m : ℕ) : ReachesPlus target (Cfg.headRight C default (append [0] (append ([1] ^ m) default))) (cfg_P 0 (m + 2) 1)
step_P_b0_a0
    (c : ℕ) : ReachesPlus target (cfg_P 0 0 c) (cfg_P 0 (c + 3) 1)
step_P_b0_asucc
    (a c : ℕ) : ReachesPlus target (cfg_P (a + 1) 0 c) (cfg_P 0 (a + c + 7) 1)
sweep_B_0
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight B (append ([1] ^ a) default) (append [0] r)) (Cfg.headRight C default (append [0] (append ([1] ^ a) (append [0] r))))
step_P_b1
    (a c : ℕ) : ReachesPlus target (cfg_P a 1 c) (cfg_P (a + 2) (c + 3) 1)
step_P_b2_a0
    (c : ℕ) : ∃ cfg', ReachesPlus target (cfg_P 0 2 c) cfg' ∧ (step target cfg').isNone
step_P_b2_asucc
    (a c : ℕ) : ReachesPlus target (cfg_P (a + 1) 2 c) (cfg_P a (c + 4) 1)
step_P_b_ge3
    (a b c : ℕ) : ReachesPlus target (cfg_P a (b + 3) c) (cfg_P a (b + 1) (c + 3))
step_P
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_P a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 F> 1 0 0` | 8 | 1 of 6 cells wrong, once; always the cell 1 to the right | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 0 0` | 10 | 1 of 7 cells wrong, 2 times | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 1 0 0` | 12 | 2 of 8 cells wrong, once | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 1 1 0 0` | 14 | 2 of 9 cells wrong, once | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 1 1 1 0 0` | 16 | 1 of 10 cells wrong, once; always the cell 2 to the left | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 1 1 1 1 0 0` | 18 | 2 of 11 cells wrong, once | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 1 1 1 1 1 0 0` | 20 | 2 of 12 cells wrong, once | `step_P_b2_a0` |
| `0 0 1 1 F> 1 1 1 1 1 1 1 1 0 0` | 22 | 1 of 13 cells wrong, once; always the cell 3 to the left | `step_P_b2_a0` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Antihydra": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/AntiHydra.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/AntiHydra.v#L8): `Rhalt:  halts tm (E (n*2 + 3) 0)`

## Other repositories

- [rwst/bbchallenge: Antihydra](https://github.com/rwst/bbchallenge/tree/a9581b9/Antihydra)
- [rwst/bbchallenge: BusyLean](https://github.com/rwst/bbchallenge/tree/a9581b9/BusyLean) (2 files name this machine)
- [rwst/bbchallenge: BusyLean/BusyLean](https://github.com/rwst/bbchallenge/tree/a9581b9/BusyLean/BusyLean)
- [sligocki/busy-beaver: Machines](https://github.com/sligocki/busy-beaver/tree/8c498b4/Machines)
- [sligocki/busy-beaver: rust/src](https://github.com/sligocki/busy-beaver/tree/8c498b4/rust/src)

## Wiki and community tracker

- Wiki: **Antihydra**, Cryptid, probviously non-halting: a Collatz-like map (Hydra-type, n to floor(3n/2)) whose halting needs a random walk with steps +2/-1 to reach zero.
- Wiki pages that name it (export of 17 November 2026): [Antihydra](https://wiki.bbchallenge.org/wiki/Antihydra), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Antihydra. Part of Category 1
- Newer tracker: Antihydra, the best-known cryptid. Its halting is a Collatz-like question.

## Used here

- DeepMind's map ran here for 293,601,279 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^2,266,641,874 steps (native).
- We have our own proved map: `lean/Macro.lean` (state (p, a), halts when a even and p = 0).
