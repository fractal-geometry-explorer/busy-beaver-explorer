# What others know about 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_HHH0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_HHH0LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^128,563 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`
> (see <https://wiki.bbchallenge.org/wiki/1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE>)
> (**cryptid_15**, `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE`, suspect_87).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(a, f, g, d) :=
>   0^\infty\,1^{a+1}\,\mathrm{C}{>}\,00\,1^{f+4}\,(01)^g\,1^3\,(01111)^d\,011\,0^\infty$$
> at $C(2, 0, 0, 0)$ in 118 steps, and every $C(a, f, g, d)$ advances in `ReachesPlus` either to
> another $C(a', f', g', d')$ or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(a, f, g, d) = 0^inf 1^{a+1} C> 00 1^{f+4} (01)^g 1^3 (01111)^d 011 0^inf
>
> C(a+2, f, g, d)  -> C(a, f+3, g, d)
> C(0, f, g+2, d)  -> C(f+3, 3, g, d)
> C(1, f, g+2, d)  -> C(f+4, 3, g, d)
> C(0, 2k, 0, d)   -> C(2, 0, k+2, d)
> C(0, 2k+1, 0, d) -> C(5, 0, k+1, d)
> C(0, 0, 1, d)    -> C(2, 0, 0, d+2)
> C(0, 2k+2, 1, d) -> C(5, 0, k, d+1)
> C(0, 2k+1, 1, d) -> C(2, 0, k+1, d+1)
> C(1, 2k, 0, d)   -> C(0, 0, k+3, d)
> C(1, 2k+1, 0, d) -> Halt
> C(1, 2k, 1, d)   -> Halt
> C(1, 2k+1, 1, d) -> C(0, 0, k+2, d+1)
>
> Start: C(2, 0, 0, 0), reached after 118 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Eliminating $a$ and $f$ reduces the 4-counter dynamics $C(a, f, g, d)$ to the 2-counter family
> $\{C_0(g, d), C_2(g, d), C_5(g, d)\}$ corresponding to $C(a_0, 0, g, d)$ with
> $a_0 \in \{0, 2, 5\}$, starting at $C_2(0, 0)$:
> - Every configuration drains $a$ modulo $2$ via
>   $C(a, f, g, d) \to^* C(a \bmod 2, f + 3\lfloor a / 2 \rfloor, g, d)$.
> - `scanG` collapses the entire $g \mapsto g - 2$ scan together with the interleaved parity drains
>   on $a$ until $g \in \{0, 1\}$, exiting directly to $C_0$, $C_2$, $C_5$, or halting (`none`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 2 0 0 0)
shift_E_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight E l (append ([1] ^ k) (append [1] r)))
sweep_E_left
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight E (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight E l (append [0] (append ([1] ^ (k + 1)) r)))
shift_E_right_011
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append [011] (append ([1] ^ k) r))) (Cfg.headRight E (append ([1] ^ k) l) (append [011] r))
sweep_E_right
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight E l (append [0] (append ([1] ^ (k + 2)) r))) (Cfg.headRight E (append [1] (append [0] (append ([1] ^ (k + 1)) l))) r)
sweep_E_right_01
    (k : ℕ) (l0 r : tape) : ReachesPlus target (Cfg.headRight E (append [1] (append [0] l0)) (append [0] (append ([1] ^ (k + 2)) r))) (Cfg.headRight E (append [1] (append [0] (append ([1] ^ (k + 2)) (append [0] l0)))) r)
shift_C_left_even
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([1] ^ (2 * k)) l) (append [1] r)) (Cfg.headRight C l (append [1] (append ([01] ^ k) r)))
sweep_C_bounce
    (m c : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ (c + 3)) (append [0] (append ([1] ^ m) default))) (append [00] r)) (Cfg.headRight C (append ([1] ^ (m + c + 1)) default) (append [00111] r))
shift_E_right_01111
    (d : ℕ) (l0 r : tape) : ReachesStar target (Cfg.headRight E (append [1] (append [0] l0)) (append ([01111] ^ d) r)) (Cfg.headRight E (append [1] (append [0] (append ([11110] ^ d) l0))) r)
shift_C_left_11110
    (d : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([11110] ^ d) l) (append [1] (append ([1] ^ 3) r))) (Cfg.headRight C l (append [1] (append ([1] ^ 3) (append ([01111] ^ d) r))))
bounce_E_to_C_d
    (d : ℕ) (l0 : tape) : ReachesPlus target (Cfg.headRight E (append [1] (append [0] l0)) (append ([01111] ^ d) (append [011] default))) (Cfg.headRight C l0 (append [1] (append ([1] ^ 3) (append ([01111] ^ d) (append [011] default)))))
rule_dec_a
    (a f g d : ℕ) : ReachesPlus target (cfg_C (a + 2) f g d) (cfg_C a (f + 3) g d)
step_C_a0_to_M
    (f g d : ℕ) : ReachesPlus target (cfg_C 0 f g d) (cfg_M 0 f g d)
step_C_a1_to_M
    (f g d : ℕ) : ReachesPlus target (cfg_C 1 f g d) (cfg_M 1 f g d)
step_M_g2
    (a f g d : ℕ) : ReachesPlus target (cfg_M a f (g + 2) d) (cfg_C (f + 3 + a) 3 g d)
step_M_g0
    (a f d : ℕ) : ReachesPlus target (cfg_M a f 0 d) (cfg_L a (f + 3) d)
step_M_g1
    (a f d : ℕ) : ReachesPlus target (cfg_M a f 1 d) (cfg_L a f (d + 1))
step_L_a1_odd
    (k d : ℕ) : ReachesPlus target (cfg_L 1 (2 * k + 1) d) (cfg_C 0 0 (k + 2) d)
step_L_a1_even_halt
    (k d : ℕ) : ∃ cfg', ReachesPlus target (cfg_L 1 (2 * k) d) cfg' ∧ (step target cfg').isNone
step_L_a0_odd
    (k d : ℕ) : ReachesPlus target (cfg_L 0 (2 * k + 1) d) (cfg_C 2 0 (k + 1) d)
step_L_a0_even_succ
    (j d : ℕ) : ReachesPlus target (cfg_L 0 (2 * (j + 1)) d) (cfg_C 5 0 j d)
step_L_a0_zero
    (d : ℕ) : ReachesPlus target (cfg_L 0 0 d) (cfg_C 2 0 0 (d + 1))
step_C_a0_g0_even
    (k d : ℕ) : ReachesPlus target (cfg_C 0 (2 * k) 0 d) (cfg_C 2 0 (k + 2) d)
step_C_a0_g0_odd
    (k d : ℕ) : ReachesPlus target (cfg_C 0 (2 * k + 1) 0 d) (cfg_C 5 0 (k + 1) d)
step_C_a0_g1_zero
    (d : ℕ) : ReachesPlus target (cfg_C 0 0 1 d) (cfg_C 2 0 0 (d + 2))
step_C_a0_g1_even_succ
    (j d : ℕ) : ReachesPlus target (cfg_C 0 (2 * (j + 1)) 1 d) (cfg_C 5 0 j (d + 1))
step_C_a0_g1_odd
    (k d : ℕ) : ReachesPlus target (cfg_C 0 (2 * k + 1) 1 d) (cfg_C 2 0 (k + 1) (d + 1))
step_C_a0_g2
    (f g d : ℕ) : ReachesPlus target (cfg_C 0 f (g + 2) d) (cfg_C (f + 3) 3 g d)
step_C_a1_g0_even
    (k d : ℕ) : ReachesPlus target (cfg_C 1 (2 * k) 0 d) (cfg_C 0 0 (k + 3) d)
step_C_a1_g0_odd_halt
    (k d : ℕ) : ∃ cfg', ReachesPlus target (cfg_C 1 (2 * k + 1) 0 d) cfg' ∧ (step target cfg').isNone
step_C_a1_g1_even_halt
    (k d : ℕ) : ∃ cfg', ReachesPlus target (cfg_C 1 (2 * k) 1 d) cfg' ∧ (step target cfg').isNone
step_C_a1_g1_odd
    (k d : ℕ) : ReachesPlus target (cfg_C 1 (2 * k + 1) 1 d) (cfg_C 0 0 (k + 2) (d + 1))
step_C_a1_g2
    (f g d : ℕ) : ReachesPlus target (cfg_C 1 f (g + 2) d) (cfg_C (f + 4) 3 g d)
step_C
    (a f g d : ℕ) : ∃ cfg', ReachesPlus target (cfg_C a f g d) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 1 0 1 1 1 1 C> 1` | 14 | 1 of 10 cells wrong, 2 times; always the cell 8 to the left | `step_L_a1_even_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 C> 1` | 16 | 1 of 12 cells wrong, 2 times; always the cell 10 to the left | `step_L_a1_even_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 C> 1` | 18 | 1 of 14 cells wrong, 2 times; always the cell 12 to the left | `step_L_a1_even_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 C> 1` | 20 | 1 of 16 cells wrong, 2 times; always the cell 14 to the left | `step_L_a1_even_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 C> 1` | 22 | 1 of 18 cells wrong, 3 times | `step_L_a1_even_halt` |
| `0 0 0 0 1 1 C> 0 0 1 1 1 1 1 1 1 1 0 1 1 0 0` | 86 | 3 of 20 cells wrong, 12 times | `step_C_a1_g0_odd_halt` |
| `0 0 1 1 1 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 C> 1` | 24 | 1 of 20 cells wrong, once; always the cell 18 to the left | `step_L_a1_even_halt` |
| `0 0 0 0 1 1 C> 0 0 1 1 1 1 0 1 1 1 1 0 1 1 0 0` | 84 | 4 of 21 cells wrong, 14 times | `step_C_a1_g1_even_halt` |

304 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Three- and four-counter budgets": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 25260](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L25260): proved to halt together with `1RB1LA_1LC0RE_1LF1LD_1RB0LC_1LB1RA_---0LA`
- [verify/Eqv_v3.v, line 8055](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8055): proved to halt together with `1LB1RA_1RC0LE_1RF1RD_0LA0RC_1RB1LA_---0RA`

## Other repositories

- [rwst/bbchallenge: 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE) (3 files name this machine)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m63](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m63)

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid (Racheline, November 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LC 1LC0RD 1LF1LA 1LB1RE 1RB1LE ---0LE](https://wiki.bbchallenge.org/wiki/1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE), [1RB1LA 1LC0RE 1LF1LD 0RA0LC 1LB1RA ---0LA](https://wiki.bbchallenge.org/wiki/1RB1LA_1LC0RE_1LF1LD_0RA0LC_1LB1RA_---0LA), [1RB1LA 1LC0RE 1LF1LD 1RB0LC 1LB1RA ---0LA](https://wiki.bbchallenge.org/wiki/1RB1LA_1LC0RE_1LF1LD_1RB0LC_1LB1RA_---0LA), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting tetrational cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 260,046,847 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^(10^120,394) steps (native).
- We have our own proved map: `lean/Map.lean` (state (a, b, c, k), halts when a = 1, c = 1, b even).
