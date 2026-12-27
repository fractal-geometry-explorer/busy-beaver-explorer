# What others know about 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_HHH0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_HHH0LC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Counter6. Their stated simulation reach: 10^72,119 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC`
> (see <https://wiki.bbchallenge.org/wiki/Counter6>)
> (**Counter6**, `cryptid_11`, `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC`, `suspect_91`).
>
> Starting from the blank tape (`init []`), the trajectory reaches a closed system of 12 canonical
> configuration sub-families (`D7`, `D74`, `D75`, `D76`, `D77`, `D158`, `D160`, `D162`, `D230`,
> `D231`, `D294`, `D296`) unified into a single `TapePattern` `pat_A` with a 12-way parameter guard
> `cond_A`.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Base hub template:
> D_base(a, b, r) = 0^inf (11)^(a+1) D> (11)^(b+1) r
>
> Sub-families:
> D7(a, b)         = D_base(a, b, 1 0^inf)
> D74(a, b)        = D_base(a, b, 0101 0^inf)
> D75(a, b, c)     = D_base(a, b, 000 (00)^c 101 0^inf)
> D76(a, b, c)     = D_base(a, b, 0111 (11)^c 01 0^inf)
> D77(a, b, c, d)  = D_base(a, b, 000 (00)^c 111 (11)^d 01 0^inf)
> D158(a, b, c)    = D_base(a, b, 011 (11)^c 01 0^inf)
> D160(a, b, c)    = D_base(a, b, 0100 (00)^c 101 0^inf)
> D162(a, b, c, d) = D_base(a, b, 0100 (00)^c 111 (11)^d 01 0^inf)
> D230(a, b, c)    = D_base(a, b, 00 (00)^c 1 0^inf)
> D231(a, b, c, d) = D_base(a, b, 000 (00)^c 11 (11)^d 01 0^inf)
> D294(a, b, c)    = D_base(a, b, 01000 (00)^c 1 0^inf)
> D296(a, b, c, d) = D_base(a, b, 0100 (00)^c 11 (11)^d 01 0^inf)
>
> Left-shift rule (all 12 families X):
> X(a+1, b, ...)      -> X(a, b+1, ...)
>
> Boundary rules (a = 0):
> D7(0, b)            -> D77(0, 0, 0, b+1)
> D74(0, b)           -> D7(b+2, 0)
> D75(0, b, 0)        -> D158(b+1, 0, 0)
> D75(0, b, c+1)      -> D160(b+1, 0, c)
> D76(0, b, 0)        -> D75(0, 0, b+2)
> D76(0, b, c+1)      -> D77(0, 0, b+2, c)
> D77(0, b, 0, d)     -> D158(b+1, 0, d+1)
> D77(0, b, c+1, d)   -> D162(b+1, 0, c, d)
> D158(0, b, 0)       -> D230(0, 0, b+3)
> D158(0, b, c+1)     -> D231(0, 0, b+2, c)
> D160(0, b, 0)       -> D74(b+2, 0)
> D160(0, b, c+1)     -> D75(b+2, 0, c)
> D162(0, b, 0, d)    -> D76(b+2, 0, d)
> D162(0, b, c+1, d)  -> D77(b+2, 0, c, d)
> D230(0, b, 0)       -> Halt
> D230(0, b, 1)       -> D74(b+1, 0)
> D230(0, b, c+2)     -> D294(b+1, 0, c)
> D231(0, b, 0, d)    -> D76(b+1, 0, d)
> D231(0, b, c+1, d)  -> D296(b+1, 0, c, d)
> D294(0, b, c)       -> D230(b+2, 0, c)
> D296(0, b, 0, d)    -> D158(b+2, 0, d)
> D296(0, b, c+1, d)  -> D231(b+2, 0, c, d)
>
> Start: D7(0, 0), reached after 12 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> `HighLevelState` and `highLevelNext` collapse all 12 `State` families (`D7..D296`, up to 4
> counters) with zero recursive helpers into a single closed-form map over `D(p, x, d)` (`p : Bool`,
> `x d : ℕ`), where `D(false, x, d)` encodes `D76(0, x, d)` and `D(true, x, d)` encodes
> `D231(0, 0, x, d)`, starting from `D(true, 3, 1)`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_D7 0 0)
shift_A_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([11] ^ k) r)) (Cfg.headRight A (append ([11] ^ k) l) r)
shift_C_11_to_00
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([11] ^ k) l) (append [1] r)) (Cfg.headRight C l (append [1] (append ([00] ^ k) r)))
shift_D_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight D (append ([11] ^ k) (append [1] l)) (append [1] r)) (Cfg.headRight D (append [1] l) (append [1] (append ([11] ^ k) r)))
step_D_left
    (a b : ℕ) (r : tape) : ReachesPlus target (cfg_D_base (a + 1) b r) (cfg_D_base a (b + 1) r)
sweep_D_zero_to_A
    (b : ℕ) (r : tape) : ReachesPlus target (cfg_D_base 0 b r) (Cfg.headRight A (append ([11] ^ (b + 1)) (append [111] default)) r)
sweep_D_zero_to_A_top
    (b : ℕ) (r : tape) : ReachesPlus target (cfg_D_base 0 b r) (Cfg.headRight A (append [111] (append ([11] ^ (b + 1)) default)) r)
sweep_D_zero_010
    (b : ℕ) (r : tape) : ReachesPlus target (cfg_D_base 0 b (append [010] r)) (cfg_D_base (b + 2) 0 r)
sweep_D_zero_000
    (b : ℕ) (r : tape) : ReachesPlus target (cfg_D_base 0 b (append [000] r)) (cfg_D_base (b + 1) 0 (append [01] r))
sweep_D_zero_011
    (b : ℕ) (r : tape) : ReachesPlus target (cfg_D_base 0 b (append [011] r)) (cfg_D_base 0 0 (append [000] (append ([00] ^ (b + 2)) r)))
step_D7_zero
    (b : ℕ) : ReachesPlus target (cfg_D7 0 b) (cfg_D77 0 0 0 (b + 1))
step_D74_zero
    (b : ℕ) : ReachesPlus target (cfg_D74 0 b) (cfg_D7 (b + 2) 0)
step_D75_zero_zero
    (b : ℕ) : ReachesPlus target (cfg_D75 0 b 0) (cfg_D158 (b + 1) 0 0)
step_D75_zero_succ
    (b c : ℕ) : ReachesPlus target (cfg_D75 0 b (c + 1)) (cfg_D160 (b + 1) 0 c)
step_D76_zero_zero
    (b : ℕ) : ReachesPlus target (cfg_D76 0 b 0) (cfg_D75 0 0 (b + 2))
step_D76_zero_succ
    (b c : ℕ) : ReachesPlus target (cfg_D76 0 b (c + 1)) (cfg_D77 0 0 (b + 2) c)
step_D77_zero_zero
    (b d : ℕ) : ReachesPlus target (cfg_D77 0 b 0 d) (cfg_D158 (b + 1) 0 (d + 1))
step_D77_zero_succ
    (b c d : ℕ) : ReachesPlus target (cfg_D77 0 b (c + 1) d) (cfg_D162 (b + 1) 0 c d)
step_D158_zero_zero
    (b : ℕ) : ReachesPlus target (cfg_D158 0 b 0) (cfg_D230 0 0 (b + 3))
step_D158_zero_succ
    (b c : ℕ) : ReachesPlus target (cfg_D158 0 b (c + 1)) (cfg_D231 0 0 (b + 2) c)
step_D160_zero_zero
    (b : ℕ) : ReachesPlus target (cfg_D160 0 b 0) (cfg_D74 (b + 2) 0)
step_D160_zero_succ
    (b c : ℕ) : ReachesPlus target (cfg_D160 0 b (c + 1)) (cfg_D75 (b + 2) 0 c)
step_D162_zero_zero
    (b d : ℕ) : ReachesPlus target (cfg_D162 0 b 0 d) (cfg_D76 (b + 2) 0 d)
step_D162_zero_succ
    (b c d : ℕ) : ReachesPlus target (cfg_D162 0 b (c + 1) d) (cfg_D77 (b + 2) 0 c d)
step_D230_halt
    (b : ℕ) : ∃ cfg', ReachesPlus target (cfg_D230 0 b 0) cfg' ∧ (step target cfg').isNone
step_D230_zero_one
    (b : ℕ) : ReachesPlus target (cfg_D230 0 b 1) (cfg_D74 (b + 1) 0)
step_D230_zero_ge2
    (b c : ℕ) : ReachesPlus target (cfg_D230 0 b (c + 2)) (cfg_D294 (b + 1) 0 c)
step_D231_zero_zero
    (b d : ℕ) : ReachesPlus target (cfg_D231 0 b 0 d) (cfg_D76 (b + 1) 0 d)
step_D231_zero_succ
    (b c d : ℕ) : ReachesPlus target (cfg_D231 0 b (c + 1) d) (cfg_D296 (b + 1) 0 c d)
step_D294_zero
    (b c : ℕ) : ReachesPlus target (cfg_D294 0 b c) (cfg_D230 (b + 2) 0 c)
step_D296_zero_zero
    (b d : ℕ) : ReachesPlus target (cfg_D296 0 b 0 d) (cfg_D158 (b + 2) 0 d)
step_D296_zero_succ
    (b c d : ℕ) : ReachesPlus target (cfg_D296 0 b (c + 1) d) (cfg_D231 (b + 2) 0 c d)
step_some_state
    (s s' : State) (hnext : next s = some s') : ReachesPlus target (encode s) (encode s')
step_none_state
    (s : State) (hnext : next s = none) : ∃ cfg', ReachesPlus target (encode s) cfg' ∧ (step target cfg').isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 1 D> 1 1 0 0 1` | 13 | 1 of 7 cells wrong, 22 times; always the cell 4 to the right | `step_D230_halt`, `step_none_state` |
| `0 1 1 D> 1 1 1 1 0 0 1` | 15 | 1 of 9 cells wrong, 2 times; always the cell 5 to the right | `step_D230_halt`, `step_none_state` |
| `0 1 1 D> 1 1 1 1 1 1 0 0 1` | 17 | 2 of 11 cells wrong, 27,555 times | `step_D230_halt`, `step_none_state` |
| `0 1 1 D> 1 1 1 1 1 1 1 1 0 0 1` | 19 | 1 of 13 cells wrong, 20 times; always the cell 10 to the right | `step_D230_halt` |
| `0 1 1 D> 1 1 1 1 1 1 1 1 1 1 0 0 1` | 21 | 2 of 15 cells wrong, 27,516 times | `step_D230_halt` |
| `0 1 1 D> 1 1 1 1 1 1 1 1 1 1 1 1 0 0 1` | 23 | 1 of 17 cells wrong, 2 times; always the cell 10 to the right | `step_D230_halt`, `step_none_state` |
| `0 1 1 D> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0 1` | 25 | 1 of 19 cells wrong, 20 times | `step_D230_halt` |
| `0 1 1 D> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0 1` | 27 | 2 of 21 cells wrong, 27,453 times | `step_D230_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Epoch maps that halt when m runs out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 248](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L248): proved to halt together with `1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF`
- [verify/Eqv_v3.v, line 5643](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L5643): proved to halt together with `1LB0LD_0LC1LC_1RD0RF_0RE1RE_1LA0RB_---0RC`
- [verify/Eqv_v4.v, line 945](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v4.v#L945): proved to halt together with `1LB1LA_0LC1LC_1RD0RF_0RE1RE_1LA1RD_---0RC`

## Other repositories

- [rwst/bbchallenge: 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC) (4 files name this machine)
- [rwst/bbchallenge: 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/previous-work)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)
- [sligocki/busy-beaver: rust/src](https://github.com/sligocki/busy-beaver/tree/8c498b4/rust/src)

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid; near-identical behaviour to 16 related holdouts (mxdys, July 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB1RA 0RC1RC 1LD0LF 0LE1LE 1RA0LB ---0LC](https://wiki.bbchallenge.org/wiki/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC), [1RB1RA 0RC1RF 1LD--- 0LE1LE 1RA1LD 1LD0LF](https://wiki.bbchallenge.org/wiki/1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: One of (canonical) collection of 16 probviously halting tetrational cryptids
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 2,359,295 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 415,445 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^415,442 steps (trusted).
