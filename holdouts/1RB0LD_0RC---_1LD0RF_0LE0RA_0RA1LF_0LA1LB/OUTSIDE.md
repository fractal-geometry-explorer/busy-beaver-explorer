# What others know about 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0LD_0RCHHH_1LD0RF_0LE0RA_0RA1LF_0LA1LB.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^1,036 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/odometer.py`](../../tools/outside/counters/odometer.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver machine
> `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` (macro-equivalent reflected holdout for
> `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---`, Beaver Math Olympiad Problem 11):
> - <https://wiki.bbchallenge.org/wiki/1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD--->
> - <https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad>
>
> The right half-tape encodes a mixed-radix base-`2`/`3` odometer stack over `L0 = [0, 0, 1, 0]`
> (`2c + 1`), `L1 = [1, 0, 1, 0]` (`2c`), and `L2 = [1, 1, 0]` (`⌊c / 3⌋`), while the left half-tape
> holds the active binary stream scanned from state `A` (`0 : Fin 6`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_nontrivial
    (init []) [target]⊢⁺ cfg_R [.L0, .L2, .L0] default
step_R_0
    (l : List OdomTok) (r : tape) : (cfg_R l (0 >> r)) [target]⊢⁺ cfg_L l (1 >> r)
step_R_100
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 0 >> r)) [target]⊢⁺ cfg_R (.L2 :: l) r
step_R_11
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> r)) [target]⊢⁺ cfg_L l (1 >> 0 >> r)
step_R_1010
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 0 >> r)) [target]⊢⁺ cfg_R (.L0 :: l) r
step_R_10110
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 1 >> 0 >> r)) [target]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> 1 >> r)
step_R_10111_halt
    (l : List OdomTok) (w : tape) : ∃ cfg_halt, ((cfg_R l (1 >> 0 >> 1 >> 1 >> 1 >> w)) [target]⊢⁺ cfg_halt) ∧ (step target cfg_halt).isNone
step_L_L0
    (l : List OdomTok) (r : tape) : (cfg_L (.L0 :: l) r) [target]⊢⁺ cfg_R (.L1 :: l) r
step_L_L1
    (l : List OdomTok) (r : tape) : (cfg_L (.L1 :: l) r) [target]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> r)
step_L_L2
    (l : List OdomTok) (r : tape) : (cfg_L (.L2 :: l) r) [target]⊢⁺ cfg_L l (0 >> 1 >> 0 >> r)
step_L_nil
    (r : tape) : (cfg_L [] r) [target]⊢⁺ cfg_R [] (1 >> 0 >> r)
runHL_dec
    (l : List OdomTok) (r : tape) (h : cap l ≥ 1) : (cfg_L l r) [target]⊢⁺ cfg_R (dec l) r
run_drain
    (l : List OdomTok) (w : tape) (hcap : cap l = 0) : (cfg_L l w) [target]⊢⁺ cfg_R [] (drain l +> w)
stepL_state_sound
    (l : List OdomTok) (w : tape) : (cfg_L l w) [target]⊢⁺ cfg_R (stepL_state l w).1 (stepL_state l w).2
nextOdom_step
    (s : List OdomTok × tape) : match nextOdom s with | some s' => (cfg_R s.1 s.2) [target]⊢⁺ cfg_R s'.1 s'.2 | none => ∃ cfg_halt, ((cfg_R s.1 s.2) [target]⊢⁺ cfg_halt) ∧ (step target cfg_halt).isNone
step_R_partition
    (l : List OdomTok) (w : tape) : (∃ t w', (cfg_R l w) [target]⊢⁺ cfg_R (t :: l) w') ∨ (∃ w', (cfg_R l w) [target]⊢⁺ cfg_L l w') ∨ (∃ cfg', ((cfg_R l w) [target]⊢⁺ cfg') ∧ (step target cfg').isNone)
runHL_dec_aux
    (n : ℕ) : ∀ (l : List OdomTok) (r : tape), l.length ≤ n → cap l ≥ 1 → (cfg_L l r) [target]⊢⁺ cfg_R (dec l) r
run_drain_aux
    (n : ℕ) : ∀ (l : List OdomTok) (w : tape), l.length ≤ n → cap l = 0 → (cfg_L l w) [target]⊢⁺ cfg_R [] (drain l +> w)
step_R_closed
    (l : List OdomTok) (w : tape) : ∃ cfg', ((cfg_R l w) [target]⊢⁺ cfg') ∧ (IsInOdomSystem cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 1 0 A> 1` | 4 | 1 of 4 cells wrong, 8,296,949 times | `step_R_10111_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No overflow stream reads 10111 before the room runs out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 7076](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L7076): proved to halt together with `1RB0LD_0LC0RE_1LA0RD_0RB0LC_1RC1RF_0LD---`
- [verify/Eqv_v3.v, line 5085](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L5085): proved to halt together with `1LB0RD_0LC---_1RD0LF_0RE0LD_0LA1RF_0RA1RB`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 4.4e12 steps

## Used here

- DeepMind's map ran here for 18,546,688 macro steps (280 seconds, 25 December 2026), no halt. That is more than 10^1,509 machine steps (`tools/outside/counters/runs.json`).
- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^1,509 steps (trusted).
