# What others know about 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LDHHH.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^59.1 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/odometer.py`](../../tools/outside/counters/odometer.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> Formal `HasOdometerReduction` and `IsValidAcceleration` proofs for the 6-state, 2-symbol Busy Beaver
> holdout `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`.
>
> The left half-tape stores a mixed-radix odometer stack $L \in \{L_0, L_1, L_2\}^*$ with capacity
> $\mathrm{cap}([]) = 0$, $\mathrm{cap}(L_0 :: L) = 2\mathrm{cap}(L) + 1$,
> $\mathrm{cap}(L_1 :: L) = 2\mathrm{cap}(L)$, and
> $\mathrm{cap}(L_2 :: L) = \lfloor \mathrm{cap}(L)/2 \rfloor$,
> while the right half-tape holds a finite binary word $w \in \{0, 1\}^*$ padded with trailing zeros.
> Unlike `1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC---` (Beaver Math Olympiad Problem 10), reading prefix
> `1011` does not halt: instead it reflects into the odometer with `1000 :: w'`, leaving `111` as the
> sole halting prefix.
>
> Restricting to the empty-odometer Poincaré return section $L = []$ eliminates the mixed-radix
> odometer stack completely, yielding a pure binary-word transition system $W(w) := ([], w)$ starting
> at $W([])$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
step_init
    (init []) [target]⊢⁺ cfg_R [] default
init_reaches_nontrivial
    (init []) [target]⊢⁺ cfg_R [.L0, .L0] (0 >> 1 >> 0 >> 1 >> default)
step_R_0
    (l : List OdomTok) (r : tape) : (cfg_R l (0 >> r)) [target]⊢⁺ cfg_L l (1 >> r)
step_R_100
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 0 >> r)) [target]⊢⁺ cfg_R (.L2 :: l) r
step_R_110
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> 0 >> r)) [target]⊢⁺ cfg_R (.L2 :: l) r
step_R_1010
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 0 >> r)) [target]⊢⁺ cfg_R (.L0 :: l) r
step_R_1011
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 1 >> r)) [target]⊢⁺ cfg_L l (1 >> 0 >> 0 >> 0 >> r)
step_R_111_halt
    (l : List OdomTok) (r : tape) : ∃ cfg_halt, ((cfg_R l (1 >> 1 >> 1 >> r)) [target]⊢⁺ cfg_halt) ∧ (step target cfg_halt).isNone
step_L_L0
    (l : List OdomTok) (r : tape) : (cfg_L (.L0 :: l) r) [target]⊢⁺ cfg_R (.L1 :: l) r
step_L_L1
    (l : List OdomTok) (r : tape) : (cfg_L (.L1 :: l) r) [target]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> r)
step_L_L2
    (l : List OdomTok) (r : tape) : (cfg_L (.L2 :: l) r) [target]⊢⁺ cfg_L l (0 >> 0 >> 0 >> r)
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
next_step
    (s : State) : match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone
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
| `C> 1 1 1` | 3 | 1 of 2 cells wrong, 13,636,762 times | `step_R_111_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No round's cascade halts at the word's right end": already in our reduction. The shapes 1 1 1 and 1 1 1 1 at C are the word our visit law already names. They give no reason why the cascade misses the end of the word.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Equal to Beaver Math Olympiad problem 10, a seven-rule carry system. The rules are proved in Rocq.
- Tracker: simulated to: 1.1e12 steps

## Used here

- DeepMind's map ran here for 39,370,752 macro steps (280 seconds, 25 December 2026), no halt. That is more than 10^710.0 machine steps (`tools/outside/counters/runs.json`).
- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^710.0 steps (trusted).
