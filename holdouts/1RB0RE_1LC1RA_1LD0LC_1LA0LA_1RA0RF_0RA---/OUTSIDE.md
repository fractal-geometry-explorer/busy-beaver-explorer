# What others know about 1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, added to its BB6 branch by the maintainer, commit 4414527): nonhalting. File: `verify/SOC5255Group.v`. Compiled here on 28 December 2026; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RAHHH.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^3,865 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
step_init_nontrivial
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L1, .L2, .L0] ([11010001] +> default)
step_R_0
    (l : List OdomTok) (r : zB) : (cfg_R l (0 >> r)) [target_tm]⊢⁺ cfg_L l (1 >> r)
step_R_10
    (l : List OdomTok) (r : zB) : (cfg_R l (1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_R_1100
    (l : List OdomTok) (r : zB) : (cfg_R l (1 >> 1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r
step_L_L0
    (l : List OdomTok) (r : zB) : (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r
step_L_L1
    (l : List OdomTok) (r : zB) : (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l (1 >> 1 >> 0 >> 0 >> r)
step_L_L2
    (l : List OdomTok) (r : zB) : (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l (0 >> 0 >> r)
step_L_nil
    (r : zB) : (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] (1 >> 1 >> 0 >> r)
runHL_dec
    (l : List OdomTok) (r : zB) (h : cap l ≥ 1) : (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r
run_drain
    (l : List OdomTok) (w : zB) (hcap : cap l = 0) : (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w)
stepL_state_sound
    (l : List OdomTok) (w : zB) : (cfg_L l w) [target_tm]⊢⁺ cfg_R (stepL_state l w).1 (stepL_state l w).2
step_R_partition
    (l : List OdomTok) (w : zB) (hguard : w.head = 0 ∨ (w.tail.head = 0 ∧ (w.tail.tail.head = 0 ∨ w.tail.tail.tail.head = 0))) : (∃ t w', (cfg_R l w) [target_tm]⊢⁺ cfg_R (t :: l) w') ∨ (∃ w', (cfg_R l w) [target_tm]⊢⁺ cfg_L l w') ∨ (∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)
runHL_dec_aux
    (n : Nat) : ∀ (l : List OdomTok) (r : zB), l.length ≤ n → cap l ≥ 1 → (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r
run_drain_aux
    (n : Nat) : ∀ (l : List OdomTok) (w : zB), l.length ≤ n → cap l = 0 → (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w)
step_R_closed
    (l : List OdomTok) (w : zB) (hguard : w.head = 0 ∨ (w.tail.head = 0 ∧ (w.tail.tail.head = 0 ∨ w.tail.tail.tail.head = 0))) : ∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (IsInOdomSystem cfg' ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One table, four starts. Token laws proved in Rocq for all sizes, with a theorem that any closed set gives nonhalting. No closed set found yet.
- Tracker: simulated to: 1e158 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^3,104,600 steps (native).
