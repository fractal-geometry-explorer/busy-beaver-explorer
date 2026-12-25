# What others know about 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LCHHH.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^49.2 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/multiplier.py`](../../tools/outside/counters/multiplier.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
step_init_9
    (init []) [target_tm]⊢⁺ cfg_R [] (1 >> default)
step_init_47
    (init []) [target_tm]⊢⁺ cfg_R [.L0] (0 >> 1 >> 0 >> 1 >> default)
step_init_nontrivial
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L0] (1 >> 0 >> 0 >> 0 >> 1 >> 0 >> 1 >> default)
step_R_0
    (l : List OdomTok) (r : tape) : (cfg_R l (0 >> r)) [target_tm]⊢⁺ cfg_L l (1 >> r)
step_R_11
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> r)) [target_tm]⊢⁺ cfg_L l (0 >> 0 >> r)
step_R_100
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_R_1010
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r
step_R_1011_to_D
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_D (.L0 :: l) r
step_D_1_halt
    (l : List OdomTok) (r : tape) : ∃ cfg_halt, ((cfg_D l (1 >> r)) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
step_D_00
    (l : List OdomTok) (r : tape) : (cfg_D l (0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R l (0 >> 0 >> r)
step_D_010
    (l : List OdomTok) (r : tape) : (cfg_D l (0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L4 :: l) r
step_D_011
    (l : List OdomTok) (r : tape) : (cfg_D l (0 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_D (.L4 :: l) r
step_R_blk_div
    (l : List OdomTok) (r : tape) : (cfg_R l ([1010100] +> r)) [target_tm]⊢⁺ cfg_R (.L3 :: l) r
step_L_nil
    (r : tape) : (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] (1 >> 0 >> r)
step_L_L0
    (l : List OdomTok) (r : tape) : (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r
step_L_L1
    (l : List OdomTok) (r : tape) : (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> r)
step_L_L4
    (l : List OdomTok) (r : tape) : (cfg_L (.L4 :: l) r) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_C_L2
    (l : List OdomTok) (r : tape) : ((encOdom (.L2 :: l)) <{{2}} r) [target_tm]⊢⁺ ((encOdom l) <{{2}} (0 >> 0 >> 0 >> r))
step_C_nil_0
    (r : tape) : ((encOdom []) <{{2}} (0 >> r)) [target_tm]⊢⁺ cfg_R [] (0 >> r)
step_C_L1_0
    (l : List OdomTok) (r : tape) : ((encOdom (.L1 :: l)) <{{2}} (0 >> r)) [target_tm]⊢⁺ cfg_R l (0 >> 0 >> 0 >> r)
step_C_L0_00
    (l : List OdomTok) (r : tape) : ((encOdom (.L0 :: l)) <{{2}} (0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L1 :: l) r
step_C_L4_0
    (l : List OdomTok) (r : tape) : ((encOdom (.L4 :: l)) <{{2}} (0 >> r)) [target_tm]⊢⁺ cfg_R l (1 >> 0 >> r)
step_C_L4_00
    (l : List OdomTok) (r : tape) : ((encOdom (.L4 :: l)) <{{2}} (0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
stepR1_sound
    {N : Nat} (ih : ∀ s, s.length ≤ N → StepOneSoundAt s) : ∀ q s, q + s.length ≤ N → match stepR1With stepOne q s with | .inl res => ∀ rest : List OdomTok, ∀ w : tape, (cfg_R (s ++ rest) (([0] ^ (3 * q + 1)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R (res ++ rest) w | .inr dr => dr ≠ [] ∧ (∀ w : tape, (cfg_R s (([0] ^ (3 * q + 1)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R [] (dr +> w)) ∧ ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : tape, (cfg_R (s ++ .L0 :: rest) (([0] ^ (3 * q + 1)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R (.L1 :: rest) (pfx +> w)
stepR2_sound
    {N : Nat} (ih : ∀ s, s.length ≤ N → StepOneSoundAt s) : ∀ q s, q + s.length ≤ N → match stepR2With stepOne q s with | .inl res => ∀ rest : List OdomTok, ∀ w : tape, (cfg_R (s ++ rest) (([0] ^ (3 * q + 2)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R (res ++ rest) w | .inr dr => dr ≠ [] ∧ (∀ w : tape, (cfg_R s (([0] ^ (3 * q + 2)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R [] (dr +> w)) ∧ ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : tape, (cfg_R (s ++ .L0 :: rest) (([0] ^ (3 * q + 2)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R (.L1 :: rest) (pfx +> w)
stepL2_sound
    {N : Nat} (ih : ∀ s, s.length ≤ N → StepOneSoundAt s) : ∀ rest m, m + rest.length ≤ N → match stepL2With stepOne m rest with | .inl res => ∀ rest_stk : List OdomTok, ∀ w : tape, ((encOdom (rest ++ rest_stk)) <{{2}} (([0] ^ (3 * m + 3)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R (res ++ rest_stk) w | .inr dr => dr ≠ [] ∧ (∀ w : tape, ((encOdom rest) <{{2}} (([0] ^ (3 * m + 3)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R [] (dr +> w)) ∧ ∃ pfx : List (Fin 2), ∀ rest_stk : List OdomTok, ∀ w : tape, ((encOdom (rest ++ .L0 :: rest_stk)) <{{2}} (([0] ^ (3 * m + 3)) +> (1 >> 0 >> w))) [target_tm]⊢⁺ cfg_R (.L1 :: rest_stk) (pfx +> w)
runHL_dec_append
    (u rest : List OdomTok) (w : tape) (h : cap u ≥ 1) : (cfg_L (u ++ rest) w) [target_tm]⊢⁺ cfg_R (dec u ++ rest) w
runHL_dec
    (stk : List OdomTok) (w : tape) (h : cap stk ≥ 1) : (cfg_L stk w) [target_tm]⊢⁺ cfg_R (dec stk) w
run_drain
    (stk : List OdomTok) (w : tape) (h : cap stk = 0) : (cfg_L stk w) [target_tm]⊢⁺ cfg_R [] (drain stk +> w)
drain_onto_L0
    (u : List OdomTok) (h : cap u = 0) : ∃ pfx : List (Fin 2), ∀ rest : List OdomTok, ∀ w : tape, (cfg_L (u ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (.L1 :: rest) (pfx +> w)
stepL_shield
    (u rest : List OdomTok) (w : tape) : (∃ w', (cfg_L (u ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (.L1 :: rest) w') ∨ (pot (dec u) < pot u ∧ (cfg_L (u ++ .L0 :: rest) w) [target_tm]⊢⁺ cfg_R (dec u ++ .L0 :: rest) w)
run_D
    ∀ (n : Nat) (rs : List (Fin 2)), trimLen rs ≤ n → ∀ (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok), (c [target_tm]⊢⁺ cfg_D (u ++ .L0 :: stk) (rs +> default)) → (∃ cfg', (c [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) ∨ ∃ (u' : List OdomTok) (out_xs : List (Fin 2)), trimLen out_xs ≤ trimLen rs ∧ (c [target_tm]⊢⁺ cfg_R (u' ++ .L0 :: stk) (out_xs +> default))
step_from_one
    (ys : List (Fin 2)) (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok) (hc : c [target_tm]⊢⁺ cfg_R (u ++ .L0 :: stk) ((1 :: ys) +> default)) : ShieldOutcome c stk ∨ ∃ (u' : List OdomTok) (out_xs : List (Fin 2)), trimLen out_xs + 2 ≤ trimLen (1 :: ys) ∧ (c [target_tm]⊢⁺ cfg_R (u' ++ .L0 :: stk) (out_xs +> default))
drain_zero
    ∀ (P : Nat) (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok), pot u ≤ P → (c [target_tm]⊢⁺ cfg_R (u ++ .L0 :: stk) default) → ShieldOutcome c stk
drain_shield
    ∀ (T : Nat) (xs : List (Fin 2)), trimLen xs ≤ T → ∀ (c : Cfg (Fin 2) (Fin 6)) (u stk : List OdomTok), (c [target_tm]⊢⁺ cfg_R (u ++ .L0 :: stk) (xs +> default)) → ShieldOutcome c stk
stepL_state_sound
    (l : List OdomTok) (w : tape) : (cfg_L l w) [target_tm]⊢⁺ cfg_R (stepL_state l w).1 (stepL_state l w).2
step_R_partition
    (l : List OdomTok) (w : tape) : (∃ t w', (cfg_R l w) [target_tm]⊢⁺ cfg_R (t :: l) w') ∨ (∃ w', (cfg_R l w) [target_tm]⊢⁺ cfg_L l w') ∨ (∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)
step_47_to_88
    (cfg_R [.L0] (0 >> 1 >> 0 >> 1 >> default)) [target_tm]⊢⁺ cfg_R [.L2, .L0] (0 >> 0 >> 1 >> default)
step_88_to_129
    (cfg_R [.L2, .L0] (0 >> 0 >> 1 >> default)) [target_tm]⊢⁺ cfg_R [.L0] (1 >> 0 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> default)
step_129_to_153
    (cfg_R [.L0] (1 >> 0 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> default)) [target_tm]⊢⁺ cfg_R [.L0, .L0] (1 >> 0 >> 0 >> 0 >> 1 >> 0 >> 1 >> default)
step_R_closed
    (l : List OdomTok) (w : tape) : ∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (IsInOdomSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 7,867,687 times | `step_D_1_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 1.0e14 steps

## Used here

- DeepMind's map ran here for 76,384 macro steps (400 seconds, 25 December 2026), no halt. That is more than 10^100.0 machine steps (`tools/outside/counters/runs.json`).
- Deepest run in our ledger: 10^100.0 steps (trusted).
