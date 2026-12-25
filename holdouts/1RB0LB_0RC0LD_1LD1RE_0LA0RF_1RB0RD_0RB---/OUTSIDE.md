# What others know about 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RBHHH.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^357.3 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/odometer.py`](../../tools/outside/counters/odometer.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
step_init
    (init []) [target_tm]⊢⁺ cfg_R [] init_w0
step_init_nontrivial
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L0] (0 >> 1 >> 0 >> 1 >> default)
step_R_0
    (l : List OdomTok) (r : tape) : (cfg_R l (0 >> r)) [target_tm]⊢⁺ cfg_L l (1 >> r)
step_R_100
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_R_1010
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r
step_R_1011
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) (0 >> r)
step_R_110
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_R_11101_to_L
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢⁺ cfg_L (.L0 :: l) (0 >> r)
step_L_L0
    (l : List OdomTok) (r : tape) : (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r
step_R_11101
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢⁺ cfg_R (.L1 :: l) (0 >> r)
step_R_1111_halt
    (l : List OdomTok) (r : tape) : ∃ cfg_halt, ((cfg_R l (1 >> 1 >> 1 >> 1 >> r)) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
step_L_L1
    (l : List OdomTok) (r : tape) : (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> r)
step_L_L2
    (l : List OdomTok) (r : tape) : (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l (0 >> 0 >> 0 >> r)
step_L_nil
    (r : tape) : (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] (1 >> 0 >> r)
runHL_dec
    (l : List OdomTok) (r : tape) (h : cap l ≥ 1) : (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r
run_drain
    (l : List OdomTok) (w : tape) (hcap : cap l = 0) : (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w)
stepL_state_sound
    (l : List OdomTok) (w : tape) : (cfg_L l w) [target_tm]⊢⁺ cfg_R (stepL_state l w).1 (stepL_state l w).2
eq_or_plus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ = c₂ ∨ (c₁ [target_tm]⊢⁺ c₂)) (h₂ : c₂ = c₃ ∨ (c₂ [target_tm]⊢⁺ c₃)) : c₁ = c₃ ∨ (c₁ [target_tm]⊢⁺ c₃)
step_R_11100_enter
    (stk : List OdomTok) (w : tape) : (cfg_R stk (1 >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R [.T3] w
step_LS_T0
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T0 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T1 :: u) w
step_LS_T1
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T1 :: u) w) [target_tm]⊢⁺ evalShield stk .L u ([1010] +> w)
step_LS_T2
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T2 :: u) w) [target_tm]⊢⁺ evalShield stk .L u ([000] +> w)
step_LS_T3
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T3 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T4 :: u) w
step_LS_T4
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T4 :: u) w) [target_tm]⊢⁺ evalShield stk .A (.T2 :: u) w
step_RS_0
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (0 >> w)) [target_tm]⊢⁺ evalShield stk .L u (1 >> w)
step_RS_10
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .A u w
step_RS_110
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T2 :: u) w
step_RS_11100
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T3 :: u) w
step_RS_11101
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 1 >> 1 >> 0 >> 1 >> w)) [target_tm]⊢⁺ evalShield stk .L (.T0 :: u) (0 >> w)
step_AS_0
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T2 :: u) w
step_AS_10
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T0 :: u) w
step_AS_11
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (1 >> 1 >> w)) [target_tm]⊢⁺ evalShield stk .L (.T2 :: u) (1 >> w)
stepBuf_sound
    (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (buf : List (Fin 2)) (w : tape) : match stepBuf m u buf with | .exit _ => ShieldDone stk (evalShield stk m u (buf +> w)) | .halt => ShieldDone stk (evalShield stk m u (buf +> w)) | .need s' u' => evalShield stk m u (buf +> w) = evalShield stk s'.mode u' (s'.buf +> w) | .step m' u' buf' => (evalShield stk m u (buf +> w)) [target_tm]⊢⁺ evalShield stk m' u' (buf' +> w)
s7_on_default
    (stk : List OdomTok) (s : S7) (u : List ShieldTok) : ∃ u_end : List ShieldTok, (evalShield stk s.mode u (s.buf +> default) = evalShield stk .R u_end default ∨ (evalShield stk s.mode u (s.buf +> default)) [target_tm]⊢⁺ evalShield stk .R u_end default) ∧ (s = .R_nil → u_end = u) ∧ (s ≠ .R_nil → count34 u_end < count34 u + cred2 s)
reach_checkpoint
    (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (w : tape) : ShieldDone stk (evalShield stk m u w) ∨ ∃ u', evalShield stk m u w = evalShield stk .R u' default ∨ (evalShield stk m u w) [target_tm]⊢⁺ evalShield stk .R u' default
step_R_11100_shielded
    (stk : List OdomTok) (w : tape) : (∃ w', (cfg_R stk (1 >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ cfg_L stk w') ∨ (∃ cfg', ((cfg_R stk (1 >> 1 >> 1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)
step_R_partition
    (l : List OdomTok) (w : tape) : (∃ t w', (cfg_R l w) [target_tm]⊢⁺ cfg_R (t :: l) w') ∨ (∃ w', (cfg_R l w) [target_tm]⊢⁺ cfg_L l w') ∨ (∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone)
runHL_dec_aux
    (n : Nat) : ∀ (l : List OdomTok) (r : tape), l.length ≤ n → cap l ≥ 1 → (cfg_L l r) [target_tm]⊢⁺ cfg_R (dec l) r
run_drain_aux
    (n : Nat) : ∀ (l : List OdomTok) (w : tape), l.length ≤ n → cap l = 0 → (cfg_L l w) [target_tm]⊢⁺ cfg_R [] (drain l +> w)
step_R_closed
    (l : List OdomTok) (w : tape) : ∃ cfg', ((cfg_R l w) [target_tm]⊢⁺ cfg') ∧ (IsInOdomSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 1 1 1 1` | 3 | 1 of 3 cells wrong, 163 times; always the cell 2 to the right | `step_R_1111_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No round's cascade halts at the word's right end": already in our reduction. The shapes 1 1 1 and 1 1 1 1 at C are the word our visit law already names. They give no reason why the cascade misses the end of the word.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 8370](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L8370): proved to halt together with `1RB0RD_0RC0LD_1LD1RA_0LE0RF_1RB0LB_0RB---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Equal to Beaver Math Olympiad problem 10, a seven-rule carry system. The rules are proved in Rocq.
- Tracker: simulated to: 5.4e13 steps

## Used here

- DeepMind's map ran here for 42,471,424 macro steps (280 seconds, 25 December 2026), no halt. That is more than 10^737.0 machine steps (`tools/outside/counters/runs.json`).
- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^737.0 steps (trusted).
