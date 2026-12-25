# What others know about 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RAHHH.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^1,458 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/odometer.py`](../../tools/outside/counters/odometer.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> Formal `HasOdometerReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
step_init
    (init []) [target_tm]⊢⁺ cfg_R [] init_w0
step_init_nontrivial
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L2, .L0] default
step_R_0
    (l : List OdomTok) (r : tape) : (cfg_R l (0 >> r)) [target_tm]⊢⁺ cfg_L l (1 >> r)
step_R_100
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_R_11
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 1 >> r)) [target_tm]⊢⁺ cfg_L l (1 >> 0 >> r)
step_R_1010
    (l : List OdomTok) (r : tape) : (cfg_R l (1 >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r
step_L_L0
    (l : List OdomTok) (r : tape) : (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r
step_L_L1
    (l : List OdomTok) (r : tape) : (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> r)
step_L_L2
    (l : List OdomTok) (r : tape) : (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l (0 >> 1 >> 0 >> r)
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
step_R_10110_enter
    (stk : List OdomTok) (w : tape) : (cfg_R stk (1 >> 0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .A [] w
step_R_10111_halt
    (stk : List OdomTok) (w : tape) : ∃ cfg', ((cfg_R stk (1 >> 0 >> 1 >> 1 >> 1 >> w)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_LS_T0
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T0 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T1 :: u) w
step_LS_T1
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T1 :: u) w) [target_tm]⊢⁺ evalShield stk .L u ([1010] +> w)
step_LS_T2
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T2 :: u) w) [target_tm]⊢⁺ evalShield stk .L u ([010] +> w)
step_LS_T3
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T3 :: u) w) [target_tm]⊢⁺ evalShield stk .L u ([0010] +> w)
step_LS_T4
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T4 :: u) w) [target_tm]⊢⁺ evalShield stk .R (.T5 :: u) w
step_LS_T5
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .L (.T5 :: u) w) [target_tm]⊢⁺ evalShield stk .L u ([01010] +> w)
step_RS_0
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (0 >> w)) [target_tm]⊢⁺ evalShield stk .L u (1 >> w)
step_RS_11
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 1 >> w)) [target_tm]⊢⁺ evalShield stk .L u (1 >> 0 >> w)
step_RS_100
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 0 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T2 :: u) w
step_RS_1010
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T0 :: u) w
step_RS_10110
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .R u (1 >> 0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .A (.T0 :: u) w
step_AS_1
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (1 >> w)) [target_tm]⊢⁺ evalShield stk .L u (0 >> 0 >> w)
step_AS_000
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (0 >> 0 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T3 :: u) w
step_AS_010
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (0 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T3 :: u) w
step_AS_0010
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (0 >> 0 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .R (.T4 :: u) w
step_AS_0110
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .A (.T3 :: u) w
step_AS_00110
    (stk : List OdomTok) (u : List ShieldTok) (w : tape) : (evalShield stk .A u (0 >> 0 >> 1 >> 1 >> 0 >> w)) [target_tm]⊢⁺ evalShield stk .A (.T4 :: u) w
stepBuf_sound
    (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (buf : List (Fin 2)) (w : tape) : match stepBuf m u buf with | .exit _ => ShieldDone stk (evalShield stk m u (buf +> w)) | .halt => ShieldDone stk (evalShield stk m u (buf +> w)) | .need s' u' => evalShield stk m u (buf +> w) = evalShield stk s'.mode u' (s'.buf +> w) | .step m' u' buf' => (evalShield stk m u (buf +> w)) [target_tm]⊢⁺ evalShield stk m' u' (buf' +> w)
s12_on_default
    (stk : List OdomTok) (s : S12) (u : List ShieldTok) : ∃ u_end : List ShieldTok, (evalShield stk s.mode u (s.buf +> default) = evalShield stk .R u_end default ∨ (evalShield stk s.mode u (s.buf +> default)) [target_tm]⊢⁺ evalShield stk .R u_end default) ∧ (s = .R_nil → u_end = u) ∧ (s ≠ .R_nil → count45 u_end < count45 u + cred2 s)
reach_checkpoint
    (stk : List OdomTok) (m : ShieldMode) (u : List ShieldTok) (w : tape) : ShieldDone stk (evalShield stk m u w) ∨ ∃ u', evalShield stk m u w = evalShield stk .R u' default ∨ (evalShield stk m u w) [target_tm]⊢⁺ evalShield stk .R u' default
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
| `C> 1 0 1 1 1` | 4 | 1 of 4 cells wrong, 10,227,012 times | `step_R_10111_halt` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "A long P2 never carries through every counter level": already in our reduction. The shape is a tape 4 steps before the halt. Our theorems follow the halt much further back, to a +3 that carries through the whole counter, so the shape adds nothing.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v): the same table started in another state.
- [verify/Eqv_v2.v, line 25700](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L25700): proved to halt together with `1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LE_1RB---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 1.0e13 steps

## Used here

- DeepMind's map ran here for 20,733,952 macro steps (280 seconds, 25 December 2026), no halt. That is more than 10^1,579 machine steps (`tools/outside/counters/runs.json`).
- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^4,769 steps (trusted).
