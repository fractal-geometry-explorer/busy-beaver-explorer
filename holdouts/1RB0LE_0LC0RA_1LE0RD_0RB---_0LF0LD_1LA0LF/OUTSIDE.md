# What others know about 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0LE_0LC0RA_1LE0RD_0RBHHH_0LF0LD_1LA0LF.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Mixed-Radix & Base-2 Odometer-Word. Their stated simulation reach: 10^762.6 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/odometer.py`](../../tools/outside/counters/odometer.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
step_init
    (init []) [target_tm]⊢⁺ cfg_R [] init_w0
step_init_nontrivial
    (init []) [target_tm]⊢⁺ cfg_R [.L0, .L0] (0 >> 1 >> 0 >> 1 >> default)
zSm
    {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (tm : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [tm]⊢ c₂) : c₁ [tm]⊢^{1} c₂
zMa
    {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (tm : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : Nat) : multiStep tm c₁ (n + m) = (multiStep tm c₁ n).bind (fun c₂ => multiStep tm c₂ m)
step_R_0
    (l : List OdomTok) (r : zB) : (cfg_R l (0 >> r)) [target_tm]⊢⁺ cfg_L l (1 >> r)
step_R_100
    (l : List OdomTok) (r : zB) : (cfg_R l (1 >> 0 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L2 :: l) r
step_R_1010
    (l : List OdomTok) (r : zB) : (cfg_R l (1 >> 0 >> 1 >> 0 >> r)) [target_tm]⊢⁺ cfg_R (.L0 :: l) r
step_L_L0
    (l : List OdomTok) (r : zB) : (cfg_L (.L0 :: l) r) [target_tm]⊢⁺ cfg_R (.L1 :: l) r
step_L_L1
    (l : List OdomTok) (r : zB) : (cfg_L (.L1 :: l) r) [target_tm]⊢⁺ cfg_L l (1 >> 0 >> 1 >> 0 >> r)
step_L_L2
    (l : List OdomTok) (r : zB) : (cfg_L (.L2 :: l) r) [target_tm]⊢⁺ cfg_L l (0 >> 0 >> 0 >> r)
step_L_nil
    (r : zB) : (cfg_L [] r) [target_tm]⊢⁺ cfg_R [] (1 >> 0 >> r)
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

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Long45.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Long45.v#L9): `f_spec:  match f c with | Some c' => decode b c -[machine b]->+ decode b c' | None => halts (machine b) (decode b c) end`
- [verify/Eqv_v2.v, line 3290](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L3290): proved to halt together with `1LB0RF_0LC0LF_1LD0LC_1RE0LB_0LA0RD_0RE---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: A doubling counter on words.
- Tracker: simulated to: 1.0e36 steps

## Used here

- DeepMind's map ran here for 105,381,888 macro steps (280 seconds, 25 December 2026), no halt. That is more than 10^897.0 machine steps (`tools/outside/counters/runs.json`).
- Deepest run in our ledger: 10^284,283 steps (trusted).
