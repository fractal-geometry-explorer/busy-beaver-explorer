# What others know about 1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RD_1LC0LE_1RA0LB_1RBHHH_0LF0RC_0RA1LE.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^9.2 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`,
> a 5-mode (`CR_n_n`, `EL_00_0`, `BL_n_n`, `EL_0_n`, `AR_n_n`) `(1, 4)`-separator pair-stack
> (`dSym = 1, sSym = 0`), E1 sibling of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack504
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack504 cfg₀
step_AR_nil_1
    (K1 : List ℕ) (L : List (ℕ × ℕ)) : (tok_cfg .AR (1 :: K1) L []) [target_tm]⊢⁺ tok_cfg .EL K1 L [(0, 0)]
step_AR_nil_2
    (K1 : List ℕ) (L : List (ℕ × ℕ)) : (tok_cfg .AR (2 :: K1) L []) [target_tm]⊢⁺ tok_cfg .BL0 K1 L [(0, 0), (0, 0), (0, 0)]
step_AR_nil_ge3
    (kpp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) : (tok_cfg .AR ((kpp + 3) :: K1) L []) [target_tm]⊢⁺ tok_cfg .EL (1 :: (kpp + 1) :: K1) L [(0, 0)]
step_AR_0_0
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 0) : (tok_cfg .AR ((kp + 1) :: K1) L ((0, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (1 :: (kp + 1) :: K1) L Rp
step_AR_0_1
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 1) : (tok_cfg .AR ((kp + 1) :: K1) L ((0, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .EL ((kp + 1) :: K1) L (bumpHead Rp)
step_AR_0_2
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 2) : (tok_cfg .AR ((kp + 1) :: K1) L ((0, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .EL ((kp + 1) :: K1) L ((0, 0) :: Rp)
step_AR_0_3
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 3) : (tok_cfg .AR ((kp + 1) :: K1) L ((0, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .EL ((kp + 1) :: K1) L ((0, 1) :: Rp)
step_AR_1_0
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 0) : (tok_cfg .AR ((kp + 1) :: K1) L ((1, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (2 :: (kp + 1) :: K1) L Rp
step_AR_1_1
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 1) : (tok_cfg .AR ((kp + 1) :: K1) L ((1, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (1 :: 0 :: (kp + 1) :: K1) L (bumpHead Rp)
step_AR_1_2
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 2) : (tok_cfg .AR ((kp + 1) :: K1) L ((1, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .AR (1 :: 1 :: 0 :: (kp + 1) :: K1) L Rp
step_AR_1_3
    (kp : ℕ) (K1 : List ℕ) (L : List (ℕ × ℕ)) (b : ℕ) (Rp : List (ℕ × ℕ)) (hb : b % 4 = 3) : (tok_cfg .AR ((kp + 1) :: K1) L ((1, b) :: Rp)) [target_tm]⊢⁺ tok_cfg .BL0 ((kp + 1) :: K1) L ((0, 0) :: (0, 0) :: bumpHead Rp)
step_EL_0
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL (0 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 0) :: R)
step_EL_1
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_2 K1 L R
step_EL_2
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_2 K1 L (bumpHead R)
step_EL_3
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL (3 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 3) :: R)
step_EL_4
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL (4 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 3) :: R)
step_EL_ge5
    (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL ((kp + 5) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: kp :: K1) L ((0, 3) :: R)
step_EL0_2_0
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_2 (0 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 0) :: (0, 0) :: R)
step_EL0_2_1
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_2 (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_0 K1 L ((0, 2) :: R)
step_EL0_2_2
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_2 (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: 1 :: 0 :: 1 :: K1) L R
step_EL0_2_3
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_2 (3 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 1) :: (0, 2) :: R)
step_EL0_2_4
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_2 (4 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 1) :: (0, 2) :: R)
step_EL0_2_ge5
    (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_2 ((kp + 5) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: kp :: K1) L ((0, 1) :: (0, 2) :: R)
step_EL0_0_0
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_0 (0 :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: 0 :: K1) L R
step_EL0_0_1
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_0 (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL0_0 K1 L ((0, 0) :: R)
step_EL0_0_2
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_0 (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (2 :: 1 :: K1) L R
step_EL0_0_3
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_0 (3 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 1) :: (0, 0) :: R)
step_EL0_0_4
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_0 (4 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 1) :: (0, 0) :: R)
step_EL0_0_ge5
    (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .EL0_0 ((kp + 5) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: kp :: K1) L ((0, 1) :: (0, 0) :: R)
step_BL0_single_0
    (L R : List (ℕ × ℕ)) : (tok_cfg .BL0 [0] L R) [target_tm]⊢⁺ cfg_CR_n_n (bumpHead L) ((0, 0) :: R)
step_BL0_0_k2
    (k2 : ℕ) (K2 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .BL0 (0 :: k2 :: K2) L R) [target_tm]⊢⁺ tok_cfg .AR ((k2 + 2) :: K2) L R
step_BL0_1
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .BL0 (1 :: K1) L R) [target_tm]⊢⁺ tok_cfg .BL0 K1 L ((0, 0) :: R)
step_BL0_2
    (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .BL0 (2 :: K1) L R) [target_tm]⊢⁺ tok_cfg .EL K1 L ((0, 0) :: R)
step_BL0_ge3
    (kp : ℕ) (K1 : List ℕ) (L R : List (ℕ × ℕ)) : (tok_cfg .BL0 ((kp + 3) :: K1) L R) [target_tm]⊢⁺ tok_cfg .AR (1 :: 1 :: kp :: K1) L R
mode_EL_00_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL_00_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_EL_0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL_0_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BL_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeBL L) : ∃ cfg', ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CR_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeCR R) : ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
turnaround_CR_nil_R
    (L : List (ℕ × ℕ)) : (cfg_CR_n_n L []) [target_tm]⊢⁺ cfg_AR_n_n (bumpHead L) []
turnaround_BL_nil_L
    (R : List (ℕ × ℕ)) : (cfg_BL_n_n [] R) [target_tm]⊢⁺ cfg_CR_n_n [(0, 0)] R
turnaround_AR_nil_R
    (L : List (ℕ × ℕ)) : (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_BL_n_n L [(0, 0)]
mode_CR_ge1_halt
    (L : List (ℕ × ℕ)) (a b : ℕ) (Rp : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR_n_n L ((a + 1, b) :: Rp)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_BL_nil_ge1_halt
    (a b : ℕ) (Rp : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BL_n_n [] ((a + 1, b) :: Rp)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack504_CR_halts
    ValidStack504 (cfg_CR_n_n [] [(1, 0)]) ∧ ∃ cfg', ((cfg_CR_n_n [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack504_AR_halts
    ValidStack504 (cfg_AR_n_n [(0, 0)] [(2, 0)]) ∧ ∃ cfg', ((cfg_AR_n_n [(0, 0)] [(2, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack504_BL_nil_halts
    ValidStack504 (cfg_BL_n_n [] [(1, 0)]) ∧ ∃ cfg', ((cfg_BL_n_n [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AR_ge2_cons_halt
    (d c a b : ℕ) (L3 Rp : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n ((d, c) :: L3) ((a + 2, b) :: Rp)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack504_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack504 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack504 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 1` | 1 | 1 of 1 cells wrong, 226,724 times | `mode_CR_ge1_halt`, `counterexample_validStack504_CR_halts` |
| `C> 0 1 1` | 2 | 1 of 2 cells wrong, 49,652,722 times | `preimage_BL_nil_ge1_halt`, `counterexample_validStack504_BL_nil_halts` |
| `1 B> 1 1 1` | 4 | 1 of 3 cells wrong, 49,539,163 times | `mode_AR_ge2_cons_halt`, `counterexample_validStack504_AR_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "F10's halving map reaches a critical frame": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 11170](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L11170): proved to halt together with `1RB---_1LC0LE_1RD0LB_1RB1RA_0LF0RC_0RD1LE`
- [verify/Eqv_v3.v, line 10143](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L10143): proved to halt together with `1RB0RD_1LC0LE_1RA0LB_0LC---_0LF0RC_0RA1LE`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 1.1e21 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^57.0 steps (trusted).
