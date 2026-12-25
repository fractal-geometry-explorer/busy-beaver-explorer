# What others know about 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_HHH0RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^1,261 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`.
>
> In the **Quadratic / Exponential Stack-Ladder** family, the machine reduces to a 5-mode (`BR`,
> `D0`, `CL`, `AL`, `C0`) asymmetric `(1, 2)`-separator stack system (`0`-separators on the left,
> `00`-separators on the right) closed across single-`1` vs multi-`1` block collapses.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 109 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack630
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack630 cfg₀
init_reaches_C0_zero_two
    ((init []) [target_tm]⊢⁺ cfg_C0 [(0, 0)] [(2, 0)])
step_B_one_any
    (X Z : tape) : (X {{B}}> (1 >> 1 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> X) {{B}}> (1 >> 1 >> Z))
step_B_one
    (X Z : tape) : ((1 >> X) {{B}}> (1 >> 1 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> X) {{B}}> (1 >> 1 >> Z))
step_B_absorb_end
    (X Z : tape) : (X {{B}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> X) {{B}}> Z)
absorb_B_single_zero_any
    (n : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : tape), ((encLeft L) {{B}}> (([1] ^ (n + 2)) +> (0 >> Z))) [target_tm]⊢⁺ ((encLeft ((1, 0) :: bumpN n L)) {{B}}> Z)
absorb_B_single_zero
    (n : ℕ) (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft (bumpHead L)) {{B}}> (([1] ^ (n + 2)) +> (0 >> Z))) [target_tm]⊢⁺ ((encLeft ((1, 0) :: bumpN (n + 1) L)) {{B}}> Z)
step_B_two
    (X Z : tape) : ((1 >> X) {{B}}> (1 >> 1 >> 1 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> 1 >> X) {{B}}> (1 >> 1 >> Z))
step_A_two
    (X Z : tape) : ((1 >> 1 >> X) <{{A}} Z) [target_tm]⊢⁺ (X <{{A}} (1 >> 1 >> Z))
roundtrip_A
    (m : ℕ) : ∀ (X Y : tape), ((1 >> X) {{B}}> (1 >> 1 >> (([1] ^ (2 * m)) +> (0 >> 0 >> Y)))) [target_tm]⊢⁺ (X <{{A}} (([1] ^ (2 * m)) +> (0 >> 0 >> 1 >> 1 >> 1 >> Y)))
step_BR_one
    (b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_BR L ((1, b) :: R')) [target_tm]⊢⁺ cfg_CL ((1, 0) :: L) (bumpHead R')
step_BR_two
    (b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_BR L ((2, b) :: R')) [target_tm]⊢⁺ cfg_CL ((0, 0) :: L) ((0, 0) :: R')
step_BR_add_three
    (d b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_BR L ((d + 3, b) :: R')) [target_tm]⊢⁺ cfg_AL ((1, 0) :: L) ((d, 0) :: R')
step_CL_nil
    (R : List (ℕ × ℕ)) : (cfg_CL [] R) [target_tm]⊢⁺ cfg_D0 [(0, 0)] R
step_CL_zero
    (b : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_CL ((0, b) :: L') R) [target_tm]⊢⁺ cfg_BR (bumpHead L') (bumpHead R)
step_CL_succ
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_CL ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L') (bumpHead R)
step_AL_zero
    (b : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_AL ((0, b) :: L') R) [target_tm]⊢⁺ cfg_C0 L' (bumpHead R)
step_AL_succ
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_AL ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L') (bumpHead R)
step_C0_one
    (b' : ℕ) (M' S : List (ℕ × ℕ)) : (cfg_C0 ((1, b') :: M') S) [target_tm]⊢⁺ cfg_C0 M' ((0, 0) :: S)
step_C0_nil
    (S : List (ℕ × ℕ)) : (cfg_C0 [] S) [target_tm]⊢⁺ cfg_D0 [(0, 0)] S
step_C0_zero_singleton
    (b' : ℕ) (S : List (ℕ × ℕ)) : (cfg_C0 [(0, b')] S) [target_tm]⊢⁺ cfg_BR [(1, 0), (0, 0)] S
step_C0_add_two
    (a'' b' : ℕ) (M' S : List (ℕ × ℕ)) : (cfg_C0 ((a'' + 2, b') :: M') S) [target_tm]⊢⁺ cfg_CL ((a'', b') :: M') ((0, 0) :: S)
step_BR_C0
    (d : ℕ) : ∀ (b : ℕ) (L R' : List (ℕ × ℕ)), (cfg_BR L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg_C0 (bumpN d L) (bumpN 3 R')
step_CL_even
    (k : ℕ) : ∀ (b : ℕ) (L' R : List (ℕ × ℕ)), (cfg_CL ((2 * k, b) :: L') R) [target_tm]⊢⁺ cfg_BR (bumpHead L') (bumpN (2 * k + 1) R)
step_CL_odd
    (k : ℕ) : ∀ (b : ℕ) (L' R : List (ℕ × ℕ)), (cfg_CL ((2 * k + 1, b) :: L') R) [target_tm]⊢⁺ cfg_C0 L' (bumpN (2 * k + 2) R)
step_C0_even
    (k b' : ℕ) (M' S : List (ℕ × ℕ)) : (cfg_C0 ((2 * k + 2, b') :: M') S) [target_tm]⊢⁺ cfg_C0 (bumpN (2 * k + 1) M') (bumpN 3 S)
step_C0_odd_add_three
    (k b' : ℕ) (M' S : List (ℕ × ℕ)) : (cfg_C0 ((2 * k + 3, b') :: M') S) [target_tm]⊢⁺ cfg_C0 M' ((2 * k + 2, 0) :: S)
step_C0_zero_raw
    (b' : ℕ) (M' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((0, b') :: M')) <{{C}} Z) [target_tm]⊢⁺ ((encLeft (bumpHead M')) <{{C}} (1 >> 0 >> Z))
step_CL_zero_raw
    (b : ℕ) (L' : List (ℕ × ℕ)) (Y : tape) : ((encLeft ((0, b) :: L')) <{{C}} Y) [target_tm]⊢⁺ ((encLeft (bumpHead L')) {{B}}> (1 >> Y))
step_CL_succ_raw
    (a b : ℕ) (L' : List (ℕ × ℕ)) (Y : tape) : ((encLeft ((a + 1, b) :: L')) <{{C}} Y) [target_tm]⊢⁺ ((encLeft ((a, b) :: L')) <{{A}} (1 >> Y))
step_AL_zero_raw
    (b : ℕ) (L' : List (ℕ × ℕ)) (Y : tape) : ((encLeft ((0, b) :: L')) <{{A}} Y) [target_tm]⊢⁺ ((0 >> encLeft L') <{{C}} (1 >> Y))
step_AL_succ_raw
    (a b : ℕ) (L' : List (ℕ × ℕ)) (Y : tape) : ((encLeft ((a + 1, b) :: L')) <{{A}} Y) [target_tm]⊢⁺ ((encLeft ((a, b) :: L')) <{{C}} (1 >> Y))
step_CL_even_raw
    (k : ℕ) : ∀ (b : ℕ) (L' : List (ℕ × ℕ)) (Y : tape), ((encLeft ((2 * k, b) :: L')) <{{C}} Y) [target_tm]⊢⁺ ((encLeft (bumpHead L')) {{B}}> (([1] ^ (2 * k + 1)) +> Y))
step_CL_odd_raw
    (k : ℕ) : ∀ (b : ℕ) (L' : List (ℕ × ℕ)) (Y : tape), ((encLeft ((2 * k + 1, b) :: L')) <{{C}} Y) [target_tm]⊢⁺ ((0 >> encLeft L') <{{C}} (([1] ^ (2 * k + 2)) +> Y))
step_C0_zero_even_raw
    (k b' b₂ : ℕ) (M'' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((0, b') :: (2 * k, b₂) :: M'')) <{{C}} Z) [target_tm]⊢⁺ ((0 >> encLeft M'') <{{C}} (([1] ^ (2 * k + 3)) +> (0 >> Z)))
step_C0_zero_odd_raw
    (k b' b₂ : ℕ) (M'' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((0, b') :: (2 * k + 1, b₂) :: M'')) <{{C}} Z) [target_tm]⊢⁺ ((encLeft ((1, 0) :: bumpN (2 * k + 3) M'')) {{B}}> Z)
step_C0_zero_odd
    (k b' b₂ : ℕ) (M'' S : List (ℕ × ℕ)) : (cfg_C0 ((0, b') :: (2 * k + 1, b₂) :: M'') S) [target_tm]⊢⁺ cfg_BR ((1, 0) :: bumpN (2 * k + 3) M'') S
step_C0_zero_empty_S
    (b' : ℕ) (M' : List (ℕ × ℕ)) : (cfg_C0 ((0, b') :: M') []) [target_tm]⊢⁺ cfg_BR (bumpHead M') []
step_C_triple_zero
    (X Z : tape) : ((0 >> 0 >> 0 >> X) <{{C}} Z) [target_tm]⊢⁺ ⟨some D, ⟨0, 0 >> 1 >> X, Z⟩⟩
step_C0_nil_raw
    (Z : tape) : ((0 >> encLeft []) <{{C}} Z) [target_tm]⊢⁺ ⟨some D, ⟨0, 0 >> encLeft [(0, 0)], Z⟩⟩
step_C0_zero_singleton_raw
    (b' : ℕ) (Z : tape) : ((0 >> encLeft [(0, b')]) <{{C}} Z) [target_tm]⊢⁺ ((encLeft [(1, 0), (0, 0)]) {{B}}> Z)
step_D0_sgl_two
    (W Y : tape) : (⟨some D, ⟨0, 0 >> W, 1 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((0 >> 0 >> 0 >> W) {{B}}> Y)
step_B_peel_one
    (X Y : tape) : (X {{B}}> (1 >> 1 >> 1 >> Y)) [target_tm]⊢⁺ ((1 >> X) {{B}}> (1 >> 1 >> Y))
step_BR_C0_zero_raw
    (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft L) {{B}}> (1 >> 1 >> 0 >> 0 >> Z)) [target_tm]⊢⁺ ((0 >> encLeft L) <{{C}} (([1] ^ 3) +> Z))
step_BR_C0_raw
    (d : ℕ) : ∀ (L : List (ℕ × ℕ)) (Z : tape), ((encLeft L) {{B}}> (([1] ^ (d + 2)) +> (0 >> 0 >> Z))) [target_tm]⊢⁺ ((0 >> encLeft (bumpN d L)) <{{C}} (([1] ^ 3) +> Z))
step_C0_one_raw
    (b' : ℕ) (M' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((1, b') :: M')) <{{C}} Z) [target_tm]⊢⁺ ((0 >> encLeft M') <{{C}} (1 >> 0 >> 0 >> Z))
step_C0_add_two_raw
    (a'' b' : ℕ) (M' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((a'' + 2, b') :: M')) <{{C}} Z) [target_tm]⊢⁺ ((encLeft ((a'', b') :: M')) <{{C}} (1 >> 0 >> 0 >> Z))
step_C0_odd_raw
    (k b' : ℕ) (M' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((2 * k + 1, b') :: M')) <{{C}} Z) [target_tm]⊢⁺ ((0 >> encLeft M') <{{C}} (([1] ^ (2 * k + 1)) +> (0 >> 0 >> Z)))
step_C0_even_raw
    (k b' : ℕ) (M' : List (ℕ × ℕ)) (Z : tape) : ((0 >> encLeft ((2 * k + 2, b') :: M')) <{{C}} Z) [target_tm]⊢⁺ ((0 >> encLeft (bumpN (2 * k + 1) M')) <{{C}} (([1] ^ 3) +> Z))
step_D0_dbl_zero_raw
    (L : List (ℕ × ℕ)) (Z : tape) : (⟨some D, ⟨0, 0 >> encLeft L, 1 >> 0 >> 0 >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some D, ⟨0, 0 >> encLeft (bumpN 2 L), (([1] ^ 1) +> Z)⟩⟩
step_D0_dbl_two_raw
    (L : List (ℕ × ℕ)) (Z : tape) : (⟨some D, ⟨0, 0 >> encLeft L, (([1] ^ 3) +> (0 >> 0 >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some D, ⟨0, 0 >> encLeft ((0, 0) :: L), (([1] ^ 3) +> Z)⟩⟩
step_D0_dbl_three_raw
    (L : List (ℕ × ℕ)) (Z : tape) : (⟨some D, ⟨0, 0 >> encLeft L, (([1] ^ 4) +> (0 >> 0 >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((encLeft ((1, 0) :: (0, 0) :: L)) {{B}}> (([1] ^ 3) +> Z))
step_D0_dbl_five_raw
    (L : List (ℕ × ℕ)) (Z : tape) : (⟨some D, ⟨0, 0 >> encLeft L, (([1] ^ 6) +> (0 >> 0 >> Z))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((encLeft ((1, 0) :: bumpHead L)) {{B}}> (([1] ^ 6) +> Z))
step_CL_zero_any
    (X Y : tape) : ((1 >> 0 >> X) <{{C}} Y) [target_tm]⊢⁺ ((1 >> X) {{B}}> (1 >> Y))
step_CL_succ_any
    (X Y : tape) : ((1 >> X) <{{C}} Y) [target_tm]⊢⁺ (X <{{A}} (1 >> Y))
step_AL_zero_any
    (X Y : tape) : ((1 >> 0 >> X) <{{A}} Y) [target_tm]⊢⁺ ((0 >> X) <{{C}} (1 >> Y))
step_AL_succ_any
    (X Y : tape) : ((1 >> X) <{{A}} Y) [target_tm]⊢⁺ (X <{{C}} (1 >> Y))
step_CL_even_any
    (k : ℕ) : ∀ (X Y : tape), (((([1] ^ (2 * k + 1)) +> (0 >> X)) <{{C}} Y)) [target_tm]⊢⁺ ((1 >> X) {{B}}> (([1] ^ (2 * k + 1)) +> Y))
step_CL_odd_any
    (k : ℕ) : ∀ (X Y : tape), (((([1] ^ (2 * k + 2)) +> (0 >> X)) <{{C}} Y)) [target_tm]⊢⁺ ((0 >> X) <{{C}} (([1] ^ (2 * k + 2)) +> Y))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 0` | 1 | 1 of 1 cells wrong, 24,964 times | `validStack630_halt_D0_nil` |
| `B> 1 0 0` | 2 | 1 of 2 cells wrong, 57,026 times | `validStack630_halt_BR_zero` |
| `D> 0 1 1 0 0` | 4 | 1 of 4 cells wrong, 40 times; always the cell 3 to the right | `validStack630_halt_D0_one` |
| `0 0 0 A> 1 1 0 0` | 9 | 1 of 6 cells wrong, 79 times | `validStack630_halt_AL_zero_zero` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The fold map reaches a halt": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: A 3/2 map (a,b) to (a-2,b+3) with a complete event model, not in Rocq. The open question is whether every state returns.
- Tracker: simulated to: 1.3e80 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^1,000,003 steps (trusted).
