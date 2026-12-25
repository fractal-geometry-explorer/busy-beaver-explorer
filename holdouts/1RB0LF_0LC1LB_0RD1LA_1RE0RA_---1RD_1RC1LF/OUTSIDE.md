# What others know about 1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LF_0LC1LB_0RD1LA_1RE0RA_HHH1RD_1RC1LF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^23.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`.
>
> In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 4-mode (`BL`, `AL`,
> `DL`, `DR`) single-zero-separated `1`-run digit-stack system in 1 raw step, protected by an
> odd-bottom-sentinel invariant (`HasOddSentinel`) blocking halting branches.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_AL
    (init []) [target_tm]⊢⁺ (cfg_AL [] [0])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
b_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{B}} r) [target_tm]⊢* (l <{{B}} (([1] ^ k) +> r))
f_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{F}} r) [target_tm]⊢* (l <{{F}} (([1] ^ k) +> r))
rule_BL_nil
    (R : List ℕ) : (cfg_BL [] R) [target_tm]⊢⁺ (cfg_DL [] R)
rule_BL_singleton
    (R : List ℕ) (a : ℕ) : (cfg_BL [a] R) [target_tm]⊢⁺ (cfg_DL [] (bumpHeadN a R))
rule_AL_nil_nil
    (cfg_AL [] []) [target_tm]⊢⁺ (cfg_BL [0] [0])
rule_AL_zero_nil
    (L : List ℕ) : ((cfg_AL (0 :: L) []) [target_tm]⊢⁺ (cfg_Halt (0 :: bumpHead L))) ∧ (step target_tm (cfg_Halt (0 :: bumpHead L))).isNone
rule_AL_zero_zero_nil
    (L : List ℕ) : (cfg_AL (0 :: L) [0]) [target_tm]⊢⁺ (cfg_DL (0 :: bumpHead L) [])
rule_AL_zero_add_one
    (L R : List ℕ) (d : ℕ) : (cfg_AL (0 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_DL (0 :: bumpHead L) (d :: R))
rule_AL_add_one
    (L R : List ℕ) (a : ℕ) : (cfg_AL ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_AL (bumpHead L) (a :: R))
rule_DL_nil_nil
    ((cfg_DL [] []) [target_tm]⊢⁺ (cfg_Halt [0])) ∧ (step target_tm (cfg_Halt [0])).isNone
rule_DR_nil
    (L : List ℕ) : ((cfg_DR L []) [target_tm]⊢⁺ (cfg_Halt (bumpHead (bumpHead L)))) ∧ (step target_tm (cfg_Halt (bumpHead (bumpHead L)))).isNone
rule_DR_zero_nil
    (L : List ℕ) : ((cfg_DR L [0]) [target_tm]⊢⁺ (cfg_Halt (bumpHead (bumpHead L)))) ∧ (step target_tm (cfg_Halt (bumpHead (bumpHead L)))).isNone
rule_DR_one_nil
    (L : List ℕ) : (cfg_DR L [1]) [target_tm]⊢⁺ (cfg_BL (bumpHead (bumpHead L)) [0])
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_DL_even_shift
    (L R : List ℕ) (a d k : ℕ) : (cfg_DL (a :: L) ((2 * k + d) :: R)) [target_tm]⊢* (cfg_DL (List.replicate k 0 ++ (a :: L)) (d :: R))
rule_DR_zeros_all
    (L R : List ℕ) (a e k : ℕ) : (cfg_DR (a :: L) (List.replicate k 0 ++ (e :: R))) [target_tm]⊢* (cfg_DR ((a + 2 * k) :: L) (e :: R))
turnaround_DL_odd_nil
    (L : List ℕ) (a k : ℕ) : (cfg_DL (a :: L) [2 * (k + 1) + 1]) [target_tm]⊢⁺ (cfg_BL (1 :: 0 :: List.replicate k 0 ++ (a :: L)) [])
rule_AL_add_one_all
    (L R M : List ℕ) (a : ℕ) : (cfg_AL ((a + 1) :: (M ++ L)) R) [target_tm]⊢* (cfg_AL (bumpHead L) (M.reverse ++ a :: R))
rule_DR_even_unified
    (L : List ℕ) (c next : ℕ) (R' : List ℕ) (a : ℕ) : (cfg_DR (a :: L) ((2 * c) :: next :: R')) [target_tm]⊢⁺ (cfg_DR (List.replicate c 0 ++ (a + 2) :: L) (next :: R'))
rule_DR_block_step
    (L : List ℕ) (k d next : ℕ) (R' : List ℕ) (a : ℕ) : (cfg_DR (a :: L) (blockB (k + 1) d ++ (next :: R'))) [target_tm]⊢⁺ (cfg_DR ((2 * d) :: List.replicate k 0 ++ (a + 2) :: L) (next :: R'))
rule_DR_block_chain
    (bs : List (ℕ × ℕ)) (a : ℕ) (L : List ℕ) (next : ℕ) (R' : List ℕ) : (cfg_DR (a :: L) (concatBlocks bs (next :: R'))) [target_tm]⊢* (cfg_DR (drSweepLeft bs a L) (next :: R'))
turnaround_DR_three_nil
    (L : List ℕ) (a : ℕ) : (cfg_DR (a :: L) [3]) [target_tm]⊢⁺ (cfg_BL (1 :: (a + 2) :: L) [])
turnaround_DR_odd_ge_five
    (L : List ℕ) (a k : ℕ) : (cfg_DR (a :: L) [2 * (k + 1) + 3]) [target_tm]⊢⁺ (cfg_BL (1 :: 0 :: List.replicate k 0 ++ (a + 2) :: L) [])
turnaround_DR_one_even_zero
    (L : List ℕ) (c : ℕ) : (cfg_DR ((2 * c) :: 0 :: L) [1]) [target_tm]⊢⁺ (cfg_BL (bumpHead L) [0, 2 * c + 3])
turnaround_DR_one_even_succ
    (L : List ℕ) (c b : ℕ) : (cfg_DR ((2 * c) :: (b + 1) :: L) [1]) [target_tm]⊢⁺ (cfg_AL (b :: L) [0, 2 * c + 3])
head_BL_one_even
    (L : List ℕ) (c : ℕ) : (cfg_BL (1 :: (2 * c + 2) :: L) []) [target_tm]⊢⁺ (cfg_AL ((2 * c + 1) :: L) [01])
head_BL_one_zero_zero_even
    (L : List ℕ) (c : ℕ) : (cfg_BL (1 :: 0 :: 0 :: (2 * c + 2) :: L) []) [target_tm]⊢⁺ (cfg_AL ((2 * c + 1) :: L) [0, 2, 1])
validStack674_dl_step
    (L R : List ℕ) (h : (L = [] ∧ R ≠ []) ∨ (L ≠ [] ∧ R ≠ [0])) : ∃ m' L' R', (cfg_DL L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')
validStack674_nonhalting_step
    (m : StackMode) (L R : List ℕ) (h : ValidStack674 m L R) : ∃ m' L' R', (evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')
counterexample_BL_0_sentinel_one_halts
    HasOddSentinel [1] ∧ ValidStack674 .BL [0] [1] ∧ ((cfg_BL [0] [1]) [target_tm]⊢⁺ (cfg_Halt [0, 2])) ∧ (step target_tm (cfg_Halt [0, 2])).isNone
rule_BL_cons_zero
    (L R : List ℕ) (a : ℕ) : (cfg_BL (a :: 0 :: L) R) [target_tm]⊢⁺ (cfg_BL (bumpHead L) (0 :: bumpHeadN a R))
rule_BL_cons_add_one
    (L R : List ℕ) (a b : ℕ) : (cfg_BL (a :: (b + 1) :: L) R) [target_tm]⊢⁺ (cfg_AL (b :: L) (0 :: bumpHeadN a R))
rule_AL_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_AL [] (d :: R)) [target_tm]⊢⁺ (cfg_BL [0] (d :: R))
rule_AL_zero_zero_cons
    (L R : List ℕ) (e : ℕ) : (cfg_AL (0 :: L) (0 :: e :: R)) [target_tm]⊢⁺ (cfg_DR (0 :: bumpHead L) ((e + 1) :: R))
rule_DL_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_DL [] (d :: R)) [target_tm]⊢⁺ (cfg_DR [0] (d :: R))
rule_DL_cons_nil
    (L : List ℕ) (a : ℕ) : (cfg_DL (a :: L) []) [target_tm]⊢⁺ (cfg_BL ((a + 1) :: L) [])
rule_DL_cons_zero_nil
    (L : List ℕ) (a : ℕ) : ((cfg_DL (a :: L) [0]) [target_tm]⊢⁺ (cfg_Halt (0 :: a :: L))) ∧ (step target_tm (cfg_Halt (0 :: a :: L))).isNone
rule_DL_cons_zero_cons
    (L R : List ℕ) (a e : ℕ) : (cfg_DL (a :: L) (0 :: e :: R)) [target_tm]⊢⁺ (cfg_DR (0 :: a :: L) (e :: R))
rule_DL_cons_one_nil
    (L : List ℕ) (a : ℕ) : (cfg_DL (a :: L) [1]) [target_tm]⊢⁺ (cfg_DL (0 :: a :: L) [])
rule_DL_cons_one_cons
    (L R : List ℕ) (a e : ℕ) : (cfg_DL (a :: L) (1 :: e :: R)) [target_tm]⊢⁺ (cfg_DR (0 :: a :: L) ((e + 1) :: R))
rule_DL_cons_add_two
    (L R : List ℕ) (a d : ℕ) : (cfg_DL (a :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_DL (0 :: a :: L) (d :: R))
rule_DR_zero_cons
    (L R : List ℕ) (e : ℕ) : (cfg_DR L (0 :: e :: R)) [target_tm]⊢⁺ (cfg_DR (bumpHead (bumpHead L)) (e :: R))
rule_DR_one_cons
    (L R : List ℕ) (e : ℕ) : (cfg_DR L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_BL (0 :: bumpHead L) (e :: R))
closed_DL
    (L R : List ℕ) : ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
rule_DL_cons_zero_cons_append
    (L₀ L R : List ℕ) (b e : ℕ) : (cfg_DL (L₀ ++ (b :: L)) (0 :: e :: R)) [target_tm]⊢⁺ (cfg_DR (0 :: (L₀ ++ (b :: L))) (e :: R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 0` | 1 | 1 of 1 cells wrong, 24,681,697 times | `rule_DL_nil_nil`, `rule_DR_nil` and others |
| `0 A> 1 0 0` | 4 | 1 of 3 cells wrong, 16,640,775 times | `rule_AL_zero_nil` |
| `D> 1 1 0 0` | 5 | 1 of 3 cells wrong, 16,636,723 times | `rule_DL_cons_zero_nil` |
| `0 0 B> 1 1 1 0 0` | 10 | 1 of 6 cells wrong, 612,116 times | `counterexample_BL_0_sentinel_one_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Looks like a structured block or counter machine. Not decoded.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.3 steps (trusted).
- DeepMind states a deeper reach (10^23.8).
