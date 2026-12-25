# What others know about 1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`
> (see <https://wiki.bbchallenge.org/wiki/1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD>).
>
> Both half-tapes are encoded as unary digit stacks `encStack : List ℕ → ListBlank (Fin 2)` sending
> `[a₀, a₁, …]` to `1^{a₀ + 1} 0 1^{a₁ + 1} 0 …`. Under the state relabeling
> `(A, B, C, D, E, F) = (3, 4, 5, 2, 0, 1)`, the blank-tape trajectory enters the 4-mode stack
> system `{BR, FL, AL, CR}` in 1 step and is closed under `ReachesPlus` up to halting (`01 -> ---`),
> with mode `CR` on `1 :: R'` evaluated via well-founded colexicographic induction (`rvec`,
> `ColexLt`) on the inner right-stack transducer.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 6 longer or further statements are only in the file.

```text
init_to_FL1
    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢⁺ cfg_FL1 [] [0]
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg .AL [01] [3]
step_FwdA_nil
    (W : tape) : (FwdA [] W) [target]⊢⁺ RetB [0] W
step_FwdA_0
    (L : List ℕ) (W : tape) : (FwdA (0 :: L) W) [target]⊢⁺ FwdF L (tok10 W)
step_FwdA_1
    (L : List ℕ) (W : tape) : (FwdA (1 :: L) W) [target]⊢⁺ RetB (bumpHead L) (tok10 W)
step_FwdA_ge2
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdA ((a + 2) :: L) W) [target]⊢⁺ FwdA (a :: L) (tok10 W)
step_FwdF_nil
    (W : tape) : (FwdF [] W) [target]⊢⁺ RetB [0] (tok1 W)
step_FwdF_0
    (L : List ℕ) (W : tape) : (FwdF (0 :: L) W) [target]⊢⁺ FwdA L (tok1 (tok1 W))
step_FwdF_succ
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdF ((a + 1) :: L) W) [target]⊢⁺ FwdF (a :: L) (tok1 W)
step_RetB_tok10
    (L : List ℕ) (W : tape) : (RetB L (tok10 W)) [target]⊢⁺ RetC (bump2 L) W
step_RetC_tok10
    (L : List ℕ) (W : tape) : (RetC L (tok10 W)) [target]⊢⁺ RetB (0 :: L) W
step_RetD_tok10
    (d : ℕ) (M : List ℕ) (W : tape) : (RetD (d :: M) (tok10 W)) [target]⊢⁺ FwdF ((d + 1) :: M) (tok1 W)
step_RetB_tok1
    (L : List ℕ) (W : tape) : (RetB L (tok1 W)) [target]⊢⁺ RetB (bumpHead L) W
step_RetC_tok1
    (L : List ℕ) (W : tape) : (RetC L (tok1 W)) [target]⊢⁺ RetA L W
step_RetD_tok1
    (L : List ℕ) (W : tape) : (RetD L (tok1 W)) [target]⊢⁺ RetE0 L W
step_RetA_tok1
    (L : List ℕ) (W : tape) : (RetA L (tok1 W)) [target]⊢⁺ FwdF L (tok10 W)
step_RetB_tok0
    (L : List ℕ) (W : tape) : (RetB L (tok0 W)) [target]⊢⁺ RetC (bumpHead L) W
step_RetC_tok0
    (L : List ℕ) (W : tape) : (RetC L (tok0 W)) [target]⊢⁺ RetD (bumpHead L) W
step_RetD_tok0
    (L : List ℕ) (W : tape) : (RetD L (tok0 W)) [target]⊢⁺ RetE L W
step_RetE_tok0
    (L : List ℕ) (W : tape) : (RetE L (tok0 W)) [target]⊢⁺ FwdA L (tok1 (tok1 W))
step_RetE0_tok0
    (d : ℕ) (M : List ℕ) (W : tape) : (RetE0 (d :: M) (tok0 W)) [target]⊢⁺ FwdF ((d + 1) :: M) (tok1 W)
step_RetA_tok0
    (L : List ℕ) (W : tape) : (RetA L (tok0 W)) [target]⊢⁺ RetB (0 :: L) W
stepStar_FwdF_drain
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdF (a :: L) W) [target]⊢* FwdF (0 :: L) ((tok1^[a]) W)
stepPlus_RetD_tok10
    (d : ℕ) (M : List ℕ) (W : tape) : (RetD (d :: M) (tok10 W)) [target]⊢⁺ FwdA M ((tok1^[d + 4]) W)
stepPlus_RetE0_tok0
    (d : ℕ) (M : List ℕ) (W : tape) : (RetE0 (d :: M) (tok0 W)) [target]⊢⁺ FwdA M ((tok1^[d + 4]) W)
step_BR1_nil
    (L : List ℕ) : (cfg_BR1 L []) [target]⊢⁺ cfg_CR1 (bumpHead L) []
step_BR1_0
    (L R' : List ℕ) : (cfg_BR1 L (0 :: R')) [target]⊢⁺ cfg_CR1 (bump2 L) R'
step_BR1_succ
    (L : List ℕ) (b : ℕ) (R' : List ℕ) : (cfg_BR1 L ((b + 1) :: R')) [target]⊢⁺ cfg_BR1 (bumpHead L) (b :: R')
close_BR1
    (L R : List ℕ) : ∃ cfg, ((cfg_BR1 L R) [target]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target cfg).isNone)
step_FL1_nil
    (R : List ℕ) : (cfg_FL1 [] R) [target]⊢⁺ cfg_FL1 [0] (bumpHead R)
step_FL1_0
    (L' R : List ℕ) : (cfg_FL1 (0 :: L') R) [target]⊢⁺ cfg_BR1 (bumpHead L') (bumpHead R)
step_FL1_succ
    (a : ℕ) (L' R : List ℕ) : (cfg_FL1 ((a + 1) :: L') R) [target]⊢⁺ cfg_AL1 (a :: L') (bumpHead R)
close_FL1
    (L R : List ℕ) : ∃ cfg, ((cfg_FL1 L R) [target]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target cfg).isNone)
step_AL1_nil
    (R : List ℕ) : (cfg_AL1 [] R) [target]⊢⁺ cfg_BR1 [0] R
step_AL1_0_nil
    (R : List ℕ) : (cfg_AL1 [0] R) [target]⊢⁺ cfg_FL1 [0] (0 :: R)
step_AL1_1
    (L' R : List ℕ) : (cfg_AL1 (1 :: L') R) [target]⊢⁺ cfg_BR1 (bumpHead L') (0 :: R)
step_AL1_ge2
    (a : ℕ) (L' R : List ℕ) : (cfg_AL1 ((a + 2) :: L') R) [target]⊢⁺ cfg_AL1 (a :: L') (0 :: R)
close_AL1
    (L R : List ℕ) : ∃ cfg, ((cfg_AL1 L R) [target]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target cfg).isNone)
step_CR1_nil
    (L : List ℕ) : (cfg_CR1 L []) [target]⊢⁺ cfg_FL1 (bump2 L) [0]
step_CR1_0
    (L R' : List ℕ) : (cfg_CR1 L (0 :: R')) [target]⊢⁺ cfg_BR1 (0 :: L) R'
step_CR1_ge2
    (L : List ℕ) (b : ℕ) (R' : List ℕ) : (cfg_CR1 L ((b + 2) :: R')) [target]⊢⁺ cfg_AL1 (0 :: L) (b :: R')
step_CR1_1_entry
    (L R' : List ℕ) : (cfg_CR1 L (1 :: R')) [target]⊢⁺ FwdF L (tok1 (tok0 (tok0 (encStack R'))))
step_FwdA_1_retC
    (L : List ℕ) (W : tape) : (FwdA (1 :: L) W) [target]⊢⁺ RetC (bump3 L) W
step_FwdA_2
    (L : List ℕ) (W : tape) : (FwdA (2 :: L) W) [target]⊢⁺ FwdF L (tok10 (tok10 W))
step_FwdA_3_retB
    (L : List ℕ) (W : tape) : (FwdA (3 :: L) W) [target]⊢⁺ RetB (0 :: bump3 L) W
step_FwdA_add4
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdA ((a + 4) :: L) W) [target]⊢⁺ FwdA (a :: L) (tok10 (tok10 W))
step_RetB_tok10_2
    (L : List ℕ) (W : tape) : (RetB (0 :: L) (tok10 (tok10 W))) [target]⊢⁺ RetB (0 :: 2 :: L) W
stepStar_RetB_tok1
    (n : ℕ) (b : ℕ) (L : List ℕ) (W : tape) : (RetB (b :: L) ((tok1^[n]) W)) [target]⊢* RetB ((b + n) :: L) W
stepStar_RetB_zero_tok1
    (n : ℕ) (L : List ℕ) (W : tape) : (RetB (0 :: L) ((tok1^[n]) W)) [target]⊢* RetB (n :: L) W
step_RetB_d_tok10_2
    (d : ℕ) (M : List ℕ) (W : tape) : (RetB (d :: M) (tok10 (tok10 W))) [target]⊢⁺ RetB (0 :: (d + 2) :: M) W
step_FwdF_nil_retB
    (W : tape) : (FwdF [] W) [target]⊢⁺ RetB [1] W
eval_zero
    (L : List ℕ) (h0 : wtC L = 0) : (∀ W, ∃ M, ((FwdA L W) [target]⊢⁺ RetB (0 :: M) W) ∧ wtC M = 0 ∧ elen M = elen L) ∧ (∀ W, ∃ b M, ((FwdF L W) [target]⊢⁺ RetB (b :: M) W) ∧ wtC ((b + 2) :: M) = 0 ∧ elen ((b + 2) :: M) = elen L + 1)
drain_tok1_allStrong
    {L : List ℕ} (ih_sub : ∀ M : List ℕ, GoodC M L → wtC M > 0 → (∀ W, OutA M W) ∧ (∀ W, OutTok10 M W)) (n : ℕ) : (∀ {c0 : Cfg (Fin 2) (Fin 6)} {M : List ℕ} {W : tape}, StrongLt M L → (c0 [target]⊢⁺ RetA M ((tok1^[n]) W)) → OutAllStrong c0 L W) ∧ (∀ {c0 : Cfg (Fin 2) (Fin 6)} {W : tape}, OutAllStrong c0 L ((tok1^[n]) W) → OutAllStrong c0 L W)
peel_tok10_outStrong
    {c0 : Cfg (Fin 2) (Fin 6)} {L : List ℕ} {W : tape} (ih_sub : ∀ M : List ℕ, GoodC M L → wtC M > 0 → (∀ W, OutA M W) ∧ (∀ W, OutTok10 M W)) (hOut : OutStrong c0 L (tok10 W)) : OutStrong c0 L W ∨ (∃ M1, (c0 [target]⊢⁺ RetB (0 :: M1) W) ∧ GoodC M1 L)
step_RetD_encStack_nil
    (L : List ℕ) : (RetD L (encStack [])) [target]⊢⁺ cfg_FL1 (bumpHead L) [0]
step_RetE_encStack_nil
    (L : List ℕ) : (RetE L (encStack [])) [target]⊢⁺ cfg_FL1 (bumpHead L) [0]
stepPlus_RetD_encStack_zero
    (d : ℕ) (M R'' : List ℕ) : (RetD (d :: M) (encStack (0 :: R''))) [target]⊢⁺ cfg_AL1 M ((bumpHead^[d + 4]) R'')
step_RetE_tok0_encStack
    (L R' : List ℕ) : (RetE L (tok0 (encStack R'))) [target]⊢⁺ cfg_AL1 L (bump2 R')
stepPlus_RetE0_tok0_encStack
    (d : ℕ) (M R' : List ℕ) : (RetE0 (d :: M) (tok0 (encStack R'))) [target]⊢⁺ cfg_AL1 M ((bumpHead^[d + 4]) R')
close_RetD_encStack
    (d : ℕ) (M R' : List ℕ) {c0 : Cfg (Fin 2) (Fin 6)} (hs : c0 [target]⊢⁺ RetD (d :: M) (encStack R')) : ∃ cfg, (c0 [target]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target cfg).isNone)
```

## Wiki and community tracker

- Wiki: **chaotic 1D CA in a bell**, undecided; mxdys's name for it; the same behaviour from every start state.
- Wiki pages that name it (export of 17 November 2026): [1RB--- 0RC1RD 1LA0LA 1LE0RB 1LF1LE 1LC0LD](https://wiki.bbchallenge.org/wiki/1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD), [1RB0LF 1RC1RB 1RD0RA 1RE0RE 1LF--- 0LD1LA](https://wiki.bbchallenge.org/wiki/1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA), [1RB0RB 1LC--- 0LA1LD 1RE0LC 1RF1RE 1RA0RD](https://wiki.bbchallenge.org/wiki/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD), [1RB0RE 1RC0RC 1LD--- 0LB1LE 1RF0LD 1RA1RF](https://wiki.bbchallenge.org/wiki/1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF), [1RB1RA 1RC0RF 1RD0RD 1LE--- 0LC1LF 1RA0LE](https://wiki.bbchallenge.org/wiki/1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE).
- Tracker class: Chaotic 1dCA-like in bell.
- Newer tracker: Others have worked on it or discussed it.

## Used here

- DeepMind's map ran here for 209,715,199 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.1 steps (trusted).
