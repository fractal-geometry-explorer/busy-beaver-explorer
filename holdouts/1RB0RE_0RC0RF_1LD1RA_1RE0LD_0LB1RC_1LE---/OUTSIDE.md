# What others know about 1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LEHHH.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^28,090 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 11 longer or further statements are only in the file.

```text
zPt
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃
zPs
    {M : Machine Γ Λ} {c₁ c₂ : Cfg Γ Λ} (h : c₁ [M]⊢⁺ c₂) : c₁ [M]⊢* c₂
zSpp
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃
z03
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃
z01
    (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [M]⊢ c₂) : c₁ [M]⊢⁺ c₂
z02
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃
z04
    (M : Machine Γ Λ) (c : Cfg Γ Λ) : c [M]⊢* c
z05
    (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [M]⊢ c₂) : c₁ [M]⊢* c₂
z06
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢* c₃
zMa
    (M : Machine Γ Λ) (c₁ : Cfg Γ Λ) (n m : ℕ) : multiStep M c₁ (n + m) = (multiStep M c₁ n).bind (fun c₂ => multiStep M c₂ m)
zMt
    (M : Machine Γ Λ) (c₁ c₂ c₃ : Cfg Γ Λ) (n m : ℕ) (h₁ : c₁ [M]⊢^{n} c₂) (h₂ : c₂ [M]⊢^{m} c₃) : c₁ [M]⊢^{n + m} c₃
zSt
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢* c₃
zMz
    (M : Machine Γ Λ) (config : Cfg Γ Λ) : multiStep M config 0 = some config
zMo
    (M : Machine Γ Λ) (config : Cfg Γ Λ) : multiStep M config 1 = step M config
zMs
    (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) : multiStep M config (n + 1) = (multiStep M config n).bind (step M)
zSp2
    (M : Machine Γ Λ) (c₁ c₂ : Cfg Γ Λ) (h : c₁ [M]⊢ c₂) : c₁ [M]⊢⁺ c₂
zPsp
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃
zSsp
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢ c₂) (h₂ : c₂ [M]⊢* c₃) : c₁ [M]⊢⁺ c₃
tr_B_step
    (l r : zB) : (([1] +> l) <{{Q_B}} ([0] +> r)) [target_tm]⊢⁺ (l <{{Q_B}} ([01] +> r))
tr_B_0_bounce
    (l r : zB) : (([0] +> l) <{{Q_B}} ([01] +> r)) [target_tm]⊢⁺ (([111] +> l) {{Q_A}}> r)
tr_D_step
    (l r : zB) : (([1] +> l) <{{Q_D}} r) [target_tm]⊢⁺ (l <{{Q_D}} ([0] +> r))
tr_E_step
    (l r : zB) : (l {{Q_E}}> ([111] +> r)) [target_tm]⊢⁺ (([011] +> l) {{Q_E}}> r)
tr_A_1
    (l r : zB) : (l {{Q_A}}> ([1] +> r)) [target_tm]⊢⁺ (([0] +> l) {{Q_E}}> r)
tr_A_0000
    (l r : zB) : (l {{Q_A}}> ([0000] +> r)) [target_tm]⊢⁺ (l <{{Q_D}} ([0001] +> r))
tr_A_0001
    (l r : zB) : (l {{Q_A}}> ([0001] +> r)) [target_tm]⊢⁺ (([1111] +> l) {{Q_A}}> r)
sweep_D
    (k : Nat) (l r : zB) : (([1] ^ k +> l) <{{Q_D}} r) [target_tm]⊢* (l <{{Q_D}} ([0] ^ k +> r))
sweep_B
    (k : Nat) (l r : zB) : (([1] ^ k +> l) <{{Q_B}} ([0] +> r)) [target_tm]⊢* (l <{{Q_B}} ([0] +> ([1] ^ k +> r)))
sweep_E
    (k : Nat) (l r : zB) : (l {{Q_E}}> ([111] ^ k +> r)) [target_tm]⊢* (([011] ^ k +> l) {{Q_E}}> r)
sweep_A_0001
    (k : Nat) (l r : zB) : (l {{Q_A}}> ([0001] ^ k +> r)) [target_tm]⊢* (([1] ^ (4 * k) +> l) {{Q_A}}> r)
cInc
    (u : List Bool) (r : zB) (hu : 0 < rem u) : ((data u) <{{Q_B}} ([011] +> r)) [target_tm]⊢⁺ ((data (false :: incB u)) {{Q_E}}> r)
cInc_wrap
    (b : Bool) (u : List Bool) (r : zB) (hu : 0 < rem u) : ((data (false :: b :: u)) <{{Q_D}} ([0000] +> r)) [target_tm]⊢⁺ Conf (false :: b :: incB u) ([00] +> r)
step_inc_on
    (b : Bool) (u z : List Bool) (r : zB) (hu : 0 < rem u) (hz : 0 < rem z) : (Conf (false :: b :: u) ([000] +> rdataOn z r)) [target_tm]⊢⁺ Conf (false :: b :: incB u) ([000] +> rdataOn (incB z) r)
steps_inc_on
    (m : Nat) (b : Bool) (u z : List Bool) (r : zB) (hu : m ≤ rem u) (hz : m ≤ rem z) : (Conf (false :: b :: u) ([000] +> rdataOn z r)) [target_tm]⊢* Conf (false :: b :: iterInc m u) ([000] +> rdataOn (iterInc m z) r)
count_3plus4k
    (k : Nat) (b : Bool) (u : List Bool) (r : zB) (hu : 2 ^ k - 1 ≤ rem u) : (Conf (false :: b :: u) ([000] +> rdataOn (List.replicate k false) ([1] +> r))) [target_tm]⊢⁺ (([1] ^ (4 * k + 4) +> ([11] +> data (false :: b :: iterInc (2 ^ k - 1) u))) {{Q_A}}> r)
half_inc_on
    (k : Nat) (b : Bool) (u : List Bool) (r : zB) (hu : 2 ^ k ≤ rem u) : (Conf (false :: b :: u) (([0] : zF) ^ (4 * k + 4) +> r)) [target_tm]⊢⁺ Conf (false :: b :: iterInc (2 ^ k) u) ([000] +> rdataOn (List.replicate k false) ([1] +> r))
count_4plus4k
    (k : Nat) (b : Bool) (u : List Bool) (r : zB) (hu : 2 ^ (k + 1) - 1 ≤ rem u) : (Conf (false :: b :: u) (([0] : zF) ^ (4 * k + 4) +> r)) [target_tm]⊢⁺ (([1] ^ (4 * k + 4) +> ([11] +> data (false :: b :: iterInc (2 ^ (k + 1) - 1) u))) {{Q_A}}> r)
tr_D_0_to_B
    (l r : zB) : (([0] +> l) <{{Q_D}} ([0] +> r)) [target_tm]⊢⁺ (l <{{Q_B}} ([01] +> r))
qc_inc_rdata
    (l : zB) (s : List Bool) : (([10] +> l) {{Q_C}}> rdata s) [target_tm]⊢⁺ (l <{{Q_B}} ([01] +> rdata (incB s)))
step_10
    (b : Bool) (u z : List Bool) (hu : 0 < rem u) : (Conf (false :: b :: u) ([10] +> rdata z)) [target_tm]⊢⁺ Conf (false :: b :: incB u) ([00] +> rdata (incB z))
qb_to_E_sweep
    (Q rem_ones : Nat) (w : List Bool) (r : zB) : ((([1] : zF) ^ (3 * Q + rem_ones) +> data (false :: w)) <{{Q_B}} ([011] +> r)) [target_tm]⊢⁺ (data (List.replicate (Q + 1) false ++ (true :: w)) {{Q_E}}> (([1] : zF) ^ rem_ones +> r))
e_end_rem2
    (w : List Bool) (r : zB) : (data (false :: w) {{Q_E}}> ([11] +> r)) [target_tm]⊢⁺ Conf (false :: w) r
e_end_rem1
    (w : List Bool) (r : zB) : (data (false :: false :: w) {{Q_E}}> ([10] +> r)) [target_tm]⊢⁺ Conf (false :: true :: w) r
tr_1000_to_D
    (l r : zB) : (([11] +> l) {{Q_A}}> ([1000] +> r)) [target_tm]⊢⁺ (l <{{Q_D}} ([000010] +> r))
loop_4m3
    (d m : Nat) (b : Bool) (v : List Bool) (r_end : zB) (hv : 2 ^ (m + d + 1) - 2 ^ m - 1 ≤ rem v) : (Conf (false :: b :: v) (([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)))) [target_tm]⊢⁺ ((([1] : zF) ^ (4 * (m + d) + 6) +> data (false :: b :: iterInc (2 ^ (m + d + 1) - 2 ^ m - 1) v)) {{Q_A}}> r_end)
p2_to_QB
    (l : zB) (s : List Bool) : (([11] +> l) {{Q_A}}> ([001000] +> rdata s)) [target_tm]⊢⁺ (([11] +> l) <{{Q_B}} ([011000] +> rdata (incB s)))
drain_core
    (n : Nat) (tail_b : zB) : ((data (List.replicate n true)) <{{Q_B}} ([011] +> tail_b)) [target_tm]⊢⁺ ((data (List.replicate (n + 1) false)) {{Q_E}}> ([1] +> tail_b))
drain_1n_false
    (n : Nat) (r : zB) : ((data (false :: false :: List.replicate n true)) <{{Q_D}} ([0000] +> r)) [target_tm]⊢⁺ Conf (List.replicate (n + 2) false) ([100] +> r)
drain_1n_true
    (n : Nat) (r : zB) : ((data (false :: true :: List.replicate n true)) <{{Q_D}} ([0000] +> r)) [target_tm]⊢⁺ Conf (List.replicate (n + 2) false) ([000] +> r)
cycle2_shared
    (n : Nat) (r_end : zB) (hn : 2 ≤ n) : (Conf (List.replicate (n + 2) false) ([1] +> (([0] : zF) ^ (4 * n + 2) +> r_end))) [target_tm]⊢⁺ ((([1] : zF) ^ (4 * n + 2) +> data (false :: true :: (List.replicate n false ++ [true]))) {{Q_A}}> r_end)
cycle1_drain
    (n : Nat) (r_after : zB) (hn : 2 ≤ n) : (Conf (List.replicate (n + 2) false) (([0] : zF) ^ (4 * n) +> ([1000] +> r_after))) [target_tm]⊢⁺ Conf (List.replicate (n + 2) false) ([1] +> (([0] : zF) ^ (4 * n + 2) +> ([10] +> r_after)))
c2_tail
    (n : Nat) (r_tail : zB) (hn : 2 ≤ n) : ((data (false :: true :: (List.replicate n false ++ [true]))) <{{Q_D}} (([0] : zF) ^ (4 * n + 4) +> r_tail)) [target_tm]⊢⁺ Conf (List.replicate (n + 3) false) ([0000] +> ([1000] +> rdataOn (List.replicate (n - 2) true) ([100] +> r_tail)))
shared_370
    (w_tail : List Bool) (r_16 : zB) : (Conf (List.replicate 7 false ++ w_tail) ([0000100010001000] +> r_16)) [target_tm]⊢⁺ Conf ([false, true, true, false, true, false, true, true, false, false, false] ++ w_tail) ([0010] +> r_16)
shared_56_to_426
    (w_tail : List Bool) (r_21 : zB) : (Conf ([false, true, true, false, true, false, true, true, false, false, false] ++ w_tail) ([001010001] +> r_21)) [target_tm]⊢⁺ Conf ([false, false, true, true, true, false, true, false, true, true, false, false, false] ++ w_tail) ([101] +> r_21)
loop_4m3_nosweep
    (d m : Nat) (b : Bool) (v : List Bool) (r_end : zB) (hm_pos : 1 ≤ m) (hv : 2 ^ (m + d + 1) - 2 ^ m - 1 ≤ rem v) : (Conf (false :: b :: v) (([0] : zF) ^ (4 * m + 3) +> ([1] +> (([0] : zF) ^ (4 * d) +> r_end)))) [target_tm]⊢⁺ (([11] +> data (false :: b :: iterInc (2 ^ (m + d + 1) - 2 ^ m - 1) v)) {{Q_A}}> (([0001] : zF) ^ (m + d + 1) +> r_end))
cycle2_prehalt
    (n : Nat) (hn : 2 ≤ n) : (Conf (List.replicate (n + 2) false) ([1] +> (([0] : zF) ^ (4 * n + 2) +> ([011] +> default)))) [target_tm]⊢⁺ evalCfg (preHaltSys n)
step1_to_headLeft
    (q q' : Fin 6) (x w : Fin 2) (rs : List (Fin 2)) (l r : tape) (hm : target_tm q x = some (some q', Stmt.write w Dir.left)) : ((l {{q}}> ((x :: rs) +> r)) [target_tm]⊢^{1} (l <{{q'}} ((w :: rs) +> r)))
step_inc_rdata
    (b : Bool) (u z : List Bool) (hu : 0 < rem u) : (Conf (false :: b :: u) ([000] +> rdata z)) [target_tm]⊢⁺ Conf (false :: b :: incB u) ([000] +> rdata (incB z))
step_mA_to_mB
    (b : Bool) (u z : List Bool) (_hu : 0 < rem u) : ∃ n : ℕ, 21 ≤ n ∧ (evalCfg (mkSys .mA (encodeW (false :: b :: u)) (encodeRmA .modeP3 z))) [target_tm]⊢^{n} evalCfg (mkSys .mB (encodeW u) ((.R3, 0) :: rTailB b (incB z)))
sweep_B_exact
    ∀ (k : Nat) (l r : zB), (([1] ^ k +> l) <{{Q_B}} ([0] +> r)) [target_tm]⊢^{3 * k} (l <{{Q_B}} ([0] +> ([1] ^ k +> r)))
sweep_mB_L3
    (d0 q : ℕ) (lr : List (TokL × ℕ)) (rt : List (TokR × ℕ)) : (evalCfg (mkSys .mB ((.L3, d0) :: lr) ((.R3, q) :: rt))) [target_tm]⊢^{9 * (d0 + 1)} evalCfg (mkSys .mB lr ((.R3, q + d0 + 1) :: rt))
```

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1e280 steps

## Used here

- DeepMind's word-run map ran here for 50,800,000 macro steps (5 December), no halt.
- Deepest run in our ledger: 10^5,425 steps (kernel).
- Our own model ran deeper, a run that the ledger does not count: 10^292,970 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
