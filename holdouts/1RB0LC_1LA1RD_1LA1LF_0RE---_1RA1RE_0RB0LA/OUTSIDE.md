# What others know about 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA1RD_1LA1LF_0REHHH_1RA1RE_0RB0LA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1.3 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
step_mAL_1
    (L R : tape) : multiStep tm509 ((lb1 L) <{{0}} R) 1 = some (L <{{2}} (lb1 R))
step_mAL_halt
    (L R : tape) : ∃ cfg_h, multiStep tm509 (lb1 (lb1 L) <{{0}} R) 1 = some cfg_h ∧ (step tm509 cfg_h).isNone = true
step_B_111
    (L R : tape) : multiStep tm509 (L {{1}}> (lb1 (lb1 (lb1 R)))) 3 = some ((lb0 (lb1 (lb0 L))) {{1}}> R)
ms_B_ones3
    (n : ℕ) (L R : tape) : multiStep tm509 (L {{1}}> (([1] ^ (3 * n)) +> R)) (3 * n) = some ((([010] ^ n) +> L) {{1}}> R)
step_E_01
    (L R : tape) : multiStep tm509 (L {{4}}> (lb0 (lb1 R))) 2 = some ((lb0 (lb1 L)) {{4}}> R)
ms_E_R01
    (n : ℕ) (L R : tape) : multiStep tm509 (L {{4}}> (([01] ^ n) +> R)) (2 * n) = some ((([01] ^ n) +> L) {{4}}> R)
step_E_111
    (L R : tape) : multiStep tm509 (L {{4}}> (lb1 (lb1 (lb1 R)))) 3 = some ((lb0 (lb0 (lb1 L))) {{4}}> R)
ms_E_ones3
    (n : ℕ) (L R : tape) : multiStep tm509 (L {{4}}> (([1] ^ (3 * n)) +> R)) (3 * n) = some ((([001] ^ n) +> L) {{4}}> R)
step_E_1_0_halt
    (L R : tape) : ∃ cfg_h, multiStep tm509 ((lb1 L) {{4}}> (lb1 (lb0 R))) 3 = some cfg_h ∧ (step tm509 cfg_h).isNone = true
step_E_11_B_other
    (L R : tape) : multiStep tm509 (L {{4}}> (lb1 (lb1 R))) 2 = some ((lb0 (lb1 L)) {{1}}> R)
step_E_11_0_R1
    (L R : tape) : multiStep tm509 (L {{4}}> (lb1 (lb1 (lb0 R)))) 4 = some ((lb1 (lb1 L)) {{1}}> (lb1 R))
step_E_00_halt
    (L R : tape) : False → ∃ cfg_h, multiStep tm509 (L {{4}}> (lb0 (lb0 R))) 1 = some cfg_h ∧ (step tm509 cfg_h).isNone = true
step_D_01_R0
    (L R : tape) : multiStep tm509 ((lb0 (lb1 L)) <{{3}} (lb0 R)) 6 = some (L <{{3}} (lb0 (lb1 (lb0 R))))
ms_D_L01
    (n : ℕ) (L R : tape) : multiStep tm509 ((([01] ^ n) +> L) <{{3}} (lb0 R)) (6 * n) = some (L <{{3}} (([01] ^ n) +> (lb0 R)))
ms_D_ones
    (n : ℕ) (L R : tape) : multiStep tm509 ((([1] ^ n) +> L) <{{3}} R) n = some (L <{{3}} (([1] ^ n) +> R))
step_D_001_C
    (L R : tape) : multiStep tm509 ((lb0 (lb0 (lb1 L))) <{{3}} R) 3 = some (L <{{2}} (lb1 (lb1 (lb1 R))))
step_C_001_D
    (L R : tape) : multiStep tm509 ((lb0 (lb0 (lb1 L))) <{{2}} R) 7 = some (L <{{3}} (lb0 (lb1 (lb0 R))))
ms_D_001_pairs
    (q : ℕ) (L R : tape) : multiStep tm509 ((([001] ^ (2 * q)) +> L) <{{3}} R) (10 * q) = some (L <{{3}} (([010111] ^ q) +> R))
step_D_00
    (L R : tape) : multiStep tm509 ((lb0 (lb0 L)) <{{3}} R) 2 = some (L <{{0}} (lb1 (lb1 R)))
step_C_0
    (L R : tape) : multiStep tm509 ((lb0 L) <{{2}} R) 1 = some (L <{{3}} (lb0 R))
step_C_000
    (L R : tape) : multiStep tm509 ((lb0 (lb0 (lb0 L))) <{{2}} R) 3 = some (L <{{0}} (lb1 (lb1 (lb0 R))))
step_C_01
    (L R : tape) : multiStep tm509 ((lb0 (lb1 L)) <{{2}} R) 2 = some (L <{{3}} (lb1 (lb0 R)))
one_sided_word_stack_halt_sound
    (s : GuardedStackState IStackMode ITokL ITokR) (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [tm509]⊢^{n_h} cfg_h) ∧ (step tm509 cfg_h).isNone
multiStep_flip
    {c c' : Cfg (Fin 2) (Fin 6)} {n : ℕ} (h : multiStep Inner509.tm509 c n = some c') : multiStep target_tm (flipCfg c) n = some (flipCfg c')
direct_step_D_1
    (L R : tape) : multiStep target_tm (L {{4}}> (1 >> R)) 1 = some ((1 >> L) {{4}}> R)
direct_ms_D_ones
    (k : ℕ) (L R : tape) : multiStep target_tm (L {{4}}> ([1] ^ k +> R)) k = some (([1] ^ k +> L) {{4}}> R)
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hs : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 1.3e15 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10.2 steps (trusted).
