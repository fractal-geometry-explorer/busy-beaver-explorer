# What others know about 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1LC0RC_HHH0LD_0LE0RF_1RE0RA_0LF1LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^9.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB`
> (https://wiki.bbchallenge.org/wiki/1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg .EB_n_00 [(2, 0)] [(4, 1), (0, 0)]
cyc_R_A_1_11_11_1
    (n : ℕ) : ∀ (T S : tape), (⟨some A, ⟨1, T, ([1] ^ n) +> S⟩⟩ : Cfg (Fin 2) (Fin 6)) [target]⊢* ⟨some A, ⟨1, ([1] ^ n) +> T, S⟩⟩
mode_EB_sep0_d0
    (b2 : ℕ) (hb4_0 : b2 % 3 = 0) (L R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EB_n_00 L ((0, b2) :: R3)) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
mode_EB_sep0_d1
    (b2 : ℕ) (hb4_0 : b2 % 3 = 0) (L R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EB_n_00 L ((0 + 1, b2) :: R3)) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
mode_EB_sep0_ge2
    (a22 b2 : ℕ) (hb4_0 : b2 % 3 = 0) (L R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EB_n_00 L (((a22 + 1) + 1, b2) :: R3)) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
mode_EB_sep1
    (a1 b2 : ℕ) (hb4_1 : b2 % 3 = 1) (L R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EB_n_00 L ((a1, b2) :: R3)) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
mode_EB_sep2
    (a1 b2 : ℕ) (hb4_2 : b2 % 3 = 2) (L R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EB_n_00 L ((a1, b2) :: R3)) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
step_EL_transfer
    (z : ℕ × ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .EL_n_00 ((0, 0) :: z :: L) R) [target]⊢⁺ evalStackCfg .EB_n_00 (z :: L) (bumpPairHead R)
mode_EB_n_00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EB_n_00 L R) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
mode_EL_n_00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL_n_00 L R) [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9351](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9351): proved to halt together with `1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB`

## Wiki and community tracker

- Wiki: list-of-counters rules (Racheline, June 2024); equivalent to 1RB1RA_1LC0RC_---0LD_0LE0LF_1RE0RA_0LF1LB.
- Wiki pages that name it (export of 17 November 2026): [1RB1RA 1LC0RC ---0LD 0LE0RF 1RE0RA 0LF1LB](https://wiki.bbchallenge.org/wiki/1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB).
- Tracker class: Cubic Mess.
- Tracker note: Collatz-like
- Newer tracker: Others have worked on it or discussed it.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^21.5 steps (trusted).
