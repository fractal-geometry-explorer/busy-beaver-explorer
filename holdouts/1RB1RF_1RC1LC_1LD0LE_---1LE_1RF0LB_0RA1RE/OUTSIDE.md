# What others know about 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1RC1LC_1LD0LE_HHH1LE_1RF0LB_0RA1RE.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> ### 4. Frame Hygiene (`NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedMergedFrames`, `GuardedAnchoredFrames`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 9 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
step_mk_R
    {q q' : Fin 6} {b w : Fin 2} {L R : tape} (h : target_tm q b = some (some q', Stmt.write w Dir.right)) : ((L {{q}}> (b >> R)) [target_tm]⊢^{1} ((w >> L) {{q'}}> R)) ∧ gsStepMoveDir target_tm (L {{q}}> (b >> R)) = some Dir.right
step_mk_RL
    {q q' : Fin 6} {b w : Fin 2} {L R : tape} (h : target_tm q b = some (some q', Stmt.write w Dir.left)) : ((L {{q}}> (b >> R)) [target_tm]⊢^{1} (L <{{q'}} (w >> R))) ∧ gsStepMoveDir target_tm (L {{q}}> (b >> R)) = some Dir.left
step_mk_LR
    {q q' : Fin 6} {b w : Fin 2} {L R : tape} (h : target_tm q b = some (some q', Stmt.write w Dir.right)) : (((b >> L) <{{q}} R) [target_tm]⊢^{1} ((w >> L) {{q'}}> R)) ∧ gsStepMoveDir target_tm ((b >> L) <{{q}} R) = some Dir.right
step_mk_L
    {q q' : Fin 6} {b w : Fin 2} {L R : tape} (h : target_tm q b = some (some q', Stmt.write w Dir.left)) : (((b >> L) <{{q}} R) [target_tm]⊢^{1} (L <{{q'}} (w >> R))) ∧ gsStepMoveDir target_tm ((b >> L) <{{q}} R) = some Dir.left
reach_ER_Z1
    (k : ℕ) (L R : tape) : (L {{4}}> (([01] ^ k) +> R)) [target_tm]⊢^{2 * k} ((([1] ^ (2 * k)) +> L) {{4}}> R)
reach_FR_WR
    (k : ℕ) (L R : tape) : (L {{5}}> (([00101] ^ k) +> R)) [target_tm]⊢^{9 * k} ((([10101] ^ k) +> L) {{5}}> R)
reach_ER_WR
    (d : ℕ) (L R : tape) : (L {{4}}> (([00101] ^ (d + 1)) +> R)) [target_tm]⊢^{5 + 9 * d} ((([10101] ^ (d + 1)) +> L) {{5}}> R)
reach_BL_WL
    (k : ℕ) (L R : tape) : ((([10101] ^ k) +> L) <{{1}} R) [target_tm]⊢^{9 * k} (L <{{1}} (([00101] ^ k) +> R))
reach_EL_WL
    (d : ℕ) (L R : tape) : ((([10101] ^ (d + 1)) +> L) <{{4}} R) [target_tm]⊢^{9 + 9 * d} (L <{{1}} (([00101] ^ d) +> (0 >> 1 >> 1 >> 1 >> 1 >> R)))
reach_BL_Z1_zero
    (k : ℕ) (L R : tape) : ((([01] ^ k) +> L) <{{1}} (0 >> R)) [target_tm]⊢^{4 * k} (L <{{1}} (0 >> (([1] ^ (2 * k)) +> R)))
reach_BL_O3
    (q : ℕ) (L R : tape) : ((([1] ^ (3 * q)) +> L) <{{1}} R) [target_tm]⊢^{3 * q} (L <{{1}} (([001] ^ q) +> R))
reach_CL_O3
    (q : ℕ) (L R : tape) : ((([1] ^ (3 * q)) +> L) <{{2}} R) [target_tm]⊢^{3 * q} (L <{{2}} (([100] ^ q) +> R))
reach_EL_O3
    (q : ℕ) (L R : tape) : ((([1] ^ (3 * q)) +> L) <{{4}} R) [target_tm]⊢^{3 * q} (L <{{4}} (([010] ^ q) +> R))
step_none_halts_aux
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 4.4e12 steps

## Used here

- DeepMind's map ran here for 44,040,191 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.5 steps (trusted).
