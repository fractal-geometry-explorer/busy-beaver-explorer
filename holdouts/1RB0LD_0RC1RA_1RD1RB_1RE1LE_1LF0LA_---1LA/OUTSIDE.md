# What others know about 1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_HHH1LA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^1.5 steps (7 December snapshot, method not stated).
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
    (k : ℕ) (L R : tape) : (L {{0}}> (([01] ^ k) +> R)) [target_tm]⊢^{2 * k} ((([1] ^ (2 * k)) +> L) {{0}}> R)
reach_FR_WR
    (k : ℕ) (L R : tape) : (L {{1}}> (([00101] ^ k) +> R)) [target_tm]⊢^{9 * k} ((([10101] ^ k) +> L) {{1}}> R)
reach_ER_WR
    (d : ℕ) (L R : tape) : (L {{0}}> (([00101] ^ (d + 1)) +> R)) [target_tm]⊢^{5 + 9 * d} ((([10101] ^ (d + 1)) +> L) {{1}}> R)
reach_BL_WL
    (k : ℕ) (L R : tape) : ((([10101] ^ k) +> L) <{{3}} R) [target_tm]⊢^{9 * k} (L <{{3}} (([00101] ^ k) +> R))
reach_EL_WL
    (d : ℕ) (L R : tape) : ((([10101] ^ (d + 1)) +> L) <{{0}} R) [target_tm]⊢^{9 + 9 * d} (L <{{3}} (([00101] ^ d) +> (0 >> 1 >> 1 >> 1 >> 1 >> R)))
reach_BL_Z1_zero
    (k : ℕ) (L R : tape) : ((([01] ^ k) +> L) <{{3}} (0 >> R)) [target_tm]⊢^{4 * k} (L <{{3}} (0 >> (([1] ^ (2 * k)) +> R)))
reach_BL_O3
    (q : ℕ) (L R : tape) : ((([1] ^ (3 * q)) +> L) <{{3}} R) [target_tm]⊢^{3 * q} (L <{{3}} (([001] ^ q) +> R))
reach_CL_O3
    (q : ℕ) (L R : tape) : ((([1] ^ (3 * q)) +> L) <{{4}} R) [target_tm]⊢^{3 * q} (L <{{4}} (([100] ^ q) +> R))
reach_EL_O3
    (q : ℕ) (L R : tape) : ((([1] ^ (3 * q)) +> L) <{{0}} R) [target_tm]⊢^{3 * q} (L <{{0}} (([010] ^ q) +> R))
step_none_halts_aux
    ∀ s : GuardedStackState StackMode TokL TokR, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 E> 0` | 1 | 1 of 1 cells wrong, 21,206,919 times | `step_none_halts_aux` |
| `0 0 1 A> 1` | 3 | 1 of 3 cells wrong, 21,222,452 times | `step_none_halts_aux` |
| `0 0 1 1 1 1 A> 1` | 6 | 1 of 6 cells wrong, 10,077,150 times | `step_none_halts_aux` |
| `0 0 1 1 1 1 1 0 C> 0 0 0` | 14 | 2 of 10 cells wrong, 1,092 times | `step_none_halts_aux` |
| `0 0 A> 0 0 0 1 0 1 0 1 0 1 0 0 0 0` | 42 | 4 of 15 cells wrong, 143 times | `step_none_halts_aux` |
| `0 0 A> 0 0 1 1 1 1 1 0 0 0 0 0 0 0 0 0` | 68 | 1 of 17 cells wrong, once; always the cell 1 to the right | `step_none_halts_aux` |
| `0 0 1 1 0 1 0 1 A> 0 0 1 0 1 0 1 0 1 0 0 0 0` | 46 | 3 of 20 cells wrong, 4,774 times | `step_none_halts_aux` |
| `00 A> 000101001011111000000000` | 96 | 6 of 25 cells wrong, 1,211 times | `step_none_halts_aux` |

18 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 7.8e12 steps

## Used here

- DeepMind's map ran here for 44,040,191 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.5 steps (trusted).
