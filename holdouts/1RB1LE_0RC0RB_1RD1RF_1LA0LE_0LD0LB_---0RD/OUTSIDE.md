# What others know about 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_HHH0RD.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: None. Their stated simulation reach: 10^66.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` equivalence proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`, a bilateral base-2 / shifted balanced-base-3
> mixed-radix bi-stack machine.
>
> ## Bi-Stack Arithmetic Model
>
> * **Left stack (`List ElemL`):** packed LSB-first binary blocks `.bin m1 v` (`0 ≤ v < 2^(m1 + 1)`)
>   interleaved with ternary division gates `.tri k` (`÷ 3^(k + 1)`) and boundary bits `.b0`, `.b1`.
>   Draining a chain evaluates `M ↦ (2^(m1 + 1) · M + v) / 3^(k + 1)` while emitting the base-3
>   remainders and flipping binary blocks into doubling gates onto the right stack.
> * **Right stack (`List ElemR`):** binary doubling gates `.dbl k` (`× 2^(k + 1)`) interleaved with
>   packed LSB-first shifted balanced-ternary blocks `.tern d1 x` (`0 ≤ x < 3^(d1 + 1)`, where digit
>   `1` encodes balanced-ternary `0` and matches the infinite blank tail `0000`) and boundary bits
>   `.b0`, `.b1`. Injecting a carry doubles across `.dbl` gates, adds modulo `3^(d1 + 1)` across
>   `.tern` blocks, and on blank-tape overflow writes the minimal shifted balanced-ternary expansion
>   `(3^d - 1) / 2 + c` (`d = ⌈log_3(2c)⌉`).
> * **Halting doorway:** `next` returns `none` on `.halt l r`, reached when the right-moving head
>   encounters a zero-capacity boundary exposing the 3-bit pattern `010`.
>
> See [`artifacts/bb6_mixed_radix_bistack/README.md`][analysis-page]
> for the complete mathematical problem statement, mixed-radix structure, and
> independent verification commands.
>
> [analysis-page]: ../../../../artifacts/bb6_mixed_radix_bistack/README.md

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
reach_init
    ReachesPlus target_tm (init []) (encB [1] [])
rp_R
    {q q' : Fin 6} {h b : Fin 2} {l r : List (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)} (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) (hrest : ReachesStar target_tm (mkCfg q' (popFin r).1 (b :: l) (popFin r).2) c') : ReachesPlus target_tm (mkCfg q h l r) c'
rp_L
    {q q' : Fin 6} {h b : Fin 2} {l r : List (Fin 2)} {c' : Cfg (Fin 2) (Fin 6)} (hM : target_tm q h = some (some q', Stmt.write b Dir.left)) (hrest : ReachesStar target_tm (mkCfg q' (popFin l).1 (popFin l).2 (b :: r)) c') : ReachesPlus target_tm (mkCfg q h l r) c'
reach_B_1
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (1 :: r)) (encB (0 :: l) r)
reach_B_W
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (0 :: 1 :: 1 :: 0 :: r)) (encB (0 :: 1 :: 1 :: 0 :: l) r)
reach_B_A
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (0 :: 1 :: 1 :: 0 :: 1 :: 1 :: r)) (encB (0 :: 0 :: 0 :: 1 :: 1 :: 0 :: l) r)
reach_B_000
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (0 :: 0 :: 0 :: r)) (encD l (0 :: 1 :: 1 :: r))
reach_B_001
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (0 :: 0 :: 1 :: r)) (encD l (0 :: 1 :: 1 :: r))
reach_B_010_halt
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (0 :: 1 :: 0 :: r)) (mkCfg 5 0 (1 :: 0 :: l) r)
reach_B_0111
    (l r : List (Fin 2)) : ReachesPlus target_tm (encB l (0 :: 1 :: 1 :: 1 :: r)) (encD l (0 :: 0 :: 0 :: 0 :: r))
reach_D_00
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (0 :: 0 :: l) r) (encB (0 :: 1 :: l) r)
reach_D_010
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (0 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: r))
reach_D_0110
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (0 :: 1 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: 1 :: r))
reach_D_0111_0
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (0 :: 1 :: 1 :: 1 :: l) (0 :: r)) (encB (1 :: 1 :: 0 :: 0 :: l) (1 :: r))
reach_D_0111_1
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (0 :: 1 :: 1 :: 1 :: l) (1 :: r)) (encD (1 :: 0 :: 0 :: l) (0 :: 0 :: r))
reach_D_10
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (1 :: 0 :: l) r) (encD l (0 :: 0 :: r))
reach_D_110
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (1 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: r))
reach_D_F1
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (0 :: 1 :: 0 :: 1 :: 1 :: 0 :: l) r) (encD l (0 :: 1 :: 1 :: 0 :: 1 :: 1 :: r))
reach_D_111_0
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (1 :: 1 :: 1 :: l) (0 :: r)) (encD (0 :: l) (0 :: 1 :: 1 :: r))
reach_D_111_1
    (l r : List (Fin 2)) : ReachesPlus target_tm (encD (1 :: 1 :: 1 :: l) (1 :: r)) (encD (0 :: l) (0 :: 1 :: 1 :: r))
reach_B_rep1
    (n : ℕ) (l r : List (Fin 2)) : ReachesStar target_tm (encB l (repBits [1] n ++ r)) (encB (repBits [0] n ++ l) r)
exc1_d2
    {r0 r1 : List (Fin 2)} (h1 : ∀ l, ReachesPlus target_tm (encB l r0) (encD l r1)) : ∀ l, ReachesPlus target_tm (encB l ([0110] ++ r0)) (encD l ([0111] ++ r1))
exc1_a
    {r0 r1 r2 : List (Fin 2)} (h1 : ∀ l, ReachesPlus target_tm (encB l r0) (encD l r1)) (h2 : ∀ l, ReachesPlus target_tm (encB l r1) (encD l r2)) : ∀ l, ReachesPlus target_tm (encB l ([011011] ++ r0)) (encD l ([011011] ++ r2))
reach_D_repW
    (d : ℕ) (l r : List (Fin 2)) : ReachesStar target_tm (encD (repBits [0110] d ++ l) r) (encD l (ternBits d 0 ++ r))
evalLeftChain_sound
    ∀ (es : List ElemL), ValidElemsL es → (∀ e ∈ es, match e with | .bin _ _ | .tri _ => True | _ => False) → LeftDrainSpec (evalLeftChain es).1 (toListL es) (revElemRBits (evalLeftChain es).2) ∧ (es ≠ [] → LeftDrainPlus (evalLeftChain es).1 (toListL es) (revElemRBits (evalLeftChain es).2))
sweepB1_sound
    (l : List ElemL) (r : List RNode) : ReachesStar target_tm (encB (toListL l) (toListR r)) (encB (toListL (sweepB1 l r).1) (toListR (sweepB1 l r).2))
singleStepB_sound
    (l : List ElemL) (r : List RNode) : ReachesPlus target_tm (encodeBase (.fwd l r)) (encodeBase (singleStepB l r))
singleStepD_sound
    (l : List ElemL) (r : List RNode) : ReachesPlus target_tm (encodeBase (.rev l r)) (encodeBase (singleStepD l r))
stepModeB_sound
    {l : List ElemL} {r : List RNode} (hl : ValidElemsL l) (hr : ValidRNodes r) : ReachesPlus target_tm (encodeBase (.fwd l r)) (encodeBase (stepModeB l r))
runLeftDrain_sound
    {l taken lRem : List ElemL} {r : List RNode} {bs' : BaseState} (hvt : ValidElemsL taken) (ho : ∀ e ∈ taken, match e with | .bin _ _ | .tri _ => True | _ => False) (hr : ValidRNodes r) (hlb : toListL l = toListL taken ++ toListL lRem) (h : runLeftDrain taken lRem r = some bs') : ReachesPlus target_tm (encodeBase (.rev l r)) (encodeBase bs')
stepModeD_sound
    {l : List ElemL} {r : List RNode} (hl : ValidElemsL l) (hr : ValidRNodes r) : ReachesPlus target_tm (encodeBase (.rev l r)) (encodeBase (stepModeD l r))
```

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 8.0e12 steps

## Used here

- DeepMind's map ran here for 655,359 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 225 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^22,175 steps (trusted).
