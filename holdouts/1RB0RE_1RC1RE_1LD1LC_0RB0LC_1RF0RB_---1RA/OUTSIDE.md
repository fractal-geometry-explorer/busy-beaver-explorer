# What others know about 1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_HHH1RA.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^2.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes odd-length unary blocks $1^{2 s_i + 1}$ separated
> by single zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the
> machine reaches $B([], [0, 1])$ in 16 raw steps, where $B(L, R)$ has state `B` reading the head of
> `encStack R` with `0 :: encStack L` to its left.
>
> ## Accelerated Transition Rules
>
> ```text
> bounceRight(0, [])       = [0, 0]
> bounceRight(0, d :: R)   = (d + 1) :: R
> bounceRight(b + 1, R)    = 0 :: bounceRight(b, R)
>
> scanZeros(a, L, [])              = Halt
> scanZeros(a, L, [0])             = B([], reverse(L) ++ [a + 2, 0])
> scanZeros(a, L, 0 :: 0 :: R)     = scanZeros(a + 2, L, R)
> scanZeros(a, L, 0 :: (b+1) :: R) = B((a + 2) :: L, b :: R)
> scanZeros(a, L, (b + 1) :: R)    = B((a + 1) :: L, bounceRight(b, R))
>
> B(L, [])      -> B([], reverse(L) ++ [0, 0])
> B(L, d :: R)  -> scanZeros(0, replicate(d, 0) ++ L, R)
>
> Start: B([], [0, 1]), reached after 16 raw TM steps
> ```
>
> Restricting to the Poincaré return section $L = []$ eliminates the left stack completely, yielding
> a single-stack transition system $B_{\mathrm{HL}}(R) := B([], R)$ starting at
> $B_{\mathrm{HL}}([0, 1])$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    (init []) [target]⊢* (encode start)
walk_C_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{C}} r) [target]⊢* (l <{{C}} (([1] ^ k) +> r))
d0_to_B
    (L R : List ℕ) : (cfgD0 L R) [target]⊢⁺ (encode (.B L R))
e1_to_B
    (L R : List ℕ) : (cfgE1 L R) [target]⊢⁺ (encode (.B L R))
cMid_nil
    (b : ℕ) (R : List ℕ) : (cfgCMid [] b R) [target]⊢⁺ (cfgD0 [] (b :: R))
cMid_sweep
    (L : List ℕ) (b : ℕ) (R : List ℕ) : (cfgCMid L b R) [target]⊢⁺ (encode (.B [] (L.reverse ++ (b :: R))))
eb_bounce
    (b : ℕ) (l : tape) (R : List ℕ) : (Cfg.headRight E l (encStack (b :: R))) [target]⊢⁺ (Cfg.headRight C l (ListBlank.cons 0 (rAfter b R)))
halt_E0_nil
    (a : ℕ) (L : List ℕ) : ∃ cfg', ReachesStar target (cfgE0 a L []) cfg' ∧ (step target cfg').isNone
rule_A0_nil
    (a : ℕ) (L : List ℕ) : (cfgA0 a L []) [target]⊢⁺ (encode (.B [] (L.reverse ++ [a + 1, 0])))
rule_E0_zero
    (a : ℕ) (L R : List ℕ) : (cfgE0 a L (0 :: R)) [target]⊢⁺ (cfgA0 (a + 1) L R)
rule_A0_zero
    (a : ℕ) (L R : List ℕ) : (cfgA0 a L (0 :: R)) [target]⊢⁺ (cfgE0 (a + 1) L R)
rule_A0_succ
    (a b : ℕ) (L R : List ℕ) : (cfgA0 a L ((b + 1) :: R)) [target]⊢⁺ (encode (.B ((a + 1) :: L) (b :: R)))
rule_E0_succ
    (a b : ℕ) (L R : List ℕ) : (cfgE0 a L ((b + 1) :: R)) [target]⊢⁺ (encode (.B ((a + 1) :: L) (bounceRight b R)))
reaches_scanZeros
    (a : ℕ) (L R : List ℕ) : match scanZeros a L R with | some s' => ReachesPlus target (cfgE0 a L R) (encode s') | none => ∃ cfg', ReachesStar target (cfgE0 a L R) cfg' ∧ (step target cfg').isNone
rule_B_nil
    (L : List ℕ) : (encode (.B L [])) [target]⊢⁺ (encode (.B [] (L.reverse ++ [00])))
rule_B_zero
    (L R : List ℕ) : (encode (.B L (0 :: R))) [target]⊢⁺ (cfgE0 0 L R)
rule_B_succ
    (d : ℕ) (L R : List ℕ) : (encode (.B L ((d + 1) :: R))) [target]⊢⁺ (encode (.B (0 :: L) (d :: R)))
b_peel_d
    (d : ℕ) (L R : List ℕ) : (encode (.B L (d :: R))) [target]⊢⁺ (cfgE0 0 (List.replicate d 0 ++ L) R)
step_accel
    (s : State) : match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone
cMid_cons
    (a : ℕ) (L : List ℕ) (b : ℕ) (R : List ℕ) : (cfgCMid (a :: L) b R) [target]⊢⁺ (cfgCMid L a (b :: R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 0` | 1 | 1 of 1 cells wrong, 18,225,709 times | `halt_E0_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The zone never reaches the right end": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Newer tracker: Chaotic. Screened only.
- Tracker: simulated to: 2.7e12 steps

## Used here

- DeepMind's map ran here for 2,047 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.0 steps (trusted).
