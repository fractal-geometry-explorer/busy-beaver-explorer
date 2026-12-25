# What others know about 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RC_1LC0LE_1RD1RC_1LB0RA_HHH0LF_1RD1LF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^6.0 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: POW; shield: partial; hazard: as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`; E3 macro twin of `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` (Halving Tower family).
>
> Each half-tape stack encodes unary blocks $1^{a + 1}$ separated by single zeros (`encStack`),
> ordered from the tape head outward. Starting from `init []`, the machine enters a closed 3-mode
> (`C`, `D`, `D00`) 2nd-order digit-stack system in 5 raw steps, where
>
> * `C(L, R)` has state `C` reading the `0` separator between `encStack L` and `encStack R`,
> * `D(L, R)` has state `D` reading the `0` separator between `encStack L` and `encStack R`,
> * `D00(L, R)` has state `D` reading `0` between `encStack L` and `0 · encStack R`.
>
> ## Accelerated Transition Rules
>
> With `β = bumpHead` (increment the head digit, or push `0` onto an empty stack):
>
> ```text
> C(L, [])                 -> D(β L, [])
> C(L, [0])                -> C(1 :: β L, [])
> C(L, 0 :: (e + 1) :: R)  -> D00(β (β L), e :: R)
> C(L, 0 :: 0 :: R)        -> D00₀(β (β L), [] | R)      (double-zero sub-system, see below)
> C(L, (d + 1) :: R)       -> C(d :: β L, R)
>
> D([], [])                -> C([0, 0], [])
> D([], d :: R)            -> C([d + 1, 0], R)
> D(0 :: L, R)             -> Halt (state E)
> D(1 :: L, R)             -> D00(β L, β R)
> D(2 :: L, [])            -> C(2 :: β L, [])
> D(2 :: L, d :: R)        -> C((d + 3) :: β L, R)
> D((a + 3) :: L, R)       -> D((a + 1) :: β L, β R)
>
> D00([], R)               -> C([0, 0], R)
> D00(0 :: L, R)           -> Halt (state E)
> D00(1 :: L, R)           -> D00(β L, 0 :: R)
> D00(2 :: L, R)           -> C(2 :: β L, R)
> D00((a + 3) :: L, R)     -> D((a + 1) :: β L, 0 :: R)
>
> Start: D([2], []), reached after 5 raw TM steps
> ```
>
> The double-zero case `C(L, 0 :: 0 :: R)` is closed through an inner sub-system `C₀`, `D₀`, `D00₀`
> whose right half-tape is `encRight0 R S`: the digit stack `S` encoded as usual but sealed by
> `0 · encStack R` instead of the blank tape. Its rules mirror the `C`/`D`/`D00` rules
> (`C₀(L, [] | R) -> D(β L, R)` re-enters the main system, `D00₀([1], S | R)` halts), and a
> strong induction on the head digit shows that every inner configuration with all entries of `S`
> positive either halts or returns to the main system (`rule_C_zero_zero_cons`).
>
> ## Hardness
>
> *Hardness class:* Problem S4 — trigger **POW**, growth mass-conserving sandpile, shield partial.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`; E3 macro twin of `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF`
>
> *Simulated horizon:* family-level
>
> *Why it is hard:* see `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_D
    (init []) [target]⊢⁺ (cfg_D [2] [])
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg1 .D [11] [0]
c_walk_right
    (k : ℕ) (l r : tape) : (l {{C}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{C}}> r)
f_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{F}} r) [target]⊢* (l <{{F}} (([1] ^ k) +> r))
rule_C_nil
    (L : List ℕ) : (cfg_C L []) [target]⊢⁺ (cfg_D (bumpHead L) [])
rule_C_zero_nil
    (L : List ℕ) : (cfg_C L [0]) [target]⊢⁺ (cfg_C (1 :: bumpHead L) [])
rule_D_nil_nil
    (cfg_D [] []) [target]⊢⁺ (cfg_C [00] [])
rule_D_zero
    (L R : List ℕ) : ((cfg_D (0 :: L) R) [target]⊢⁺ (cfg_Halt_D L R)) ∧ (step target (cfg_Halt_D L R)).isNone
rule_D_one
    (L R : List ℕ) : (cfg_D (1 :: L) R) [target]⊢⁺ (cfg_D00 (bumpHead L) (bumpHead R))
rule_D_two_nil
    (L : List ℕ) : (cfg_D (2 :: L) []) [target]⊢⁺ (cfg_C (2 :: bumpHead L) [])
rule_D_ge3
    (L R : List ℕ) (a : ℕ) : (cfg_D ((a + 3) :: L) R) [target]⊢⁺ (cfg_D ((a + 1) :: bumpHead L) (bumpHead R))
rule_D00_nil
    (R : List ℕ) : (cfg_D00 [] R) [target]⊢⁺ (cfg_C [00] R)
rule_D00_zero
    (L R : List ℕ) : ((cfg_D00 (0 :: L) R) [target]⊢⁺ (cfg_Halt_D00 L R)) ∧ (step target (cfg_Halt_D00 L R)).isNone
rule_D00_one
    (L R : List ℕ) : (cfg_D00 (1 :: L) R) [target]⊢⁺ (cfg_D00 (bumpHead L) (0 :: R))
rule_D00_two
    (L R : List ℕ) : (cfg_D00 (2 :: L) R) [target]⊢⁺ (cfg_C (2 :: bumpHead L) R)
rule_D00_ge3
    (L R : List ℕ) (a : ℕ) : (cfg_D00 ((a + 3) :: L) R) [target]⊢⁺ (cfg_D ((a + 1) :: bumpHead L) (0 :: R))
rule_C_zero_zero_to_D00_0
    (L R : List ℕ) : (cfg_C L (0 :: 0 :: R)) [target]⊢⁺ (cfg_D00_0 R (bumpHead (bumpHead L)) [])
rule_D00_0_one_nil_halt
    (R R_act : List ℕ) : ((cfg_D00_0 R [1] R_act) [target]⊢⁺ (cfg_Halt_D00_0 R R_act)) ∧ (step target (cfg_Halt_D00_0 R R_act)).isNone
rule_C0_nil
    (R L : List ℕ) : (cfg_C0 R L []) [target]⊢⁺ (cfg_D (bumpHead L) R)
rule_D00_0_two
    (R L R_act : List ℕ) : (cfg_D00_0 R (2 :: L) R_act) [target]⊢⁺ (cfg_C0 R (2 :: bumpHead L) R_act)
rule_D00_0_ge3
    (R L R_act : List ℕ) (a : ℕ) : (cfg_D00_0 R ((a + 3) :: L) R_act) [target]⊢⁺ (cfg_D0 R ((a + 1) :: bumpHead L) (0 :: R_act))
d0_peel_gen
    (R : List ℕ) (a : ℕ) : ∀ (b₀ : ℕ) (L'' : List ℕ) (d : ℕ) (R_pos : List ℕ), Closes (cfg_D0 R ((a + 1) :: (b₀ + 1) :: L'') (d :: List.map (· + 1) R_pos)) ∨ (∃ b₁ d₁, b₁ ≤ b₀ + a / 2 ∧ (cfg_D0 R ((a + 1) :: (b₀ + 1) :: L'') (d :: List.map (· + 1) R_pos)) [target]⊢⁺ (cfg_D00_0 R ((b₁ + 2) :: L'') (List.map (· + 1) (d₁ :: R_pos))))
rule_C_zero_succ_cons
    (L R : List ℕ) (e : ℕ) : (cfg_C L (0 :: (e + 1) :: R)) [target]⊢⁺ (cfg_D00 (bumpHead (bumpHead L)) (e :: R))
rule_C_succ_cons
    (L R : List ℕ) (d : ℕ) : (cfg_C L ((d + 1) :: R)) [target]⊢⁺ (cfg_C (d :: bumpHead L) R)
rule_D_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_D [] (d :: R)) [target]⊢⁺ (cfg_C ((d + 1) :: [0]) R)
rule_D_two_cons
    (L R : List ℕ) (d : ℕ) : (cfg_D (2 :: L) (d :: R)) [target]⊢⁺ (cfg_C ((d + 3) :: bumpHead L) R)
rule_C0_succ_cons
    (R L R_act : List ℕ) (d : ℕ) : (cfg_C0 R L ((d + 1) :: R_act)) [target]⊢⁺ (cfg_C0 R (d :: bumpHead L) R_act)
rule_D0_one_cons
    (R L R_act : List ℕ) (d : ℕ) : (cfg_D0 R (1 :: L) (d :: R_act)) [target]⊢⁺ (cfg_D00_0 R (bumpHead L) ((d + 1) :: R_act))
rule_D0_two_cons
    (R L R_act : List ℕ) (d : ℕ) : (cfg_D0 R (2 :: L) (d :: R_act)) [target]⊢⁺ (cfg_C0 R ((d + 3) :: bumpHead L) R_act)
rule_D0_ge3_cons
    (R L R_act : List ℕ) (a d : ℕ) : (cfg_D0 R ((a + 3) :: L) (d :: R_act)) [target]⊢⁺ (cfg_D0 R ((a + 1) :: bumpHead L) ((d + 1) :: R_act))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 D> 0` | 2 | 1 of 2 cells wrong, 233,156 times; always the cell 2 to the left | `rule_D_zero`, `rule_D00_zero` |
| `0 0 1 1 D> 0` | 6 | 1 of 4 cells wrong, 20,523 times | `rule_D00_0_one_nil_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A carry of value 2^t - 1 or 2^t - 2 at the end": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_CarryWaveShort.v, line 10](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_CarryWaveShort.v#L10): `to_zig:  wave i (2+n) (put L y) R -[i]=> zig i (1+y) n 1 L R`
- [verify/Eqv_v3.v, line 8685](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8685): proved to halt together with `1RB1RC_1RC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF`

## Other repositories

- [Yeyito777/bbchallenge-discoveries: bb6-reductions/g16](https://github.com/Yeyito777/bbchallenge-discoveries/tree/36e60d3/bb6-reductions/g16) (9 files name this machine)

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 32,505,855 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^53.0 steps (trusted).
