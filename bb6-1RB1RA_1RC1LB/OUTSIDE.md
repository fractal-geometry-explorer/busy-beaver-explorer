# What others know about 1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1RC1LB_1LD0RA_HHH0LE_1LC0LF_1RE0LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^17.9 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: POW; shield: partial; hazard: as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`.
>
> Left stack `encStack` encodes digits as `1^{a+1} 0 ...`, and right stack `encStack2` encodes digits
> as `1^{d+1} 00 ...`, ordered from the tape head outward. Starting from `init []`, the machine
> reaches $C(3, [0], [])$ in 19 raw steps, where $C(a, L, R)$ has state `C` reading `0` between
> `encStack (a :: L)` and `(encStack2 R).tail`.
>
> ## Accelerated Transition Rules
>
> ```text
> transferB([], [])      = C(0, [], [])
> transferB(a :: L, [])  = C(a + 1, L, [])
> transferB(L, d :: R)   = transferB(d :: bumpHead L, R)
>
> r := R.headD 0, R' := R.tail
>
> C(0, [], R)            -> Halt
> C(0, 0 :: L, R)        -> transferB((r + 2) :: 0 :: L, R')
> C(0, (b + 1) :: L, R)  -> transferB(b :: L, (r + 2) :: R')
> C(2k + 1, L, R)        -> transferB(bumpHead^[k] L, (r + k + 2) :: R')
> C(2k + 2, [], R)       -> C(k, [], 0 :: (r + k) :: R')
> C(2k + 2, b :: L, R)   -> C(b + k + 1, L, 0 :: (r + k) :: R')
>
> Start: C(3, [0], []), reached after 19 raw TM steps
> ```
>
> Restricting to the Poincaré return section $R = []$ eliminates the right stack completely, yielding
> a single-stack transition system $C_{\mathrm{HL}}(a, L) := C(a, L, [])$ starting at
> $C_{\mathrm{HL}}(3, [0])$.
>
> ## Hardness
>
> *Hardness class:* Problem S4 — trigger **POW**, growth mass-conserving sandpile, shield partial
> (the empty-left configuration $C([],R)$ is unreachable; strict digit positivity at mode $C$).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* as `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`
>
> *Simulated horizon:* family-level
>
> *Why it is hard:* E1 pair of `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD`
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
walk_A
    (k : ℕ) (l r : tape) : (l {{A}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{A}}> r)
walk_B
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{B}} r) [target]⊢* (l <{{B}} (([1] ^ k) +> r))
c_sweep_right
    (K R : List ℕ) (d : ℕ) : (Cfg.headRight C (encStack K) (ListBlank.cons 1 (([1] ^ d) +> (((encStack2 R).cons 0).cons 0)))) [target]⊢⁺ (cfgB (d :: K) R)
rule_B_nil
    (L : List ℕ) : (cfgB L []) [target]⊢⁺ (cfgCR (bumpHead L) [])
reaches_transferB
    (L R : List ℕ) : (cfgB L R) [target]⊢⁺ (encode (transferB L R))
halt_CR_zero_nil
    (R : List ℕ) : ∃ cfg', ReachesStar target (encode (.C 0 [] R)) cfg' ∧ (step target cfg').isNone
rule_CR_zero_zero
    (L R : List ℕ) : (cfgCR (0 :: 0 :: L) R) [target]⊢⁺ (cfgB ((R.headD 0 + 2) :: 0 :: L) R.tail)
rule_CR_zero_succ
    (b : ℕ) (L R : List ℕ) : (cfgCR (0 :: (b + 1) :: L) R) [target]⊢⁺ (cfgB (b :: L) ((R.headD 0 + 2) :: R.tail))
rule_CR_one
    (L R : List ℕ) : (cfgCR (1 :: L) R) [target]⊢⁺ (cfgB L ((R.headD 0 + 2) :: R.tail))
rule_CR_two
    (L R : List ℕ) : (cfgCR (2 :: L) R) [target]⊢⁺ (cfgCR (bumpHead L) (0 :: R.headD 0 :: R.tail))
c_ge3_gen
    (L : List ℕ) (a : ℕ) (r : tape) : (Cfg.headRight C (encStack ((a + 3) :: L)) (ListBlank.cons 0 r)) [target]⊢⁺ (Cfg.headRight C (encStack ((a + 1) :: bumpHead L)) (ListBlank.cons 0 (ListBlank.cons 1 r)))
rule_CR_ge3
    (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfgCR ((a + 3) :: L) (r :: R)) [target]⊢⁺ (cfgCR ((a + 1) :: bumpHead L) ((r + 1) :: R))
rule_CR_ge3_iter
    (k a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfgCR ((2 * k + a + 1) :: L) (r :: R)) [target]⊢* (cfgCR ((a + 1) :: bumpHead^[k] L) ((r + k) :: R))
rule_B_cons
    (d : ℕ) (L R : List ℕ) : (cfgB L (d :: R)) [target]⊢⁺ (cfgB (d :: bumpHead L) R)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 1 C> 0` | 4 | 1 of 4 cells wrong, 3 times; always the cell 2 to the left | `halt_CR_zero_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "N is a power of two at a super step": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../holdouts/HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 606](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L606): proved to halt together with `1RB1RA_1RC1LB_1LD0RA_1RA0LE_---0LF_0RD0LB`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 352,321,535 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^49.4 steps (trusted).
