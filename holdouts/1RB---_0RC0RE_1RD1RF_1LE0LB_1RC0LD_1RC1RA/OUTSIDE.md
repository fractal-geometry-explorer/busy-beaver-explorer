# What others know about 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^9,822 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously halting; trigger: RES; shield: none; hazard: community estimate, not re-measured here: per empty-left-side reset, probability $\approx 3^{-80}$–$3^{-87}$ of entering one of the $2^{13}\cdot 3^{15}$ shortest halting residue sequences (length 107–110, Racheline); @-d's breadth-first search over $\approx 235{,}000$ right-side words found a halting path of length 108 and the halting residue class $A(3^{108}k + 1975700577069254261393123959451562008800234946348086, \varepsilon)$.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`
> (https://wiki.bbchallenge.org/wiki/1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA).
>
> ## Hardness
>
> *Hardness class:* Wiki stack — trigger **RES (a particular sequence of $\approx 107$–$110$ residues
> mod 3 must occur while the left side is empty; wiki)**, growth exponential (the main number is
> multiplied by $8/3$ per era; wiki), shield none (every return to an empty left side is a fresh
> trial).
>
> *Verdict (heuristic; community analysis, see the wiki page):* probviously **halting** (wiki,
> Racheline 2024-11-23: expected halt at $\approx 10^{10^{38.1}}$ steps, far beyond any simulation);
> the wiki treats the four start states `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`/`1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`/`1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`/`1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` as one cryptid.
>
> *Hazard:* community estimate, not re-measured here: per empty-left-side reset, probability
> $\approx 3^{-80}$–$3^{-87}$ of entering one of the $2^{13}\cdot 3^{15}$ shortest halting residue
> sequences (length 107–110, Racheline); @-d's breadth-first search over $\approx 235{,}000$
> right-side words found a halting path of length 108 and the halting residue class
> $A(3^{108}k + 1975700577069254261393123959451562008800234946348086, \varepsilon)$
>
> *Simulated horizon:* community: exhaustive search of the right-side word graph (wiki); here the
> two-sided pair-stack system is certified closed (`HasStackReduction`)
>
> *Why it is hard:* the halting mechanism is explicit and the halting set is a residue class of
> positive density, but reaching it needs $\approx 3^{80}$ independent resets: the archetype of RES
> hardness without a shield
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_nontrivial
    (init []) [target]⊢⁺ evalStackCfg .CR_n_n [(2, 0)] [(0, 0), (0, 0)]
tok_EL_exit_zero
    (R3 : List (ℕ × ℕ)) (L : List ℕ) : (tok_EL [0] R3 L) [target]⊢⁺ cfg_CR_n_n (L.map (fun x => (x, 0))) (bumpPairHead R3)
tok_EL_1
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (L : List ℕ) : (tok_EL (1 :: K1) R3 L) [target]⊢⁺ tok_EL K1 R3 (0 :: L)
tok_EL_2
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (L : List ℕ) : (tok_EL (2 :: K1) R3 (0 :: L)) [target]⊢⁺ tok_EL K1 R3 (0 :: 1 :: L)
tok_EL_add3
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (L : List ℕ) : (tok_EL ((k + 3) :: K1) R3 L) [target]⊢⁺ tok_DR (2 :: k :: K1) R3 L
tok_DR_nil_8
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) : (tok_DR (2 :: K1) R3 []) [target]⊢⁺ tok_EL K1 R3 [01]
tok_DR_zero
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (L1 : List ℕ) : (tok_DR (2 :: K1) R3 (0 :: L1)) [target]⊢⁺ tok_DR (2 :: 1 :: K1) R3 L1
tok_DR_1_nil_28
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) : (tok_DR (2 :: K1) R3 [1]) [target]⊢⁺ tok_EL (1 :: K1) R3 [0001]
tok_DR_succ
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (a : ℕ) (L1 : List ℕ) : (tok_DR (2 :: K1) R3 ((a + 1) :: L1)) [target]⊢⁺ tok_CR (1 :: 1 :: K1) R3 (a :: L1)
tok_CR_1_nil_9
    (K1 : List ℕ) (R3 : List (ℕ × ℕ)) : (tok_CR (1 :: K1) R3 []) [target]⊢⁺ tok_EL K1 R3 [01]
tok_CR_add2_nil_21
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) : (tok_CR ((k + 2) :: K1) R3 []) [target]⊢⁺ tok_EL (k :: K1) R3 [001]
tok_CR_zero
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (L1 : List ℕ) : (tok_CR (k :: K1) R3 (0 :: L1)) [target]⊢⁺ tok_CR ((k + 2) :: K1) R3 L1
tok_CR_1_nil_33
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) : (tok_CR (k :: K1) R3 [1]) [target]⊢⁺ tok_EL (k :: K1) R3 [0001]
tok_CR_1_0
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (L2 : List ℕ) : (tok_CR (k :: K1) R3 (1 :: 0 :: L2)) [target]⊢⁺ tok_CR (1 :: (k + 3) :: K1) R3 L2
tok_CR_1_1_nil_25
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) : (tok_CR (k :: K1) R3 [11]) [target]⊢⁺ tok_EL (k :: K1) R3 [001]
tok_CR_1_add2
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (a : ℕ) (L2 : List ℕ) : (tok_CR (k :: K1) R3 (1 :: (a + 2) :: L2)) [target]⊢⁺ tok_DR (2 :: 1 :: k :: K1) R3 (a :: L2)
tok_CR_add2_halts
    (K : List ℕ) (R3 : List (ℕ × ℕ)) (a : ℕ) (L1 : List ℕ) : ∃ cfg_, ((tok_CR K R3 ((a + 2) :: L1)) [target]⊢⁺ cfg_) ∧ (step target cfg_).isNone
bounce_CR
    (R3 : List (ℕ × ℕ)) (k0 : ℕ) (K_acc : List ℕ) (L : List ℕ) : (∃ cfg_, ((tok_CR ((k0 + 1) :: K_acc) R3 L) [target]⊢⁺ cfg_) ∧ (step target cfg_).isNone) ∨ (∃ K_out L_out, ((tok_CR ((k0 + 1) :: K_acc) R3 L) [target]⊢⁺ tok_EL K_out R3 (0 :: L_out)) ∧ (∃ ext, scores K_out = scores K_acc ++ ext) ∧ (countNonOne K_out + wtL L_out ≤ countNonOne K_acc + wtL L ∨ (countNonOne K_out + wtL L_out ≤ countNonOne K_acc + 1 + wtL L ∧ (k0 ≠ 0 → ∃ d ext, scores K_out = scores K_acc ++ ((K_acc.length, d) :: ext)))))
bounce_DR
    (R3 : List (ℕ × ℕ)) (K_acc : List ℕ) (L : List ℕ) : (∃ cfg_, ((tok_DR (2 :: K_acc) R3 L) [target]⊢⁺ cfg_) ∧ (step target cfg_).isNone) ∨ (∃ K_out L_out, ((tok_DR (2 :: K_acc) R3 L) [target]⊢⁺ tok_EL K_out R3 (0 :: L_out)) ∧ countNonOne K_out + wtL L_out ≤ countNonOne K_acc + wtL L ∧ (∃ ext, scores K_out = scores K_acc ++ ext))
bl_step_macro_len
    (R3 : List (ℕ × ℕ)) (n : ℕ) : ∀ (K : List ℕ), K.length ≤ n → ∀ (L : List ℕ), (∃ cfg_, ((tok_EL K R3 (0 :: L)) [target]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)) ∨ (∃ K' L', ((tok_EL K R3 (0 :: L)) [target]⊢⁺ tok_EL K' R3 (0 :: L')) ∧ countNonOne K' + wtL L' < countNonOne K + wtL L) ∨ (∃ K' L' P x y rest ext, ((tok_EL K R3 (0 :: L)) [target]⊢⁺ tok_EL K' R3 (0 :: L')) ∧ countNonOne K' + wtL L' = countNonOne K + wtL L ∧ PairLt x y ∧ scores K = P ++ (y :: rest) ∧ scores K' = P ++ (x :: ext))
bl_terminates_acc
    (R3 : List (ℕ × ℕ)) (m : ℕ) (ih_m : ∀ (K : List ℕ) (L : List ℕ), countNonOne K + wtL L < m → ∃ cfg_, ((tok_EL K R3 (0 :: L)) [target]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)) (S : List (ℕ × ℕ)) (hacc : Acc (BoundedLex m) S) : ∀ (K : List ℕ) (L : List ℕ), scores K = S → countNonOne K + wtL L = m → ∃ cfg_, ((tok_EL K R3 (0 :: L)) [target]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
bl_terminates_le
    (R3 : List (ℕ × ℕ)) (n : ℕ) : ∀ (m : ℕ), m ≤ n → ∀ (K : List ℕ) (L : List ℕ), countNonOne K + wtL L = m → ∃ cfg_, ((tok_EL K R3 (0 :: L)) [target]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
step_EL_transfer
    (z : ℕ × ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .EL_n_n ((0, 0) :: z :: L) R) [target]⊢⁺ evalStackCfg .EL_n_n (z :: L) ((0, 0) :: R)
tok_EL_0_cons
    (k1 : ℕ) (K2 : List ℕ) (R3 : List (ℕ × ℕ)) (L : List ℕ) : (tok_EL (0 :: k1 :: K2) R3 L) [target]⊢⁺ tok_CR ((k1 + 1) :: K2) R3 L
tok_CR_1_1_cons_25
    (k : ℕ) (K1 : List ℕ) (R3 : List (ℕ × ℕ)) (c : ℕ) (L3 : List ℕ) : (tok_CR (k :: K1) R3 (1 :: 1 :: c :: L3)) [target]⊢⁺ tok_EL (k :: K1) R3 (0 :: 0 :: (c + 2) :: L3)
tok_DR_2_0_closed
    (R3 : List (ℕ × ℕ)) (L : List ℕ) : ∃ cfg_, ((tok_DR [2, 0] R3 L) [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
tok_CR_1_0_closed
    (R3 : List (ℕ × ℕ)) (L : List ℕ) : ∃ cfg_, ((tok_CR [10] R3 L) [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
mode_CR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_CR_n_n L R) [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
mode_EL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_EL_n_n L R) [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
mode_DL_0_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_DL_0_n L R) [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
mode_DR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_DR_n_n L R) [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg_, (cfg [target]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target cfg_).isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 1 1 1` | 2 | 1 of 2 cells wrong, 11,691 times | `tok_CR_add2_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The 3-adic phase orbit never reaches a halt": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid (Racheline, November 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB--- 0RC0RE 1RD1RF 1LE0LB 1RC0LD 1RC1RA](https://wiki.bbchallenge.org/wiki/1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA), [1RB0LC 1RC1RE 1LA0LD 0RB0RA 1RB1RF 1RD---](https://wiki.bbchallenge.org/wiki/1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---), [1RB0RE 1LC0RA 1LA1LD 1LC1LF 0LC0LB 1LE---](https://wiki.bbchallenge.org/wiki/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---), [1RB1RD 1LC0LE 1RA0LB 1RA1RF 0RA0RC 1RE---](https://wiki.bbchallenge.org/wiki/1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---), [1RB1RF 1RC1RA 1LD0LE 1RB0LC 0RB0RD 1RE---](https://wiki.bbchallenge.org/wiki/1RB1RF_1RC1RA_1LD0LE_1RB0LC_0RB0RD_1RE---), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^114,345,000 steps (native).
