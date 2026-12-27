# What others know about 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1LC0RE_1LA1LD_0LCHHH_0RB0RF_1RE1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LB_1LC0RE_1LA1LD_0LCHHH_0RB0RF_1RE1RB.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^80,994 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB`
> (**cryptid_9**, `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB`, `suspect_96`; see
> <https://wiki.bbchallenge.org/wiki/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB>, and exact
> left-right mirror image of `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` (**cryptid_8**, holdout
> `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`, `suspect_95`)).
>
> Starting from the blank tape (`init []`), the trajectory enters a 12-family Collatz-like system
> at $T_1(0, 1)$ in 22 raw TM steps (and reaches the primary hub $S_{0p}(0, 125, 3)$ in 7 macro
> transitions), where every configuration advances in `ReachesPlus` either to another canonical
> configuration or to a halting configuration (`D1 -> ---`).
>
> ## Collatz-like Acceleration Rules
>
> Compacted 2-pattern / 9-rule slice-accelerated system:
>
> ```text
> Consider:
> S0p(a, b, c) = 0^inf 10 (01)^c 01 0^b B> 001 (01)^a 1 0^inf
> T1(j, m)     = 0^inf 1 0^m 1001 (01)^j 0 F> 1 0^inf
> T0(j, m)     = 0^inf 11 0^m 1001 (01)^j 0 F> 1 0^inf
> T11(j, m)    = 0^inf 101 0^m 1001 (01)^j 0 F> 1 0^inf
> T3(j, m)     = 0^inf 10001 0^m 1001 (01)^j 0 F> 1 0^inf
> T10(j, m)    = 0^inf 1101 0^m 1001 (01)^j 0 F> 1 0^inf
> Tn(j)        = 0^inf 1001 (01)^j 0 F> 1 0^inf
> Eb(k, t)     = 0^inf 1011 0^t (11 0^17)^k 1000 (10)^11 0001 B> 1 0^inf
> Ed(k, t)     = 0^inf 1 0^t (11 0^17)^k 1000 (10)^11 0001 B> 1 0^inf
>
> 1. S0p(0, 3k, c)       -> S0p(0, 4k+1, c+4)
>    S0p(0, 3k+1, c)     -> S0p(0, 4k+5, c+6)
>    S0p(0, 3k+2, c+1)   -> S0p(0, 4k+8, c)
>    S0p(0, 3k+2, 0)     -> T1(0, 4k+7)
> 2. T1(0, 3k)           -> Tn(0)
>    T1(0, 3k+1)         -> T11(0, 4k+7)
>    T1(0, 3k+2)         -> S0p(0, 4k+5, 3)
> 3. T11(0, 3k)          -> T1(0, 4k+6)
>    T11(0, 3k+1)        -> T3(0, 4k+7)
>    T11(0, 3k+2)        -> Eb(0, 4k+1)
> 4. T3(0, 3k)           -> T1(0, 4k+8)
>    T3(0, 3k+1)         -> T10(0, 4k+7)
>    T3(0, 3k+2)         -> Ed(0, 4k+1)
> 5. T10(0, 3k)          -> T0(0, 4k+6)
>    T10(0, 3k+1)        -> Halt
>    T10(0, 3k+2)        -> Halt
> 6. T0(0, 3k)           -> T1(0, 4k+5)
>    T0(0, 3k+1)         -> Halt
>    T0(0, 3k+2)         -> T1(0, 4k+7)
> 7. Tn(j)               -> Tn(j+2)
> 8. Eb(k, t)            -> Eb(k+1, t)
> 9. Ed(k, t)            -> Ed(k+1, t)
>
> Start: T1(0, 1) at step 22 (reaches S0p(0, 125, 3) in 7 macro transitions)
> ```
>
> ## High-Level Collatz-like Acceleration
>
> `HighLevelState` and `highLevelNext` contract all five `mod 3` sweeps (`S0p`, `T1`, `T11`, `T3`,
> `T10`, `T0`) and eliminate `S0z`, `T0`, `T11`, `T3`, `T10`, `Ea`, and `Ec` into a pure closed-form
> transition map over `S(b, c)` (`S0p(0, b, c)`), `T(m)` (`T1(0, m)`), and the three non-halting
> self-loops `Tn(j)`, `Eb(k, t)`, and `Ed(k, t)`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 11 longer or further statements are only in the file.

```text
init_reaches_T1
    ReachesPlus target (init []) (cfg_T1 0 1)
init_reaches_S0p
    ReachesPlus target (init []) (cfg_S0p 0 125 3)
sweep_E_R_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([01]^k) r)) (Cfg.headRight E (append ([00]^k) l) r)
sweep_C_L_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft C (append ([10]^k) l) r) (Cfg.headLeft C l (append ([01]^k) r))
sweep_F_R_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([01]^k) r)) (Cfg.headRight F (append ([01]^k) l) r)
sweep_D_L_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft D (append ([01]^k) l) r) (Cfg.headLeft D l (append ([10]^k) r))
sweep_E_R_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([10]^k) r)) (Cfg.headRight E (append ([10]^k) l) r)
sweep_B_R_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([10]^k) r)) (Cfg.headRight B (append ([00]^k) l) r)
sweep_B_R_01_w1000
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B (append [1000] l) (append ([01]^k) r)) (Cfg.headRight B (append [1000] ((append ([01]^k) l))) r)
rule_S0z_0
    (a : ℕ) : ReachesPlus target (cfg_S0z a 0) (cfg_T1 0 (2*a+3))
rule_S0z_1
    (a c : ℕ) : ReachesPlus target (cfg_S0z a (c+1)) (cfg_S0p 0 (2*a+4) c)
rule_S0p_2
    (a c : ℕ) : ReachesPlus target (cfg_S0p a 0 c) (cfg_S0p 0 (2*a+1) (c+4))
rule_S0p_3
    (a c : ℕ) : ReachesPlus target (cfg_S0p a 1 c) (cfg_S0p (a+2) 0 (c+2))
rule_S0p_4
    (a c : ℕ) : ReachesPlus target (cfg_S0p a 2 c) (cfg_S0z (a+2) c)
rule_S0p_5
    (a b c : ℕ) : ReachesPlus target (cfg_S0p a (b+3) c) (cfg_S0p (a+2) b c)
rule_T1_6
    (j : ℕ) : ReachesPlus target (cfg_T1 j 0) (cfg_Tn 0)
rule_T1_7
    (j : ℕ) : ReachesPlus target (cfg_T1 j 1) (cfg_T11 0 (2*j+7))
rule_T1_8
    (j : ℕ) : ReachesPlus target (cfg_T1 j 2) (cfg_S0p 0 (2*j+5) 3)
rule_T1_9
    (j m : ℕ) : ReachesPlus target (cfg_T1 j (m+3)) (cfg_T1 (j+2) m)
rule_T0_10
    (j : ℕ) : ReachesPlus target (cfg_T0 j 0) (cfg_S0z (j+1) 0)
halt_T0_11
    (j : ℕ) : ∃ cfg', ((ReachesPlus target (cfg_T0 j 1) cfg')) ∧ (step target cfg').isNone
rule_T0_12
    (j : ℕ) : ReachesPlus target (cfg_T0 j 2) (cfg_S0z (j+2) 0)
rule_T0_13
    (j m : ℕ) : ReachesPlus target (cfg_T0 j (m+3)) (cfg_T0 (j+2) m)
rule_T11_14
    (j : ℕ) : ReachesPlus target (cfg_T11 j 0) (cfg_T1 0 (2*j+6))
rule_T11_15
    (j : ℕ) : ReachesPlus target (cfg_T11 j 1) (cfg_T3 0 (2*j+7))
rule_T11_16
    (j : ℕ) : ReachesPlus target (cfg_T11 j 2) (cfg_Ea j)
rule_T11_17
    (j m : ℕ) : ReachesPlus target (cfg_T11 j (m+3)) (cfg_T11 (j+2) m)
rule_T3_18
    (j : ℕ) : ReachesPlus target (cfg_T3 j 0) (cfg_T1 0 (2*j+8))
rule_T3_19
    (j : ℕ) : ReachesPlus target (cfg_T3 j 1) (cfg_T10 0 (2*j+7))
rule_T3_20
    (j : ℕ) : ReachesPlus target (cfg_T3 j 2) (cfg_Ec j)
rule_T3_21
    (j m : ℕ) : ReachesPlus target (cfg_T3 j (m+3)) (cfg_T3 (j+2) m)
rule_T10_22
    (j : ℕ) : ReachesPlus target (cfg_T10 j 0) (cfg_T0 0 (2*j+6))
halt_T10_23
    (j : ℕ) : ∃ cfg', ((ReachesPlus target (cfg_T10 j 1) cfg')) ∧ (step target cfg').isNone
halt_T10_24
    (j : ℕ) : ∃ cfg', ((ReachesPlus target (cfg_T10 j 2) cfg')) ∧ (step target cfg').isNone
rule_T10_25
    (j m : ℕ) : ReachesPlus target (cfg_T10 j (m+3)) (cfg_T10 (j+2) m)
rule_Tn_26
    (j : ℕ) : ReachesPlus target (cfg_Tn j) (cfg_Tn (j+2))
rule_Ea_27
    (n : ℕ) : ReachesPlus target (cfg_Ea n) (cfg_Eb 0 (2*n+1))
rule_Eb_28
    (k t : ℕ) : ReachesPlus target (cfg_Eb k t) (cfg_Eb (k+1) t)
rule_Ec_29
    (n : ℕ) : ReachesPlus target (cfg_Ec n) (cfg_Ed 0 (2*n+1))
rule_Ed_30
    (k t : ℕ) : ReachesPlus target (cfg_Ed k t) (cfg_Ed (k+1) t)
countdown_S0p
    (k a b c : ℕ) : ReachesStar target (cfg_S0p a (b + 3 * k) c) (cfg_S0p (a + 2 * k) b c)
countdown_T1
    (k j m : ℕ) : ReachesStar target (cfg_T1 j (m + 3 * k)) (cfg_T1 (j + 2 * k) m)
countdown_T0
    (k j m : ℕ) : ReachesStar target (cfg_T0 j (m + 3 * k)) (cfg_T0 (j + 2 * k) m)
countdown_T11
    (k j m : ℕ) : ReachesStar target (cfg_T11 j (m + 3 * k)) (cfg_T11 (j + 2 * k) m)
countdown_T3
    (k j m : ℕ) : ReachesStar target (cfg_T3 j (m + 3 * k)) (cfg_T3 (j + 2 * k) m)
countdown_T10
    (k j m : ℕ) : ReachesStar target (cfg_T10 j (m + 3 * k)) (cfg_T10 (j + 2 * k) m)
accel_S0p_mod0
    (k c : ℕ) : ReachesPlus target (cfg_S0p 0 (3 * k) c) (cfg_S0p 0 (4 * k + 1) (c + 4))
accel_S0p_mod1
    (k c : ℕ) : ReachesPlus target (cfg_S0p 0 (3 * k + 1) c) (cfg_S0p 0 (4 * k + 5) (c + 6))
accel_S0p_mod2_succ
    (k c : ℕ) : ReachesPlus target (cfg_S0p 0 (3 * k + 2) (c + 1)) (cfg_S0p 0 (4 * k + 8) c)
accel_S0p_mod2_zero
    (k : ℕ) : ReachesPlus target (cfg_S0p 0 (3 * k + 2) 0) (cfg_T1 0 (4 * k + 7))
accel_T1_mod0
    (k : ℕ) : ReachesPlus target (cfg_T1 0 (3 * k)) (cfg_Tn 0)
accel_T1_mod1
    (k : ℕ) : ReachesPlus target (cfg_T1 0 (3 * k + 1)) (cfg_T11 0 (4 * k + 7))
accel_T1_mod2
    (k : ℕ) : ReachesPlus target (cfg_T1 0 (3 * k + 2)) (cfg_S0p 0 (4 * k + 5) 3)
accel_T11_mod0
    (k : ℕ) : ReachesPlus target (cfg_T11 0 (3 * k)) (cfg_T1 0 (4 * k + 6))
accel_T11_mod1
    (k : ℕ) : ReachesPlus target (cfg_T11 0 (3 * k + 1)) (cfg_T3 0 (4 * k + 7))
accel_T11_mod2
    (k : ℕ) : ReachesPlus target (cfg_T11 0 (3 * k + 2)) (cfg_Eb 0 (4 * k + 1))
accel_T3_mod0
    (k : ℕ) : ReachesPlus target (cfg_T3 0 (3 * k)) (cfg_T1 0 (4 * k + 8))
accel_T3_mod1
    (k : ℕ) : ReachesPlus target (cfg_T3 0 (3 * k + 1)) (cfg_T10 0 (4 * k + 7))
accel_T3_mod2
    (k : ℕ) : ReachesPlus target (cfg_T3 0 (3 * k + 2)) (cfg_Ed 0 (4 * k + 1))
accel_T10_mod0
    (k : ℕ) : ReachesPlus target (cfg_T10 0 (3 * k)) (cfg_T0 0 (4 * k + 6))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 0 1 0 0 1 0 F> 1 0` | 10 | 1 of 9 cells wrong, once; always the cell 8 to the left | `halt_T0_11`, `accel_T0_mod1_halt` |
| `1 1 0 1 0 1 0 0 1 0 F> 1 0` | 12 | 2 of 11 cells wrong, once | `halt_T10_23`, `accel_T10_mod1_halt` |
| `1 1 0 1 0 0 1 0 1 0 F> 1 0` | 12 | 3 of 11 cells wrong, 25 times | `halt_T0_11` |
| `1 1 0 1 0 0 1 0 0 1 0 F> 1 0` | 13 | 3 of 12 cells wrong, 25 times | `halt_T10_24`, `accel_T10_mod2_halt` |
| `1 1 0 0 0 0 1 0 0 1 0 F> 1 0 0` | 33 | 2 of 13 cells wrong, 24 times | `accel_T0_mod1_halt` |
| `1 1 0 1 0 1 0 0 1 0 1 0 F> 1 0` | 14 | 4 of 13 cells wrong, 26 times | `halt_T10_23` |
| `1 1 0 1 0 0 1 0 1 0 1 0 F> 1 0` | 14 | 2 of 13 cells wrong, 26 times | `halt_T0_11` |
| `1 1 0 1 0 0 1 0 0 1 0 1 0 F> 1 0` | 15 | 4 of 14 cells wrong, 23,417 times | `halt_T10_24` |

169 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "The counter a runs out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB.v#L6): `S3_Ov2_halt:  halts tm (S3 2 c)`

## Wiki and community tracker

- Wiki: **Antihydra-like**, Cryptid, probviously non-halting: a random walk of the Antihydra kind (Racheline, November 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LB 1LC0RE 1LA1LD 0LC--- 0RB0RF 1RE1RB](https://wiki.bbchallenge.org/wiki/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB), [1RB0LD 1RC1RF 1LA0RA 0LA0LE 1LD1LA 0RB---](https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously nonhalting cryptid, similar to Antihydra
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 2,621,439 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 327,522 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^134,151,000 steps (native).
- We have our own proved map: `lean/` (state (a, m), halts when map sound; Lean proves only "orbit never stops ⇒ no halt").
