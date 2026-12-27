# What others know about 1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RBHHH.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^83,918 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`
> (<https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB--->,
> `cryptid_8`, `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---`, `suspect_95`).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Canonical configurations:
> S0p(a, b, c) = 0^inf 1 (10)^(a+1) A> 0^(b+1) (10)^(c+1) 01 0^inf
> S0z(a, c)    = 0^inf 1 (10)^(a+1) A> (10)^(c+1) 01 0^inf
> T1(j, m)     = 0^inf E> (10)^(j+1) 1001 0^m 1 0^inf
> T0(j, m)     = 0^inf E> (10)^(j+1) 1001 0^m 11 0^inf
> T11(j, m)    = 0^inf E> (10)^(j+1) 1001 0^m 101 0^inf
> T3(j, m)     = 0^inf E> (10)^(j+1) 1001 0^m 10001 0^inf
> T10(j, m)    = 0^inf E> (10)^(j+1) 1001 0^m 1011 0^inf
> Tn(j)        = 0^inf E> (10)^(j+1) 1001 0^inf
> Ea(n)        = 0^inf A> 11000010 (10)^n 1000101 0^inf
> Eb(k, t)     = 0^inf A> W_29 (0^17 11)^k 0^t 1101 0^inf
> Ec(n)        = 0^inf A> 11000010 (10)^n 1 0^inf
> Ed(k, t)     = 0^inf A> W_29 (0^17 11)^k 0^t 1 0^inf
>
> Accelerated rules:
> S0p(a, 0, c)   -> S0p(0, 2a+1, c+4)
> S0p(a, 1, c)   -> S0p(a+2, 0, c+2)
> S0p(a, 2, c)   -> S0z(a+2, c)
> S0p(a, b+3, c) -> S0p(a+2, b, c)
> S0z(a, 0)      -> T1(0, 2a+3)
> S0z(a, c+1)    -> S0p(0, 2a+4, c)
> T1(j, 0)       -> Tn(0)
> T1(j, 1)       -> T11(0, 2j+7)
> T1(j, 2)       -> S0p(0, 2j+5, 3)
> T1(j, m+3)     -> T1(j+2, m)
> T0(j, 0)       -> S0z(j+1, 0)
> T0(j, 1)       -> Halt
> T0(j, 2)       -> S0z(j+2, 0)
> T0(j, m+3)     -> T0(j+2, m)
> T11(j, 0)      -> T1(0, 2j+6)
> T11(j, 1)      -> T3(0, 2j+7)
> T11(j, 2)      -> Ea(j)
> T11(j, m+3)    -> T11(j+2, m)
> T3(j, 0)       -> T1(0, 2j+8)
> T3(j, 1)       -> T10(0, 2j+7)
> T3(j, 2)       -> Ec(j)
> T3(j, m+3)     -> T3(j+2, m)
> T10(j, 0)      -> T0(0, 2j+6)
> T10(j, 1)      -> Halt
> T10(j, 2)      -> Halt
> T10(j, m+3)    -> T10(j+2, m)
> Tn(j)          -> Tn(j+2)
> Ea(n)          -> Eb(0, 2n+1)
> Eb(k, t)       -> Eb(k+1, t)
> Ec(n)          -> Ed(0, 2n+1)
> Ed(k, t)       -> Ed(k+1, t)
>
> Start: S0p(0, 1, 3), reached after 47 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> `HighLevelState` and `highLevelNext` contract all five `mod 3` sweeps (`S0p`, `T1`, `T11`, `T3`,
> `T10`, `T0`) and eliminate `S0z`, `T0`, `T11`, `T3`, `T10`, `Ea`, and `Ec` into a pure closed-form
> transition map over `S(b, c)` (`S0p(0, b, c)`), `T(m)` (`T1(0, m)`), and the three non-halting
> self-loops `Tn(j)`, `Eb(k, t)`, and `Ed(k, t)`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_S0p 0 1 3)
sweep_D_L_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft D (append ([01] ^ k) l) r) (Cfg.headLeft D l (append ([00] ^ k) r))
sweep_B_R_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([10] ^ k) r)) (Cfg.headRight B (append ([01] ^ k) l) r)
sweep_E_L_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([01] ^ k) l) r) (Cfg.headLeft E l (append ([01] ^ k) r))
sweep_F_R_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([01] ^ k) r)) (Cfg.headRight F (append ([10] ^ k) l) r)
sweep_D_L_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft D (append ([10] ^ k) l) r) (Cfg.headLeft D l (append ([10] ^ k) r))
sweep_A_L_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft SixState.A (append ([10] ^ k) l) r) (Cfg.headLeft SixState.A l (append ([00] ^ k) r))
sweep_A_L_01_w1000
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft SixState.A (append ([01] ^ k) l) (append [1000] r)) (Cfg.headLeft SixState.A l (append [1000] (append ([01] ^ k) r)))
rule_S0z_0
    (a : ℕ) : ReachesPlus target (cfg_S0z a 0) (cfg_T1 0 (2 * a + 3))
rule_S0z_1
    (a c : ℕ) : ReachesPlus target (cfg_S0z a (c + 1)) (cfg_S0p 0 (2 * a + 4) c)
rule_S0p_2
    (a c : ℕ) : ReachesPlus target (cfg_S0p a 0 c) (cfg_S0p 0 (2 * a + 1) (c + 4))
rule_S0p_3
    (a c : ℕ) : ReachesPlus target (cfg_S0p a 1 c) (cfg_S0p (a + 2) 0 (c + 2))
rule_S0p_4
    (a c : ℕ) : ReachesPlus target (cfg_S0p a 2 c) (cfg_S0z (a + 2) c)
rule_S0p_5
    (a b c : ℕ) : ReachesPlus target (cfg_S0p a (b + 3) c) (cfg_S0p (a + 2) b c)
rule_T1_6
    (j : ℕ) : ReachesPlus target (cfg_T1 j 0) (cfg_Tn 0)
rule_T1_7
    (j : ℕ) : ReachesPlus target (cfg_T1 j 1) (cfg_T11 0 (2 * j + 7))
rule_T1_8
    (j : ℕ) : ReachesPlus target (cfg_T1 j 2) (cfg_S0p 0 (2 * j + 5) 3)
rule_T1_9
    (j m : ℕ) : ReachesPlus target (cfg_T1 j (m + 3)) (cfg_T1 (j + 2) m)
rule_T0_10
    (j : ℕ) : ReachesPlus target (cfg_T0 j 0) (cfg_S0z (j + 1) 0)
halt_T0_11
    (j : ℕ) : ∃ cfg', ReachesPlus target (cfg_T0 j 1) cfg' ∧ (step target cfg').isNone
rule_T0_12
    (j : ℕ) : ReachesPlus target (cfg_T0 j 2) (cfg_S0z (j + 2) 0)
rule_T0_13
    (j m : ℕ) : ReachesPlus target (cfg_T0 j (m + 3)) (cfg_T0 (j + 2) m)
rule_T11_14
    (j : ℕ) : ReachesPlus target (cfg_T11 j 0) (cfg_T1 0 (2 * j + 6))
rule_T11_15
    (j : ℕ) : ReachesPlus target (cfg_T11 j 1) (cfg_T3 0 (2 * j + 7))
rule_T11_16
    (j : ℕ) : ReachesPlus target (cfg_T11 j 2) (cfg_Ea j)
rule_T11_17
    (j m : ℕ) : ReachesPlus target (cfg_T11 j (m + 3)) (cfg_T11 (j + 2) m)
rule_T3_18
    (j : ℕ) : ReachesPlus target (cfg_T3 j 0) (cfg_T1 0 (2 * j + 8))
rule_T3_19
    (j : ℕ) : ReachesPlus target (cfg_T3 j 1) (cfg_T10 0 (2 * j + 7))
rule_T3_20
    (j : ℕ) : ReachesPlus target (cfg_T3 j 2) (cfg_Ec j)
rule_T3_21
    (j m : ℕ) : ReachesPlus target (cfg_T3 j (m + 3)) (cfg_T3 (j + 2) m)
rule_T10_22
    (j : ℕ) : ReachesPlus target (cfg_T10 j 0) (cfg_T0 0 (2 * j + 6))
halt_T10_23
    (j : ℕ) : ∃ cfg', ReachesPlus target (cfg_T10 j 1) cfg' ∧ (step target cfg').isNone
halt_T10_24
    (j : ℕ) : ∃ cfg', ReachesPlus target (cfg_T10 j 2) cfg' ∧ (step target cfg').isNone
rule_T10_25
    (j m : ℕ) : ReachesPlus target (cfg_T10 j (m + 3)) (cfg_T10 (j + 2) m)
rule_Tn_26
    (j : ℕ) : ReachesPlus target (cfg_Tn j) (cfg_Tn (j + 2))
rule_Ea_27
    (n : ℕ) : ReachesPlus target (cfg_Ea n) (cfg_Eb 0 (2 * n + 1))
rule_Eb_28
    (k t : ℕ) : ReachesPlus target (cfg_Eb k t) (cfg_Eb (k + 1) t)
rule_Ec_29
    (n : ℕ) : ReachesPlus target (cfg_Ec n) (cfg_Ed 0 (2 * n + 1))
rule_Ed_30
    (k t : ℕ) : ReachesPlus target (cfg_Ed k t) (cfg_Ed (k + 1) t)
to_T1s
    (b : ℕ) : ReachesPlus target (cfg_T1 0 (b + 1)) (cfg_T1s b)
rule_T1s_0
    ReachesPlus target (cfg_T1s 0) (cfg_T11 0 7)
rule_T1s_1
    ReachesPlus target (cfg_T1s 1) (cfg_S0p 0 5 3)
rule_T1s_2
    (m : ℕ) : ReachesPlus target (cfg_T1s (m + 2)) (cfg_T1 2 m)
to_Tns
    (j : ℕ) : ReachesPlus target (cfg_Tn j) (cfg_Tns j)
from_Tns
    (j : ℕ) : ReachesPlus target (cfg_Tns j) (cfg_Tn (j + 2))
step_S0z
    (a c : ℕ) : ∃ cfg', ReachesPlus target (cfg_S0z a c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_S0p
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_S0p a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_T0
    (j m : ℕ) : ∃ cfg', ReachesPlus target (cfg_T0 j m) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_T10
    (j m : ℕ) : ∃ cfg', ReachesPlus target (cfg_T10 j m) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_Ea
    (n : ℕ) : ∃ cfg', ReachesPlus target (cfg_Ea n) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_Eb
    (k t : ℕ) : ∃ cfg', ReachesPlus target (cfg_Eb k t) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_Ec
    (n : ℕ) : ∃ cfg', ReachesPlus target (cfg_Ec n) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_Ed
    (k t : ℕ) : ∃ cfg', ReachesPlus target (cfg_Ed k t) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_T3
    (j m : ℕ) : ∃ cfg', ReachesPlus target (cfg_T3 j m) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_T11
    (j m : ℕ) : ∃ cfg', ReachesPlus target (cfg_T11 j m) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_T1
    (j m : ℕ) : ∃ cfg', ReachesPlus target (cfg_T1 j m) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_T1s
    (b : ℕ) : ∃ cfg', ReachesPlus target (cfg_T1s b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_Tns
    (j : ℕ) : ∃ cfg', ReachesPlus target (cfg_Tns j) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 E> 1 0 1 0 0 1 0 1 1` | 10 | 1 of 9 cells wrong, once; always the cell 8 to the right | `halt_T0_11` |
| `0 E> 1 0 1 0 0 1 0 1 0 1 1` | 12 | 1 of 11 cells wrong, once; always the cell 10 to the right | `halt_T10_23` |
| `0 E> 1 0 1 0 1 0 0 1 0 1 1` | 12 | 2 of 11 cells wrong, once | `halt_T0_11` |
| `0 E> 1 0 1 0 0 1 0 0 1 0 1 1` | 13 | 3 of 12 cells wrong, 27 times | `halt_T10_24` |
| `0 E> 1 0 1 0 1 0 0 1 0 1 0 1 1` | 14 | 3 of 13 cells wrong, once | `halt_T10_23` |
| `0 E> 1 0 1 0 1 0 1 0 0 1 0 1 1` | 14 | 2 of 13 cells wrong, 26 times | `halt_T0_11` |
| `0 E> 1 0 1 0 1 0 0 1 0 0 1 0 1 1` | 15 | 4 of 14 cells wrong, 24,359 times | `halt_T10_24` |
| `0 E> 1 0 1 0 1 0 1 0 0 1 0 1 0 1 1` | 16 | 3 of 15 cells wrong, 25 times | `halt_T10_23` |

82 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "The wall counter y returns to 0 off a multiple of 3": end of a case we reduce to. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---.v#L6): `init:  c0 -->* S0 1 1 0`

## Wiki and community tracker

- Wiki: **Antihydra-like**, Cryptid, probviously non-halting: a random walk of the Antihydra kind (Daniel Yuan, September 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LD 1RC1RF 1LA0RA 0LA0LE 1LD1LA 0RB---](https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---), [1RB0LB 1LC0RE 1LA1LD 0LC--- 0RB0RF 1RE1RB](https://wiki.bbchallenge.org/wiki/1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Antihydra-like cryptid, probviously nonhalting
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 2,621,439 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 327,521 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^134,151,000 steps (native).
- We have our own proved map: `lean/` (state (z, y), halts when map sound; Lean proves only "orbit never stops ⇒ no halt").
