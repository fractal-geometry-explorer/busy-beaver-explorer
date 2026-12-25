# What others know about 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_HHH0RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Lucy's Moonlight. Their stated simulation reach: 10^10,178 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE`
> (bbchallenge `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE`, `suspect_04`, BMO5;
> see <https://wiki.bbchallenge.org/wiki/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE>).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$A_2(a, b, c) := 0^\infty\,(10)^b\,11\,(10)^{a+1}\,\mathrm{A}{>}\,1^{c+1}\,0^\infty$$
> at $A_2(0, 1, 6)$ in 54 steps, and every configuration in $\{A_2(a, b, c)\}$ steps in
> `ReachesPlus` either to another configuration in the family or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> A2(a, b, c) = 0^inf (10)^b 11 (10)^{a+1} A> 1^{c+1} 0^inf
>
> A2(0, b, 0)         -> A2(0, 1, 2b + 10)
> A2(a + 1, b, 0)     -> A2(a, b, 1)
> A2(a, b, 1)         -> A2(0, 1, 4a + 2b + 14)
> A2(a, 0, 2)         -> Halt
> A2(a, 0, 3)         -> Halt
> A2(a, 0, 4)         -> A2(0, 1, 2a + 12)
> A2(a, 0, 5)         -> A2(0, 1, 2a + 16)
> A2(a, 0, c + 6)     -> A2(0, a + 4, c)
> A2(a, b + 1, c + 2) -> A2(a + 2, b, c)
>
> Start: A2(0, 1, 6), reached after 54 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_pat_A2
    ReachesStar target (init []) (cfg_A2 0 1 6)
init_reaches_ps
    ∃ cfg₀, ReachesStar target (init []) cfg₀ ∧ IsInPatternSet ps cfg₀
reachesTarget_to_exists
    {c₁ : Cfg (Fin 2) (Fin 6)} {t : Option (Cfg (Fin 2) (Fin 6))} (h : ReachesTarget c₁ t) : ∃ cfg', ReachesPlus target c₁ cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
rule_1
    (b : ℕ) : ReachesPlus target (cfg_A2 0 b 0) (cfg_A2 0 1 (2 * b + 10))
rule_2
    (a b : ℕ) : ReachesPlus target (cfg_A2 (a + 1) b 0) (cfg_A2 a b 1)
rule_3
    (a b : ℕ) : ReachesPlus target (cfg_A2 a b 1) (cfg_A2 0 1 (4 * a + 2 * b + 14))
rule_4
    (a : ℕ) : ∃ cfg_h, ReachesPlus target (cfg_A2 a 0 2) cfg_h ∧ (step target cfg_h).isNone
rule_5
    (a : ℕ) : ∃ cfg_h, ReachesPlus target (cfg_A2 a 0 3) cfg_h ∧ (step target cfg_h).isNone
rule_6
    (a : ℕ) : ReachesPlus target (cfg_A2 a 0 4) (cfg_A2 0 1 (2 * a + 12))
rule_7
    (a : ℕ) : ReachesPlus target (cfg_A2 a 0 5) (cfg_A2 0 1 (2 * a + 16))
rule_8
    (a c : ℕ) : ReachesPlus target (cfg_A2 a 0 (c + 6)) (cfg_A2 0 (a + 4) c)
rule_9
    (a b c : ℕ) : ReachesPlus target (cfg_A2 a (b + 1) (c + 2)) (cfg_A2 (a + 2) b c)
```

### Tapes they prove halting

- No tape obtained from: `rule_4`, `rule_5`. Read them in their file.
- Against our open condition "The orbit of 4 lands on 5·2^k - k - 6": no tape obtained. No tape could be sampled. Their rules 4 and 5 are the two stops of the map, which our halts-iff already covers.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE.v#L6): `LOverflow1'':  halts tm (S3 0 n 0)`
- [verify/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE.v, line 288](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE.v#L288): `Halt':  b = ai i -> halts tm (N' i b)`

## Other repositories

- [rwst/bbchallenge: 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/previous-work)

## Wiki and community tracker

- Wiki: **BMO5**, potential Cryptid, chaotic; Beaver Math Olympiad problem 5 (mxdys, August 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LD 1LC0RA 1RA1LB 1LA1LE 1RF0LC ---0RE](https://wiki.bbchallenge.org/wiki/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE), [1RB1LC 1RC0LD 1LA0RB 1LB1LE 1RF0LA ---0RE](https://wiki.bbchallenge.org/wiki/1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE), [1RB1RE 1LC0RA 0RD1LB ---1RC 1LF1RE 0LB0LE](https://wiki.bbchallenge.org/wiki/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE), [1RB1RE 1LC0RA 1RD0LB 1LB1RC 1LF0RD ---0LE](https://wiki.bbchallenge.org/wiki/1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Beaver Math Olympiad](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Potential cryptid, Part of Category 1. BMO 5.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 201,326,591 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^30,050 steps (trusted).
- We have our own proved map: `lean/Iff.lean` (state (n), halts when a macro step halts: n = 5·2^k − k − 6 (closed form checked for n ≤ 200,000)).
