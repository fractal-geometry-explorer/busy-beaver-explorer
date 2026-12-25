# What others know about 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_HHH0RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_HHH0RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Lucy's Moonlight. Their stated simulation reach: 10^108,738 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`
> (bbchallenge `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`, `suspect_41`, redirects to BMO5;
> see <https://wiki.bbchallenge.org/wiki/1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE>).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$B_2(a, b, c) := 0^\infty\,(10)^b\,11\,(10)^{a+1}\,\mathrm{B}{>}\,1^{c+1}\,0^\infty$$
> at $B_2(0, 1, 2)$ in 30 steps, and every configuration in $\{B_2(a, b, c)\}$ steps in
> `ReachesPlus` either to another configuration in the family or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> B2(a, b, c) = 0^inf (10)^b 11 (10)^{a+1} B> 1^{c+1} 0^inf
>
> B2(0, b, 0)         -> B2(0, 1, 2b + 10)
> B2(a + 1, b, 0)     -> B2(a, b, 1)
> B2(a, b, 1)         -> B2(0, 1, 4a + 2b + 14)
> B2(a, 0, 2)         -> Halt
> B2(a, 0, 3)         -> Halt
> B2(a, 0, 4)         -> B2(0, 1, 2a + 12)
> B2(a, 0, 5)         -> B2(0, 1, 2a + 16)
> B2(a, 0, c + 6)     -> B2(0, a + 4, c)
> B2(a, b + 1, c + 2) -> B2(a + 2, b, c)
>
> Start: B2(0, 1, 2), reached after 30 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_pat_B2
    ReachesStar target (init []) (cfg_B2 0 1 2)
init_reaches_ps
    ∃ cfg₀, ReachesStar target (init []) cfg₀ ∧ IsInPatternSet ps cfg₀
reachesTarget_to_exists
    {c₁ : Cfg (Fin 2) (Fin 6)} {t : Option (Cfg (Fin 2) (Fin 6))} (h : ReachesTarget c₁ t) : ∃ cfg', ReachesPlus target c₁ cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
rule_1
    (b : ℕ) : ReachesPlus target (cfg_B2 0 b 0) (cfg_B2 0 1 (2 * b + 10))
rule_2
    (a b : ℕ) : ReachesPlus target (cfg_B2 (a + 1) b 0) (cfg_B2 a b 1)
rule_3
    (a b : ℕ) : ReachesPlus target (cfg_B2 a b 1) (cfg_B2 0 1 (4 * a + 2 * b + 14))
rule_4
    (a : ℕ) : ∃ cfg_h, ReachesPlus target (cfg_B2 a 0 2) cfg_h ∧ (step target cfg_h).isNone
rule_5
    (a : ℕ) : ∃ cfg_h, ReachesPlus target (cfg_B2 a 0 3) cfg_h ∧ (step target cfg_h).isNone
rule_6
    (a : ℕ) : ReachesPlus target (cfg_B2 a 0 4) (cfg_B2 0 1 (2 * a + 12))
rule_7
    (a : ℕ) : ReachesPlus target (cfg_B2 a 0 5) (cfg_B2 0 1 (2 * a + 16))
rule_8
    (a c : ℕ) : ReachesPlus target (cfg_B2 a 0 (c + 6)) (cfg_B2 0 (a + 4) c)
rule_9
    (a b c : ℕ) : ReachesPlus target (cfg_B2 a (b + 1) (c + 2)) (cfg_B2 (a + 2) b c)
```

### Tapes they prove halting

- No tape obtained from: `rule_4`, `rule_5`. Read them in their file.
- Against our open condition "The remainder m_j is 0": no tape obtained. No tape could be sampled. Their rules 4 and 5 are the stops of the map, which our halts-iff already covers.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Wiki: **BMO5, started in C**, the table of BMO5 (1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE) started in state C; its wiki page redirects there (mxdys, August 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LD 1LC0RA 1RA1LB 1LA1LE 1RF0LC ---0RE](https://wiki.bbchallenge.org/wiki/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Potential cryptid, Part of Category 1. BMO 5 (Starting from state C)
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 192,937,983 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^30,105 steps (trusted).
- DeepMind states a deeper reach (10^108,738).
- We have our own proved map: `lean/Orbit.lean` (state N, halts when m = 0 in the inner doubling (K,m) → (2K+4, m−2K−6)).
