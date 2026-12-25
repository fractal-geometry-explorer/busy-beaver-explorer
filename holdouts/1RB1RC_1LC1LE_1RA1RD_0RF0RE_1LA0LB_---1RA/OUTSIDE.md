# What others know about 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_HHH1RA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^50,120 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`
> (`cryptid_6` (`1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA`, `suspect_89`); see
> https://wiki.bbchallenge.org/wiki/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(a, b, c) := 0^\infty\,{<}\mathrm{C}\,1\,(01)^a\,1\,(01)^b\,1\,(01)^c\,0^\infty$$
> at $C(1, 3, 1)$ in 48 steps, and every $C(a, b, c)$ advances in `ReachesPlus` either to another
> $C(a', b', c')$ or to a halting configuration (when $b = 0$, $c = 0$, and $a = 2k$ is even).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(a, b, c) = 0^inf <C 1 (01)^a 1 (01)^b 1 (01)^c 0^inf
>
> C(a, b+2, c)  -> C(a+3, b, c)
> C(a, 1, c)    -> C(1, a+2, c+2)
> C(a, 0, c+1)  -> C(1, a+2, c)
> C(2k+1, 0, 0) -> C(1, 3k+6, 1)
> C(2k, 0, 0)   -> Halt
>
> Start: C(1, 3, 1), reached after 48 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 1 3 1)
shift_C_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([01] ^ k) r)) (Cfg.headRight C (append ([11] ^ k) l) r)
shift_E_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([11] ^ k) l) r) (Cfg.headLeft E l (append ([10] ^ k) r))
step_C_b_ge2
    (a b c : ℕ) : ReachesPlus target (cfg_C a (b + 2) c) (cfg_C (a + 3) b c)
step_C_b1
    (a c : ℕ) : ReachesPlus target (cfg_C a 1 c) (cfg_C 1 (a + 2) (c + 2))
step_C_b0_c_ge1
    (a c : ℕ) : ReachesPlus target (cfg_C a 0 (c + 1)) (cfg_C 1 (a + 2) c)
step_C_b0_c0_to_C2
    (a : ℕ) : ReachesPlus target (cfg_C a 0 0) (cfg_C2 1 (a + 2))
step_C2_b_ge2
    (d b : ℕ) : ReachesPlus target (cfg_C2 d (b + 2)) (cfg_C2 (d + 3) b)
countdown_C2
    (k d r : ℕ) : ReachesStar target (cfg_C2 d (2 * k + r)) (cfg_C2 (d + 3 * k) r)
step_C2_b1
    (d : ℕ) : ReachesPlus target (cfg_C2 d 1) (cfg_C 1 (d + 2) 1)
step_C2_b0_halt
    (d : ℕ) : ∃ cfg', ReachesPlus target (cfg_C2 d 0) cfg' ∧ (step target cfg').isNone
step_C_b0_c0_odd
    (k : ℕ) : ReachesPlus target (cfg_C (2 * k + 1) 0 0) (cfg_C 1 (3 * k + 6) 1)
step_C_b0_c0_even_halt
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_C (2 * k) 0 0) cfg' ∧ (step target cfg').isNone
step_C
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_C a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/AntiHydra2.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/AntiHydra2.v#L6): `LHalt:  halts tm (const 0 {{C}}> [0;1]^^(n*2+1) *> [1;1] *> const 0)`
- [verify/AntiHydra2.v, line 153](https://github.com/ccz181078/busycoq/blob/2e09779/verify/AntiHydra2.v#L153)

## Wiki and community tracker

- Wiki: **Hydra/Antihydra variant**, Cryptid, probviously non-halting (mxdys, July 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB1RC 1LC1LE 1RA1RD 0RF0RE 1LA0LB ---1RA](https://wiki.bbchallenge.org/wiki/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: A variant of Hydra and Antihydra
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 251,658,239 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^179,119 steps (trusted).
- We have our own proved map: `lean/Macro.lean` (state r(n, m) | z(k), halts when z(k) with k even).
