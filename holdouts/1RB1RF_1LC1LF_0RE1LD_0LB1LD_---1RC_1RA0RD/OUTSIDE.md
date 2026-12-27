# What others know about 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RF_1LC1LF_0RE1LD_0LB1LD_HHH1RC_1RA0RD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^11.0 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: None; trigger: EQ; shield: None; hazard: not re-measured in our dossiers.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We formalize a closed Collatz-like reduction (`HasFixedArityReduction` and `IsValidAcceleration`) for
> the 6-state, 2-symbol Busy Beaver holdout `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`
> (`1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`, `suspect_33`), listed on the bbchallenge Wiki at
> <https://wiki.bbchallenge.org/wiki/1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD>.
>
> ## Collatz-like Acceleration Rules
>
>  Canonical configuration:
> ```text
> E(a, b, c) := 0^∞ 1 (01)^(b+1) (11)^a 111 A> 1^(c+1) 0^∞   (pat_64)
> ```
>
> Start state (at step 65 from the blank tape):
> ```text
> E(0, 0, 2) = 0^∞ 1 01 111 A> 111 0^∞
> ```
>
> Accelerated transitions:
> ```text
> E(a, 0, 0)         --> E(0, 0, 2a + 5)
> E(a, 0, 1)         --> E(0, 0, 2a + 3)
> E(a, 0, 2)         --> E(0, 0, 2a + 9)
> E(a, 0, 3)         --> E(0, 0, 2a + 7)
> E(a, 0, 4)         --> E(0, 0, 2a + 12)
> E(a, 0, 5)         --> E(0, 0, 2a + 10)
> E(a, 0, 6)         --> Halt
> E(a, 0, c + 7)     --> E(0, a + 4, c + 1)
> E(a, 1, 0)         --> E(0, 2, 2a + 3)
> E(a, 1, 1)         --> E(0, 2, 2a + 1)
> E(a, b + 1, c + 2) --> E(a + 2, b, c)
> E(a, b + 2, 0)     --> E(0, b, 2a + 7)
> E(a, b + 2, 1)     --> E(0, b, 2a + 5)
> ```
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential, shield see family.
>
> *Verdict (heuristic; community analysis, see the wiki page):* wiki rediscovery (RobinCodes *Next
> Steps* list).
>
> *Hazard:* not re-measured in our dossiers
>
> *Simulated horizon:* —
>
> *Why it is hard:* E1 pair of `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_pat_64
    ReachesStar target (init []) (evalTapePattern pat_64 fun k => match k with | 0 => 0 | 1 => 0 | 2 => 2 | _ => 0)
init_reaches_ps
    ∃ cfg₀, ReachesStar target (init []) cfg₀ ∧ IsInPatternSet ps cfg₀
reachesTarget_to_exists
    {s : TapePatternSet (Fin 2) (Fin 6)} {cfg : Cfg (Fin 2) (Fin 6)} {t : Option (Cfg (Fin 2) (Fin 6))} (h : ReachesTarget s cfg t) : ∃ cfg', ReachesPlus target cfg cfg' ∧ (IsInPatternSet s cfg' ∨ (step target cfg').isNone)
rule_1
    (a : ℕ) : ReachesPlus target (cfg_E a 0 0) (cfg_E 0 0 (2 * a + 5))
rule_2
    (a : ℕ) : ReachesPlus target (cfg_E a 0 1) (cfg_E 0 0 (2 * a + 3))
rule_3
    (a : ℕ) : ReachesPlus target (cfg_E a 0 2) (cfg_E 0 0 (2 * a + 9))
rule_4
    (a : ℕ) : ReachesPlus target (cfg_E a 0 3) (cfg_E 0 0 (2 * a + 7))
rule_5
    (a : ℕ) : ReachesPlus target (cfg_E a 0 4) (cfg_E 0 0 (2 * a + 12))
rule_6
    (a : ℕ) : ReachesPlus target (cfg_E a 0 5) (cfg_E 0 0 (2 * a + 10))
rule_7
    (a : ℕ) : ∃ cfg_h, ReachesPlus target (cfg_E a 0 6) cfg_h ∧ (step target cfg_h).isNone
rule_8
    (a c : ℕ) : ReachesPlus target (cfg_E a 0 (c + 7)) (cfg_E 0 (a + 4) (c + 1))
rule_9
    (a : ℕ) : ReachesPlus target (cfg_E a 1 0) (cfg_E 0 2 (2 * a + 3))
rule_10
    (a : ℕ) : ReachesPlus target (cfg_E a 1 1) (cfg_E 0 2 (2 * a + 1))
rule_11
    (a b c : ℕ) : ReachesPlus target (cfg_E a (b + 1) (c + 2)) (cfg_E (a + 2) b c)
rule_12
    (a b : ℕ) : ReachesPlus target (cfg_E a (b + 2) 0) (cfg_E 0 b (2 * a + 7))
rule_13
    (a b : ℕ) : ReachesPlus target (cfg_E a (b + 2) 1) (cfg_E 0 b (2 * a + 5))
```

### Tapes they prove halting

- No tape obtained from: `rule_7`. Read them in their file.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [rwst/bbchallenge: 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD) (3 files name this machine)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)

## Wiki and community tracker

- Wiki: **potential Cryptid**, probviously non-halting by a tape-parity argument, not verified (Racheline, October 2025).
- Wiki pages that name it (export of 17 November 2026): [1RB1RF 1LC1LF 0RE1LD 0LB1LD ---1RC 1RA0RD](https://wiki.bbchallenge.org/wiki/1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)).
- Tracker class: Cubic Mess, listed as a cryptid.
- Tracker note: Potential cryptid (if so, probviously nonhalting cryptid)
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 243,269,631 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23.2 steps (trusted).
- We have our own proved map: `lean/Phases.lean` (state frame map (2–3 per tag), halts when ps(a, c) with c ≤ 1).
