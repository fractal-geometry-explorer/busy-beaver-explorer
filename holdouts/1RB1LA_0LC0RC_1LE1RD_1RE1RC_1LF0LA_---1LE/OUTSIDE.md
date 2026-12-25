# What others know about 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_HHH1LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_HHH1LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^71,740 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 56 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`
> (see <https://wiki.bbchallenge.org/wiki/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE>)
> (`cryptid_19`, `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE`, `suspect_83`, **The Sheep Machine**).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$P(m, k) := 0^\infty\,1^m\,\mathrm{E}{>}\,1\,1^k\,0^\infty$$
> at $P(0, 2)$ in 6 steps, and every $P(m, k)$ advances in `ReachesPlus` either to another
> $P(m', k')$ or to a halting configuration (when $m = 1$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> P(m, k) = 0^inf 1^m E> 1 1^k 0^inf
>
> P(0, 0)    -> P(0, 2)
> P(0, k+1)  -> P(2, k)
> P(1, k)    -> Halt
> P(2m+2, k) -> P(3m+k+3, 1)
> P(2m+3, k) -> P(m, m+k+4)
>
> Start: P(0, 2), reached after 6 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_P 0 2)
shift_A_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight A l (append [1] (append ([1] ^ k) r)))
sweep_A_0
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight A l (append [0] (append ([1] ^ (k + 1)) r)))
shift_CD_even
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([1] ^ (2 * k)) r)) (Cfg.headRight C (append ([1] ^ (2 * k)) l) r)
sweep_CD_odd
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight C l (append ([1] ^ (2 * k + 1)) (append [0] r))) (Cfg.headRight E (append ([1] ^ (2 * k + 2)) l) r)
sweep_CD_even
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight C l (append ([1] ^ (2 * k + 2)) (append [0] r))) (Cfg.headRight E (append ([1] ^ (2 * k + 1)) l) (append [11] r))
subcycle_step
    (m i : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight E (append ([1] ^ (2 * m + 2)) (append [0] (append ([1] ^ i) default))) (append [1] r)) (Cfg.headRight E (append ([1] ^ (2 * m + 2)) (append [0] (append ([1] ^ (i + 1)) default))) r)
subcycle
    (m i k : ℕ) : ReachesPlus target (cfg_interm_on m i (k + 1)) (cfg_interm_on m (i + 1) k)
subcycle_iter
    (m i k : ℕ) : ReachesStar target (cfg_interm_on m i k) (cfg_interm_on m (i + k) 0)
subcycle_close
    (m i : ℕ) : ReachesPlus target (cfg_interm_on m i 0) (cfg_interm_off m (i + 1))
peel_interm
    (m i : ℕ) : ReachesPlus target (cfg_interm_off (m + 1) i) (cfg_interm_on m i 2)
finalize_m0
    (i : ℕ) : ReachesPlus target (cfg_interm_on 0 i 0) (cfg_P (i + 3) 1)
drain_even
    (m i : ℕ) : ReachesPlus target (cfg_interm_on m i 0) (cfg_P (3 * m + i + 3) 1)
descent_step
    (s i k : ℕ) : ReachesPlus target (cfg_interm_odd (s + 1) i k) (cfg_interm_odd s (i + 1) (k + 1))
descent_iter
    (m i k : ℕ) : ReachesPlus target (cfg_interm_odd (m + 1) i k) (cfg_interm_odd 0 (i + m + 1) (k + m + 1))
base_odd
    (i k : ℕ) : ReachesPlus target (cfg_interm_odd 0 (i + 1) k) (cfg_P i (k + 3))
step_P_m0_k0
    ReachesPlus target (cfg_P 0 0) (cfg_P 0 2)
step_P_m0_ksucc
    (k : ℕ) : ReachesPlus target (cfg_P 0 (k + 1)) (cfg_P 2 k)
step_P_m1
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_P 1 k) cfg' ∧ (step target cfg').isNone
step_P_even
    (m k : ℕ) : ReachesPlus target (cfg_P (2 * m + 2) k) (cfg_P (3 * m + k + 3) 1)
step_P_odd
    (m k : ℕ) : ReachesPlus target (cfg_P (2 * m + 3) k) (cfg_P m (m + k + 4))
step_P
    (m k : ℕ) : ∃ cfg', ReachesPlus target (cfg_P m k) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 1 E> 1` | 8 | 1 of 4 cells wrong, 3 times | `step_P_m1` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "p + 3 a power of two": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 10449](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L10449): proved to halt together with `1LB1RA_1LC0LE_1RD0RA_---1RC_1RC1LF_1LC1LE`

## Other repositories

- [rwst/bbchallenge: 1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE) (2 files name this machine)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)

## Wiki and community tracker

- Wiki: **Space Needle-like**, Cryptid, probviously non-halting (sheep, April 2026).
- Wiki pages that name it (export of 17 November 2026): [1RB1LA 0LC0RC 1LE1RD 1RE1RC 1LF0LA ---1LE](https://wiki.bbchallenge.org/wiki/1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids), [Space Needle](https://wiki.bbchallenge.org/wiki/Space_Needle).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 4,194,303 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 253,261 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^253,258 steps (trusted).
- We have our own proved map: `lean/Reduction.lean` (state (p, q), halts when p = 1 (q = 1 and p+3 a power of 2)).
