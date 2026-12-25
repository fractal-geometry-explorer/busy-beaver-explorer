# What others know about 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_HHH0LD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^80,301 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 11 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`
> (see <https://wiki.bbchallenge.org/wiki/Space_Needle>)
> (**Space Needle** / **BMO6**, `cryptid_10`, `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD`, `suspect_94`).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(d, k, a, b) := 0^\infty\,1^k\,0\,1^{d+1}\,\mathrm{C}{>}\,1^a\,0\,1^b\,0^\infty$$
> at $C(1, 0, 0, 0)$ in 7 steps, and every $C(d, k, a, b)$ advances in `ReachesPlus` either to
> another $C(d', k', a', b')$ or to a halting configuration (when $d = 0$, $k = 0$, and $a = 0$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(d, k, a, b) = 0^inf 1^k 0 1^{d+1} C> 1^a 0 1^b 0^inf
>
> C(0, 0, 0, b)         -> Halt
> C(0, k+1, 0, b)       -> C(k, 0, 0, b+2)
> C(1, 0, 0, b)         -> C(1, 0, b+1, 0)
> C(1, k+1, 0, b)       -> C(k, 0, 2, b+1)
> C(d+2, k, 0, b)       -> C(d, k+1, 0, b+1)
> C(0, 0, a+1, b)       -> C(a+2, 0, b, 0)
> C(0, k+1, a+1, b)     -> C(k, 0, a+3, b)
> C(d+1, k, a+1, b)     -> C(d, k+1, a+1, b)
>
> Start: C(1, 0, 0, 0), reached after 7 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Eliminating the auxiliary counters $(k, a, b)$ reduces the dynamics to a single-counter map on
> $N(d) := C(d, 0, 0, 0)$ starting at $N(1)$:
> - Every configuration with $a \ge 1$ collapses in closed form via
>   $C(d, k, a + 1, b) \to^+ C(a + 2d + 2k + 2, 0, b, 0)$.
> - From $N(d) = C(d, 0, 0, 0)$, `scanEven` repeatedly halves even $d > 0$ via
>   $(d, b) \mapsto (d / 2 - 1, b + d / 2 + 2)$, halting at $d = 0$, stepping to $N(b + 4)$ at
>   $d = 1$, and stepping to $N(b + 5(\lfloor d / 2 \rfloor - 1) + 9)$ for odd $d \ge 3$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 1 0 0 0)
shift_A_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight A l (append [1] (append ([1] ^ k) r)))
shift_E_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([1] ^ k) r)) (Cfg.headRight E (append ([1] ^ k) l) r)
bounce_A_E
    (d : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append ([1] ^ d) (append [0] l)) (append [1] r)) (Cfg.headRight E (append ([1] ^ d) (append [0] (append [1] l))) r)
step_C_d0_k0_a0
    (b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C 0 0 0 b) cfg' ∧ (step target cfg').isNone
step_C_d0_ksucc_a0
    (k b : ℕ) : ReachesPlus target (cfg_C 0 (k + 1) 0 b) (cfg_C k 0 0 (b + 2))
step_C_d1_k0_a0
    (b : ℕ) : ReachesPlus target (cfg_C 1 0 0 b) (cfg_C 1 0 (b + 1) 0)
step_C_d1_ksucc_a0
    (k b : ℕ) : ReachesPlus target (cfg_C 1 (k + 1) 0 b) (cfg_C k 0 2 (b + 1))
step_C_dadd2_a0
    (d k b : ℕ) : ReachesPlus target (cfg_C (d + 2) k 0 b) (cfg_C d (k + 1) 0 (b + 1))
step_C_d0_k0_asucc
    (a b : ℕ) : ReachesPlus target (cfg_C 0 0 (a + 1) b) (cfg_C (a + 2) 0 b 0)
step_C_d0_ksucc_asucc
    (k a b : ℕ) : ReachesPlus target (cfg_C 0 (k + 1) (a + 1) b) (cfg_C k 0 (a + 3) b)
step_C_dsucc_asucc
    (d k a b : ℕ) : ReachesPlus target (cfg_C (d + 1) k (a + 1) b) (cfg_C d (k + 1) (a + 1) b)
step_C
    (d k a b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C d k a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 C> 0` | 5 | 1 of 3 cells wrong, 12 times | `step_C_d0_k0_a0` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A term D_k is a power of two": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Wiki: **Space Needle**, Cryptid, probviously non-halting (mxdys, January 2025).
- Wiki pages that name it (export of 17 November 2026): [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids), [Fractran](https://wiki.bbchallenge.org/wiki/Fractran), [Space Needle](https://wiki.bbchallenge.org/wiki/Space_Needle).
- Tracker class: Cubic Mess, listed as a cryptid.
- Tracker note: Space Needle. BMO 6. Possible cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 1,179,647 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 334,358 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^334,355 steps (trusted).
- We have our own proved map: `lean/Macro.lean` (state (b, c), halts when b = 1 (a term of Doucette's sequence is a power of 2)).
