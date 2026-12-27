# What others know about 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_HHH0RA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Lucy's Moonlight. Their stated simulation reach: 10^77,837 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`
> (see <https://wiki.bbchallenge.org/wiki/Lucy%27s_Moonlight>)
> (**Lucy's Moonlight**, `cryptid_5`, `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`, `suspect_86`).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(c, b, a, d) := 0^\infty\,(10)^d\,(1110)^a\,1^b\,10\,(10)^c\,\mathrm{C}{>}\,0^\infty$$
> at $C(0, 0, 0, 0)$ in 2 steps, and every $C(c, b, a, d)$ advances in `ReachesPlus` either to
> another $C(c', b', a', d')$ or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(c, b, a, d) = 0^inf (10)^d (1110)^a 1^b 10 (10)^c C> 0^inf
>
> C(c, b+3, a, d) -> C(c+4, b, a, d)
> C(c, 2, a+1, d) -> C(0, 2c+8, a, d)
> C(c, 2, 0, d+1) -> C(0, 2c+6, 0, d)
> C(c, 2, 0, 0)   -> C(0, 2c+5, 0, 0)
> C(c, 1, a+1, d) -> C(c+3, 0, a+1, d)
> C(c, 1, 0, d+1) -> C(c+3, 0, 0, d+1)
> C(c, 1, 0, 0)   -> C(0, 2c+5, 0, 0)
> C(c, 0, a+2, d) -> C(0, 2c+10, a, d)
> C(c, 0, 1, d+1) -> C(0, 2c+8, 0, d)
> C(c, 0, 1, 0)   -> C(0, 2c+7, 0, 0)
> C(c, 0, 0, d)   -> C(0, 0, (c+d)/2+1, 1)  if (c+d) % 2 = 0
> C(c, 0, 0, d)   -> Halt                   if (c+d) % 2 = 1
>
> Start: C(0, 0, 0, 0), reached after 2 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Eliminating $c$ (via base-$3$ reduction of $b$) and draining $a$ to $0$ reduces the 4-counter
> dynamics $C(c, b, a, d)$ to a single counter $b \in \mathbb{N}$ plus a parity bit
> $p \in \mathrm{Bool}$ representing
> $L(p, b) := C(0, b, 0, \text{if } p \text{ then } 1 \text{ else } 0)$, starting at
> $L(\mathrm{false}, 0)$:
> - `drainA` collapses the $a \ge 1$ cascade from $C(0, b, a, d)$ ($d \in \{0, 1\}$) until $a = 0$.
> - `highLevelNext` advances $L(p, b)$ directly to the next $L(p', b')$ or halts when
>   $p = \mathrm{true}$ and $b \equiv 0 \pmod{3}$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 0 0 0 0)
shift_E_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E (append ([01] ^ k) l) (append [1] r)) (Cfg.headRight E l (append [1] (append ([10] ^ k) r)))
sweep_C_to_E
    (k : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight C (append ([01] ^ k) l) default) (Cfg.headRight E l (append [11] (append ([01] ^ k) default)))
shift_D_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight D (append [0] l) (append ([01] ^ k) r)) (Cfg.headRight D (append [0] (append ([01] ^ k) l)) r)
sweep_D_to_C
    (k : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight D (append [0] l) (append ([01] ^ k) default)) (Cfg.headRight C (append ([01] ^ (k + 2)) l) default)
shift_C_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append [0] l) (append [11] (append ([01] ^ k) r))) (Cfg.headRight C (append [0] (append ([11] ^ k) l)) (append [11] r))
sweep_C_1101
    (k : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight C (append [0] l) (append [11] (append ([01] ^ k) default))) (Cfg.headRight C (append [01] (append ([1] ^ (2 * k + 1)) l)) default)
shift_A_0101
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ (2 * k)) r)) (Cfg.headRight A (append ([0111] ^ k) l) r)
step_C_b_ge3
    (c b a d : ℕ) : ReachesPlus target (cfg_C c (b + 3) a d) (cfg_C (c + 4) b a d)
step_b1_01
    (c : ℕ) (tail : tape) : ReachesPlus target (Cfg.headRight C (append ([01] ^ c) (append [01] (append [101] tail))) default) (Cfg.headRight C (append ([01] ^ (c + 3)) (append [01] (append [01] tail))) default)
step_C_b1_a_succ
    (c a d : ℕ) : ReachesPlus target (cfg_C c 1 (a + 1) d) (cfg_C (c + 3) 0 (a + 1) d)
step_C_b1_d_succ
    (c d : ℕ) : ReachesPlus target (cfg_C c 1 0 (d + 1)) (cfg_C (c + 3) 0 0 (d + 1))
step_C_b1_00
    (c : ℕ) : ReachesPlus target (cfg_C c 1 0 0) (cfg_C 0 (2 * c + 5) 0 0)
step_pure_C_0
    (m : ℕ) (tail : tape) : ReachesPlus target (Cfg.headRight C (append ([01] ^ m) (append [01110] tail)) default) (Cfg.headRight C (append [01] (append ([1] ^ (2 * m + 5)) tail)) default)
step_pure_C_a_ge2
    (m a d : ℕ) : ReachesPlus target (pure_C m (a + 2) d) (cfg_C 0 (2 * m + 8) a d)
step_pure_C_a1_d0
    (m : ℕ) : ReachesPlus target (pure_C m 1 0) (cfg_C 0 (2 * m + 5) 0 0)
step_pure_C_a1_d_succ
    (m d : ℕ) : ReachesPlus target (pure_C m 1 (d + 1)) (cfg_C 0 (2 * m + 6) 0 d)
step_pure_C_a0_to_A
    (m : ℕ) : ReachesPlus target (Cfg.headRight C (append ([01] ^ (m + 1)) default) default) (Cfg.headRight A (append [01] default) (append ([01] ^ (m + 2)) default))
step_pure_C_a0_odd
    (k : ℕ) : ReachesPlus target (Cfg.headRight C (append ([01] ^ (2 * k + 1)) default) default) (cfg_C 0 0 (k + 1) 1)
step_pure_C_a0_even
    (k : ℕ) : ∃ cfg', ReachesPlus target (Cfg.headRight C (append ([01] ^ (2 * k + 2)) default) default) cfg' ∧ (step target cfg').isNone
step_pure_C
    (m a d : ℕ) (hm_pos : m + a ≥ 1) : ∃ cfg', ReachesPlus target (pure_C m a d) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_C
    (c b a d : ℕ) : ∃ cfg', ReachesPlus target (cfg_C c b a d) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 0 1 0 C> 0 0 0 0` | 17 | 1 of 9 cells wrong, 7,828 times | `step_pure_C_a0_even` |
| `0 0 1 0 1 0 1 0 1 0 C> 0 0 0 0` | 25 | 1 of 13 cells wrong, 7,828 times | `step_pure_C_a0_even` |
| `0 0 1 0 1 0 1 0 1 0 1 0 1 0 C> 0 0 0 0` | 33 | 1 of 17 cells wrong, 7,817 times; always the cell 14 to the left | `step_pure_C_a0_even` |
| `0 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 C> 0 0 0 0` | 41 | 1 of 21 cells wrong, 7,817 times; always the cell 18 to the left | `step_pure_C_a0_even` |
| `0010101010101010101010 C> 0000` | 49 | 1 of 25 cells wrong, 7,808 times | `step_pure_C_a0_even` |
| `00101010101010101010101010 C> 0000` | 57 | 1 of 29 cells wrong, 7,807 times; always the cell 26 to the left | `step_pure_C_a0_even` |
| `001010101010101010101010101010 C> 0000` | 65 | 1 of 33 cells wrong, 7,798 times; always the cell 30 to the left | `step_pure_C_a0_even` |
| `0010101010101010101010101010101010 C> 0000` | 73 | 1 of 37 cells wrong, 7,798 times; always the cell 34 to the left | `step_pure_C_a0_even` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [rwst/bbchallenge: 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA) (2 files name this machine)
- [rwst/bbchallenge: 1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA/previous-work)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)
- [sligocki/busy-beaver: rust/src](https://github.com/sligocki/busy-beaver/tree/8c498b4/rust/src)

## Wiki and community tracker

- Wiki: **Lucy's Moonlight**, Cryptid, probviously halting (Racheline, March 2025).
- Wiki pages that name it (export of 17 November 2026): [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids), [Lucy's Moonlight](https://wiki.bbchallenge.org/wiki/Lucy's_Moonlight).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Lucy's Moonlight. Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 226,492,415 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^(1.7·10^2,901) steps (kernel).
- We have our own proved map: `lean/Map.lean` (state (m, n), halts when m = 1 and n ≡ 1 (mod 3)).
