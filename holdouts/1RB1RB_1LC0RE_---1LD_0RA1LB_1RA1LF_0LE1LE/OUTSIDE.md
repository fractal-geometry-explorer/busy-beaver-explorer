# What others know about 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RB_1LC0RE_HHH1LD_0RA1LB_1RA1LF_0LE1LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^38,867 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: none; hazard: $P(\text{halt}) \approx 8.6\times10^{-34}$ after 200 eras.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $k \ge 1$, $m \ge 1$, $f \ge 1$:
>
> $$
> C(2k, 2m, f) := 0^\infty \ (11)^k \ 0 \ (11)^m \ 0 \ \mathrm{D}{>} \ 1 \ 1^f \ 0^\infty.
> $$
>
> At the start of every macro step the last counter is $2$ or $5$, so for $a, b \ge 0$ and
> $p \in \lbrace 0, 1 \rbrace$ we set
>
> $$
> D_p(a, b) := C(2a+2, 2b+2, 2+3p).
> $$
>
> Starting from $D_0(2, 0) = C(6, 2, 2)$ (reached after 76 steps from the blank tape), the machine
> follows the map $T$:
>
> $$
> T(D_p(a, b)) = \begin{cases}
>   D_p(a-b-2, 3b+p+4) & \text{if } a \ge b+2, \\
>   D_0(3b+5, 0) & \text{if } a = b+1,\ p = 1, \\
>   D_1(3b+2, 2) & \text{if } a = b+1,\ p = 0, \\
>   \text{Halt} & \text{if } a \le b \le a+1, \\
>   D_1(3a+5, 2) & \text{if } b = a+2,\ p = 1, \\
>   D_0(3a+5, 0) & \text{if } b = a+2,\ p = 0, \\
>   D_{1-p}(b-a-3, 3a+2p+5) & \text{if } b \ge a+3.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Problem 4 — trigger **EQ (2-wide window)**, growth exponential
> ($\gamma\approx1.4589$ per era), shield none.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 8.6\times10^{-34}$ after 200 eras
>
> *Simulated horizon:* 200 eras (exact)
>
> *Why it is hard:* the 669-pattern CTL proof collapses to the 4-rule 2-counter hub `D(a, c)`:
> structural twin of `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` (different orbit)
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_A 3 1 2)
shift_E_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([11] ^ k) l) r) (Cfg.headLeft E l (append ([11] ^ k) r))
shift_E_0110
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E (append [0110] l) (append ([11] ^ k) r)) (Cfg.headRight E (append [0110] (append ([11] ^ k) l)) r)
shift_B_110
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B (append [110] l) (append ([11] ^ k) r)) (Cfg.headRight B (append [110] (append ([11] ^ k) l)) r)
step_macro
    (k m f : ℕ) : ReachesPlus target (cfg_A (k + 1) (m + 2) f) (cfg_A k (m + 1) (f + 6))
step_m1
    (k f : ℕ) : ReachesPlus target (cfg_A (k + 1) 1 f) (cfg_A 0 (k + 1) (f + 3))
step_zero_one
    (d : ℕ) : ∃ cfg', ReachesPlus target (cfg_A 0 1 (d + 1)) cfg' ∧ (step target cfg').isNone
sweep_zero_two
    (r : tape) : ReachesPlus target (Cfg.headRight D (append [0] (append ([11] ^ 2) default)) (append [1] r)) (Cfg.headRight E (append [0110] (append [11] default)) (append [11] r))
sweep_D_zero
    (v : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight D (append [0] (append ([11] ^ (v + 3)) default)) (append [1] r)) (Cfg.headRight E (append [0110] (append ([11] ^ (v + 1)) default)) (append [01111] r))
shift_0110_block
    (a u : ℕ) (r_rem : tape) : ReachesPlus target (Cfg.headRight E (append [0110] (append ([11] ^ a) default)) (append [0] (append ([11] ^ (u + 1)) r_rem))) (Cfg.headRight E (append [0110] (append ([11] ^ (u + 1)) (append [0] (append ([11] ^ a) default)))) r_rem)
finish_0110_even
    (a u : ℕ) : ReachesPlus target (Cfg.headRight E (append [0110] (append ([11] ^ a) default)) (append [0] (append ([11] ^ (u + 1)) default))) (cfg_A a (u + 1) 5)
finish_0110_odd
    (a u : ℕ) : ReachesPlus target (Cfg.headRight E (append [0110] (append ([11] ^ a) default)) (append [0] (append ([11] ^ (u + 1)) (append [1] default)))) (cfg_A a (u + 2) 2)
step_zero_two_even
    (j : ℕ) : ReachesPlus target (cfg_A 0 2 (2 * j + 4)) (cfg_A (j + 4) 1 2)
step_zero_two_odd
    (j : ℕ) : ReachesPlus target (cfg_A 0 2 (2 * j + 5)) (cfg_A (j + 3) 3 5)
step_zero_ge3_even
    (v j : ℕ) : ReachesPlus target (cfg_A 0 (v + 3) (2 * j + 4)) (cfg_A (v + 1) (j + 4) 5)
step_zero_ge3_odd
    (v j : ℕ) : ReachesPlus target (cfg_A 0 (v + 3) (2 * j + 5)) (cfg_A (v + 1) (j + 5) 2)
step_macro_iter
    (n : ℕ) : ∀ k m f, ReachesPlus target (cfg_A (k + n + 2) (m + n + 2) f) (cfg_A (k + 1) (m + 1) (f + 6 * (n + 1)))
step_zero_closed
    (w d : ℕ) : StepsToClosed target ps (cfg_A 0 (w + 1) (d + 4))
step_A_closed
    (k m f : ℕ) (hk : k ≥ 1) (hm : m ≥ 1) (hf : f ≥ 1) : StepsToClosed target ps (cfg_A k m f)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 0 D> 1` | 5 | 1 of 5 cells wrong, 43 times | `step_zero_one` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m34](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m34)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m50](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m50) (3 files name this machine)

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1RB 1LC0RE ---1LD 0RA1LB 1RA1LF 0LE1LE](https://wiki.bbchallenge.org/wiki/1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 3,145,727 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 290,079 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^92,000,000 steps (native).
- We have our own proved map: `lean/Round.lean` (state (i, j, J), halts when i = j or i+1 = j).
