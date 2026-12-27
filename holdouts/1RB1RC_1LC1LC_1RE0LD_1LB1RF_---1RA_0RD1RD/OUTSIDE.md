# What others know about 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RC_1LC1LC_1RE0LD_1LB1RF_HHH1RA_0RD1RD.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^35,189 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: none; hazard: $P(\text{halt}) < 10^{-600}$ (2,001 bits in 6,444 steps).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $a, c \ge 0$:
>
> $$
> C(a, c) := 0^\infty \ 1^{a+2} \ \mathrm{E}{>} \ 110 \ 1^{2c+2} \ 0^\infty.
> $$
>
> Starting from $C(8, 1)$ (reached after 127 steps from the blank tape), with
> $k = \lfloor a / 2 \rfloor$,
> the machine follows the map $T$:
>
> $$
> T(C(a, c)) = \begin{cases}
>   \text{Halt} & \text{if } c = 0, \\
>   C(2, k + 3) & \text{if } c = 1 \text{ and } a \text{ is odd}, \\
>   C(14, 0) & \text{if } a = 0 \text{ and } c = 1, \\
>   C(17, k - 1) & \text{if } a \ge 2 \text{ is even and } c = 1, \\
>   C(3a + 20, d - k - 3) & \text{if } c = d + 2 \text{ and } k + 3 \le d, \\
>   C(6d + 3(a \bmod 2) + 5, k + 2 - d) & \text{if } c = d + 2 \text{ and } d \le k + 2.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential ($\times1.2402$ per step), shield
> none.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) < 10^{-600}$ (2,001 bits in 6,444 steps)
>
> *Simulated horizon:* 6,444 macro-steps (exact)
>
> *Why it is hard:* alternating parity hubs with diagonal drain $\min(v_1,v_2)$; halts iff
> $|v_1-v_2|\in\lbrace 0,1 \rbrace$ with $v_1\ge v_2$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_Odd 2 2 0)
shift_D_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight D l (append ([11] ^ k) r)) (Cfg.headRight D (append ([11] ^ k) l) r)
shift_F_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([11] ^ k) r)) (Cfg.headRight F (append ([11] ^ k) l) r)
shift_B_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B (append ([11] ^ k) l) (append [11011] r)) (Cfg.headRight B l (append [11011] (append ([11] ^ k) r)))
step_F_end
    (l : tape) : ReachesPlus target (Cfg.headRight F l (append [11] default)) (Cfg.headRight B l (append [11011] default))
step_D_end
    (l : tape) : ReachesPlus target (Cfg.headRight D (append [1] l) (append [11] default)) (Cfg.headRight B l (append [11011] default))
step_b0_c0_halt
    (l : tape) : ∃ cfg', ReachesPlus target (Cfg.headRight E l (append [11] (append ([11] ^ 0) (append [011] (append ([11] ^ 0) default))))) cfg' ∧ (step target cfg').isNone
step_b0_c1_to_B
    (a : ℕ) (l_base : tape) : ReachesPlus target (Cfg.headRight E (append [11] (append ([11] ^ a) l_base)) (append [11] (append ([11] ^ 0) (append [011] (append ([11] ^ 1) default))))) (Cfg.headRight B l_base (append [11011] (append ([11] ^ (a + 3)) default)))
step_Even_b0_c1
    (a : ℕ) : ReachesPlus target (cfg_Even a 0 1) (cfg_Odd 2 2 (a + 1))
step_Odd_b0_c1
    (a : ℕ) : ReachesPlus target (cfg_Odd a 0 1) (cfg_Even 1 0 (a + 3))
step_b0_c2_to_B
    (a d : ℕ) (l_base : tape) : ReachesPlus target (Cfg.headRight E (append [11] (append ([11] ^ a) l_base)) (append [11] (append ([11] ^ 0) (append [011] (append ([11] ^ (d + 2)) default))))) (Cfg.headRight B l_base (append [11011] (append ([11] ^ (a + 3)) (append [011] (append ([11] ^ d) default)))))
step_Even_b0_c2
    (a d : ℕ) : ReachesPlus target (cfg_Even a 0 (d + 2)) (cfg_Even 1 (a + 3) d)
step_Odd_b0_c2
    (a d : ℕ) : ReachesPlus target (cfg_Odd a 0 (d + 2)) (cfg_Odd 2 (a + 3) d)
step_b1_c0_gen
    (bp : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight E l (append [11] (append ([11] ^ (bp + 1)) (append [011] (append ([11] ^ 0) default))))) (Cfg.headRight E (append [111] l) (append [11] (append ([11] ^ 0) (append [011] (append ([11] ^ bp) default)))))
step_Even_b1_c0
    (a bp : ℕ) : ReachesPlus target (cfg_Even a (bp + 1) 0) (cfg_Odd (a + 1) 0 bp)
step_Odd_b1_c0
    (a bp : ℕ) : ReachesPlus target (cfg_Odd a (bp + 1) 0) (cfg_Even (a + 2) 0 bp)
step_b1_c1_gen
    (bp cp : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight E l (append [11] (append ([11] ^ (bp + 1)) (append [011] (append ([11] ^ (cp + 1)) default))))) (Cfg.headRight E (append [111111] l) (append [11] (append ([11] ^ bp) (append [011] (append ([11] ^ cp) default)))))
step_Even_b1_c1
    (a bp cp : ℕ) : ReachesPlus target (cfg_Even a (bp + 1) (cp + 1)) (cfg_Even (a + 3) bp cp)
step_Odd_b1_c1
    (a bp cp : ℕ) : ReachesPlus target (cfg_Odd a (bp + 1) (cp + 1)) (cfg_Odd (a + 3) bp cp)
step_Even
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_Even a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_Odd
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_Odd a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 1 1 0 1 1 0 0` | 6 | 1 of 6 cells wrong, 26 times | `step_b0_c0_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m34](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m34) (2 files name this machine)

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1RC 1LC1LC 1RE0LD 1LB1RF ---1RA 0RD1RD](https://wiki.bbchallenge.org/wiki/1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 3,145,727 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 290,333 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^92,000,000 steps (native).
- We have our own proved map: `lean/Macro.lean` (state (k ∈ {P,Q}, u, v), halts when u = v or u = v+1).
