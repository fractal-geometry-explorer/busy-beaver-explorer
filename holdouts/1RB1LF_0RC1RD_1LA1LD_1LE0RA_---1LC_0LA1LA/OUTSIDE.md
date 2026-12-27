# What others know about 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LF_0RC1RD_1LA1LD_1LE0RA_HHH1LC_0LA1LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^4,914 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: none; hazard: $P(\text{halt}) \approx 1.6\times10^{-31}$ after 200 eras, geometric tail.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We define the configuration for $a \ge 0$, $b \ge 6$:
>
> $$
> C(a, b) := 0^\infty \ 110 \ \mathrm{A}{>} \ (11)^a \ 0 \ 1^b \ 0^\infty.
> $$
>
> Starting from $C(0, 9)$ (reached after 74 steps from the blank tape), the machine follows the map
> $T$:
>
> $$
> T(C(a, b)) = \begin{cases}
>   C(k+1, 9) & \text{if } a = 0,\ b = 2k+6, \\
>   C(a-k+3, 6k+12) & \text{if } a \ge 1,\ b = 2k+6,\ k \le a+2, \\
>   \text{Halt} & \text{if } a \ge 1,\ b = 2k+6,\ k \in \lbrace a+3, a+4 \rbrace, \\
>   C(k-a-4, 6a+33) & \text{if } a \ge 1,\ b = 2k+6,\ k \ge a+5, \\
>   C(k-a, 6a+6) & \text{if } b = 2k+1,\ k > a, \\
>   \text{Halt} & \text{if } b = 2k+1,\ a \in \lbrace k, k+1 \rbrace, \\
>   C(a-k-1, 6k+9) & \text{if } b = 2k+1,\ a \ge k+2.
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Problem 4 — trigger **EQ (2-wide window at turnaround)**, growth exponential
> ($\gamma\approx1.4246$ per era, base 3), shield none.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* $P(\text{halt}) \approx 1.6\times10^{-31}$ after 200 eras, geometric tail
>
> *Simulated horizon:* 200 eras (exact)
>
> *Why it is hard:* base-3 `exp3_step_C_odd/even` cascade coupled to the Euclidean-like reflection
> $(a,b)\mapsto(b-a,3a)$; sits between Baker–Wüstholz and $\times2,\times3$ rigidity
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_pat_C
    ReachesStar target (init []) (cfg_C 0 9)
shift_R
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append [011] (append [0] l)) (append ([11] ^ k) r)) (Cfg.headRight A (append [011] (append [0] (append ([11] ^ k) l))) r)
shift_L_A
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append ([11] ^ k) l) (append [1] r)) (Cfg.headRight A l (append [1] (append ([11] ^ k) r)))
shift_L_F
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F (append ([11] ^ k) l) (append [11] r)) (Cfg.headRight F l (append [11] (append ([11] ^ k) r)))
shift_R_block
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [011] l) (append [0] (append ([11] ^ (k + 1)) r))) (Cfg.headRight A (append [011] (append [0] (append ([11] ^ (k + 1)) l))) r)
shift_L_even
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append ([11] ^ k) (append [0] l))) (append [1] r)) (Cfg.headRight A (append [011] l) (append ([11] ^ k) (append [01] r)))
shift_L_odd
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [01] (append ([11] ^ k) (append [0] l))) (append [1] r)) (Cfg.headRight F l (append [01] (append ([11] ^ k) (append [01] r))))
shift_R_0
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append [011] l) (append [01] (append ([11] ^ k) r))) (Cfg.headRight A (append [011] (append ([11] ^ k) l)) (append [01] r))
even_end
    (m : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append [0] l)) (append [0] (append ([11] ^ (m + 2)) default))) (Cfg.headRight A (append [011] l) (append ([11] ^ m) (append [01] (append ([11] ^ 4) default))))
sweep_L_odd_default
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [01] (append ([11] ^ k) default)) (append [1] r)) (Cfg.headRight A (append [011] default) (append ([11] ^ (k + 1)) (append [01] r)))
odd_collapse
    (a c k : ℕ) (h_k : c + a = k + 1) (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append ([11] ^ a) default)) (append [01] (append ([11] ^ c) (append [0] r)))) (Cfg.headRight A (append [011] default) (append ([11] ^ (k + 1)) (append [0] (append ([1] ^ 6) r))))
sweep_L_odd_even
    (a k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [01] (append ([11] ^ k) (append [0] (append ([11] ^ (a + 1)) (append [0] l))))) (append [1] r)) (Cfg.headRight A (append [011] l) (append ([11] ^ a) (append [01] (append ([11] ^ k) (append [01] r)))))
odd_step
    (b c : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append [0] l)) (append [0] (append ([11] ^ (b + 1)) (append [01] (append ([11] ^ (c + 1)) (append [0] r)))))) (Cfg.headRight A (append [011] l) (append ([11] ^ b) (append [01] (append ([11] ^ c) (append [0] (append ([1] ^ 6) r))))))
unit_step
    (a b : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append [0] (append ([11] ^ (a + 1)) (append [0] l)))) (append [0] (append ([11] ^ (b + 2)) (append [010] r)))) (Cfg.headRight A (append [011] l) (append ([11] ^ a) (append [01] (append ([11] ^ b) (append [0] (append ([1] ^ 9) r))))))
unit_collapse_default
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] default) (append [0] (append ([11] ^ (a + 2)) (append [010] r)))) (Cfg.headRight A (append [011] default) (append ([11] ^ (a + 1)) (append [0] (append ([1] ^ 9) r))))
unit_b1_succ
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append [0] (append ([11] ^ (a + 2)) default))) (append [011010] r)) (Cfg.headRight A (append [011] default) (append ([11] ^ (a + 1)) (append [0] (append ([1] ^ 12) r))))
bounce_0
    (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] default) (append [1] r)) (Cfg.headRight A (append [011] default) (append [01] r))
bounce_succ
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append ([11] ^ (a + 1)) default)) (append [1] r)) (Cfg.headRight A (append [011] (append [0] (append ([11] ^ (a + 1)) default))) (append [01] r))
bounce_0_block
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] default) (append ([11] ^ (a + 1)) r)) (Cfg.headRight A (append [011] default) (append [0] (append ([11] ^ (a + 1)) r)))
bounce_succ_block
    (a b : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append ([11] ^ (a + 1)) default)) (append ([11] ^ (b + 1)) r)) (Cfg.headRight A (append [011] (append [0] (append ([11] ^ (a + 1)) default))) (append [0] (append ([11] ^ (b + 1)) r)))
halt_M3_0
    (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] default) (append [010] r)) (Cfg.headRight E default (append [01111111] r))
halt_M3_1
    (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] default) (append [011010] r)) (Cfg.headRight E default (append [01111111111] r))
halt_M4_0
    (r : tape) : ReachesPlus target (Cfg.headRight A (append [011] (append [0] (append [11] default))) (append [011010] r)) (Cfg.headRight E default (append [01111111111111] r))
M3_reaches
    (c a d : ℕ) : ∃ cfg', ReachesPlus target (cfg_M3 a c d) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
M4_reaches
    (c a b d : ℕ) : ∃ cfg', ReachesPlus target (cfg_M4 a b c d) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_M3_succ_zero
    (c d : ℕ) : ReachesPlus target (cfg_M3 0 (c + 1) d) (cfg_C (c + 1) (d + 6))
step_M3_succ_succ
    (a c d : ℕ) : ReachesPlus target (cfg_M3 (a + 1) (c + 1) d) (cfg_M3 a c (d + 6))
step_closed
    (a b : ℕ) (h_b : b ≥ 6) : ∃ cfg', ReachesPlus target (cfg_C a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8181](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8181): proved to halt together with `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA0RE`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m55](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m55) (2 files name this machine)

## Wiki and community tracker

- Wiki: **potential Cryptid**, found with Gemini by Marco Dos Santos; behaviour not yet analysed on the wiki.
- Wiki pages that name it (export of 17 November 2026): [1RB1LF 0RC1RD 1LA1LD 1LE0RA ---1LC 0LA1LA](https://wiki.bbchallenge.org/wiki/1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 3,145,727 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 290,113 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^92,000,000 steps (native).
- We have our own proved map: `lean/Map.lean` (state (a, c), halts when c − a = 10, 12 (c even) or a − c = 1, 3 (c odd)).
