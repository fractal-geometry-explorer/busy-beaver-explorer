# 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB

bbchallenge id 86694. One of the six-state holdouts whose halting from blank tape is open; analyzed by hand (group G02). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 1LB | 0LC |
| C | 1RD | 1LC |
| D | 1RE | 0RA |
| E | 0RF | 1RA |
| F | --- | 1LB |

## What it does

Almost every visited cell is a 1. Sample the run each time the head is in C on the leftmost visited cell reading a
1: the tape is then N ones with exactly one 0 (the hole) at position p (0-based), e.g. at step 800,549,613
`C>1 1^18646 0 1` (N = 18,649, p = 18,647). Between samples the head bounces across the tape (square-root side);
each sample adds one cell on the left and samples get rarer as N grows (logarithmic side).

**The hole map** (proved in Lean for all values, `lean/Map.lean`; in terms of S(p, r) = `C> 1^p 0 1^r` on blank
tape, N = p + r + 1, with p, r >= 1):

| case | next sample | as (N, p) |
|---|---|---|
| p = 1 | S(r+4, 1) | N' = N + 4, p' = N' − 2 |
| p = 2, r = 3m+1 | S(3m+6, 1) | N ≡ 1: N' = N + 4, p' = N' − 2 |
| p = 2, r = 3m+2 | S(3m+5, 2) | N ≡ 2: N' = N + 3, p' = N' − 3 |
| p = 2, r = 3m+3 | **halt** | 3 \| N |
| p = 3k+3 | S(4k+r+6, 1) | N' = N + p/3 + 3, p' = N' − 2 |
| p = 3k+4 | S(4k+r+8, 1) | N' = N + (p−1)/3 + 4, p' = N' − 2 |
| p = 3k+5 | S(k+1, 2k+r+5) | N' = N + 1, p' = (p−2)/3 |

Worked example: (18649, 18647) → (18650, 6215) → (18651, 2071) → (19345, 19343), as the machine does.

**How each case runs** (the rules of `lean/Steps.lean`, proved by `bbtools.symtm` from `py/steps.py`):

- p = 3k+3: the sample builds the block `0 C> 1 (111)^k 0` (`init0`); one pass of 8k+5 steps moves it one cell right
  past a 1 (`drift0`), r+1 times; at the right end each pass of 32k+34 steps eats one 111 and leaves 1111 behind
  (`loop0`), k times; then `final0` makes the next sample.
- p = 3k+4: the same with the block `0 1 1 C> 1 (111)^k 1 0` (`init1`, `drift1`); at the right end `end1z` (k = 0)
  or `end1s` (turns it into the p = 3k+3 block with k−1).
- p = 3k+5: `initD`, then k division rounds `C> 0 1 1 (111)^(m+1) 0 R → 1 C> 0 1 1 (111)^m 0 1 1 R` (8m+13
  steps; one 111 becomes a 1 left of the hole and two 1s right of the next 0), then `endD`.
- p = 1, p = 2: single symbolic runs (`p1`, `p2a`, `p2b`; the halt is `halts_family` in `lean/Rules.lean`).

`Map.lean` iterates the loop rules by induction (`iterate`), sums the step counts in closed form (`cost p r`,
e.g. 8k+11 + (8k+5)(r+1) + 16k(k−1)+34k + 4k+r+17 for p = 3k+3), and proves `sample_step` for all p, r >= 1.

## The recursion in rule form

As the bbchallenge wiki writes Antihydra's: exact tapes, then rules with exact step counts. One family:

    S(p, r) := 0^∞ C> 1^p 0 1^r 0^∞          (p, r ≥ 1)

    0^∞ A> 0^∞     --11-->                              S(3, 1)
    S(1, r)        --6r + 15-->                         S(r + 4, 1)
    S(2, 3m+1)     --8m + 24-->                         S(3m + 6, 1)
    S(2, 3m+2)     --8m + 24-->                         S(3m + 5, 2)
    S(2, 3m+3)     --5m + 22-->                         HALT              (F reads 0)
    S(3k+3, r)     --16k² + 8kr + 38k + 6r + 33-->      S(4k + r + 6, 1)
    S(3k+4, r)     --16k² + 8kr + 54k + 14r + 53-->     S(4k + r + 8, 1)
    S(3k+5, r)     --4k² + 18k + 21-->                  S(k + 1, 2k + r + 5)

Each target is the first S tape reached. Rules and step counts are both proved: `sample_step` (`lean/Map.lean`, the
steps are `cost p r`, here multiplied out), `start_S`, `to_halt` (5m + 21 steps to F on a 0, plus the halting step),
and `halts_iff`. `py/holemap.py rules` checks the polynomials against `cost` and the table against direct simulation
(3,600 tapes including 20 halting ones, and every S tape of the first 10^8 steps of the run). Example: S(26, 1) ->
S(8, 20) -> S(2, 27) -> halt takes 343 + 43 + 62 = 448 steps.

## Status

Open, **reduced in Lean**: `halts_iff : HaltsFromBlank ↔ ∃ n, orb n = none`, where `orb` is the orbit of (3, 1)
(the sample reached at step 11) under the map f above and `none` means it reached the halting case p = 2, 3 | r.
A division chain p → (p−2)/3 → ... ends at 2 only if it starts at 3^k − 1, i.e. at a tape length N = 3^k + 1 (then
the length at p = 2 is N + k − 1, divisible by 3 iff 3 | k). The lengths at end-of-tape samples grow by about 4/3
per step; the map iterated 30,000 times (to 1,874 digits) never reaches p = 2. Heuristically the chance of ever
hitting 3^k + 1 from here is about Σ_{k>=11} 3/(3^k ln(4/3)) ≈ 10^-4: probably non-halting.

- Lean, kernel (no `native_decide`; axioms propext, Classical.choice, Quot.sound):
  - `lean/Map.lean`: `sample_step` (the map with exact step counts, all p, r >= 1), `halts_iff` (the reduction).
  - `lean/Bound.lean`: `no_halt_10_3747`: no halt in the first 10^3747 steps (the kernel follows the proved map for
    30,000 samples, `decide +kernel`, about 25 s).
  - `lean/Rules.lean`: `to_halt`, `halts_family`: from `C> 1 1 0 1^(3m+3)` (blank around) the machine halts.
  - `lean/Blank.lean`: the halting configurations, 10^4 steps from blank (`native_decide`: 10^7).
- Computed: no halt in 10^10 steps (`tools/c/tmrun.c`); `py/holemap.py check` (the map against the machine);
  `bbtools.ctl` K = 2..7 allows a halt (as it must; the halting family is real); n-gram CPS fails.
- No cycle or safe region: the orbit grows without bound and nothing found constrains N mod 3^k, so the reduction
  does not decide the machine.

## Notes for later

- The remaining question is purely arithmetic (does the orbit of (3, 1) under f reach p = 2 with 3 | r?). Pushing
  the orbit further is cheap (`python3 py/holemap.py run K`; in Lean, `check K B` in `lean/Bound.lean`).

## Doucette's form in base 3 (`lean/Doucette.lean`)

At the samples S(p, r) that start a run of divisions write D = p + 1 = 3^v (3a + ρ), ρ ∈ {1, 2}. Proved for every
value: the next start is (D + a + v + r + ρ + 1, 1) (`G_rule`), so D' = D + a + v + 2 + ρ when r = 1. When D = 3^v
the run ends at p = 2, which halts iff v + r ≡ 1 (mod 3) and otherwise goes on to (D + v + r + 2, 1) or
(D + v + r, 2) (`G_pow3`; never taken in the first 20,000 terms). `halts_iff_doucette`: the machine halts from blank
tape iff the sequence (4, 1), (8, 1), (14, 1), (22, 1), ... (`Dorb`) reaches (3^v, r) with v + r ≡ 1 (mod 3); with
r = 1 that needs 3 | v, so not every power of 3 halts. The five machines of this family are listed in
[`tools/sweep/README.md`](../../tools/sweep/README.md).

## A long proved run (27 December 2026)

**Proved in Lean (`native_decide`): no halt in the first 2^330,000,000 - 4 steps**, more than 10^99,339,898
(`no_halt_far_long`, `lean/FarLong.lean`, `lean/check_far.sh`, 15 minutes). At least 9.9·10^8 terms of the sequence were passed.

A step `D` to `D + a + v + ρ + 2` reads only the last v + 1 digits of D, and q^(v+1) b more in D are (q^(v+1) + α) b more in the next
term. So a run of terms on the last digits holds for every number with these digits, and long runs are put together by
halving (`tools/lean/TM/DigitRun.lean`, shared by the five machines of this family). A term D is a tape about D cells
wide, which takes at least D - 4 steps to write (`run_of_term`, `lean/Far.lean`). `no_halt_far` does the same for
2^2,000,000 - 4 steps in a few seconds, in `check.sh`.

The method is that of `tools/doucette/djump.py`, which had followed the sequence for 10^9 terms without a proof. The bound does not
bring a decision nearer: the chance of a halt was already negligible, and nothing found excludes a later power of three.

## Few starts halt (27 December 2026)

**Lean (`few_starts`, `lean/Few.lean`, kernel).** Let the sequence of this machine (Doucette's form) begin at any number. Fewer than
**(4(m + 2R) + 1)^(R + 1)** pairs (D, r) with 4 ≤ D < 2^m and r = 1 or 2 reach a halting power of three within R rounds, for all R and m. This count hardly grows with the number of
starts, which is 2(2^m − 4). Of the starts below 2^(10^9), fewer than one in 10^200,000,000 halts within ten million rounds.

**Why.** Write D = 3^v·a. The next number, together with v and a few more facts (is a = 1, which r), gives D back,
because for a fixed v a larger a gives a larger next number. A number below 2^m has v < m. So every number has few numbers before it, and
few starts lead to the halting powers within R rounds. The general count is `few` in `tools/lean/TM/FewStarts.lean`, shared by the five machines
of the Doucette family.

**Counts.** Halting starts D in [2^k, 2^(k+1)) for k = 3, …, 13, each followed until it is 2^30 times larger (`../1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD/py/few.py`): 4, 3, 0, 0, 1, 0, 2, 0, 0, 1, 1.
So only a handful halts, even among the 8,192 numbers of the last range. This counts starts. It does not say anything about
the one start of the real run, so the machine stays open.

## Pages

- [`pages/holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/explainer.html`](../../pages/holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/explainer.html)
- [`pages/holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/proof-status.html`](../../pages/holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/lean/check.sh
python3 holdouts/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB/py/holemap.py rules    # the rule table and its step counts against direct simulation
```
