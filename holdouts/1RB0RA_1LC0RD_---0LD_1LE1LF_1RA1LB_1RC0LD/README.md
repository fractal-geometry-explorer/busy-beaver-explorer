# 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 75665. One of the six-state holdouts whose halting from blank tape is open (group G09: the visited tape grows like the square root of the step count on both sides).

**What it does.** At every visit to the left end the tape is a uniform block `(001)^n`, a steady 77% of the tape, followed by a binary word: single 1s separated by one or three 0s (`01`, `0001`). The head crosses the block with proved shift rules; the binary word is rewritten every round trip like a cellular automaton, with no known rule. The halt (C0) needs E on a 1 with two 0s to its left, which no run has shown. Decision: never halts, by an outside Rocq proof (see below).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 0RD |
| C | --- | 0LD |
| D | 1LE | 1LF |
| E | 1RA | 1LB |
| F | 1RC | 0LD |

## Decided upstream (2 December 2026): never halts

busycoq's maintainer proved it directly in the BB6 branch: [`verify/SpaghettiS16FAR.v`](https://github.com/ccz181078/busycoq/blob/69c20cb/verify/SpaghettiS16FAR.v)
(commit 69c20cb, "Prove Spaghetti S16 nonhalting with a generated FAR classifier"). The theorem
`SpaghettiS16.nonhalt : ~ halts tm c0` is stated for `1LB0LA_1RC0LD_---0RD_1RE1RF_1LA1RB_1LC0RD`, the mirror
image of this machine, which halts exactly when this one does. Compiled here on 3 December 2026 (Coq 8.20.1, 46 s);
`Print Assumptions` lists only the PrimInt63/Uint63 and PArray primitives, and the final `native_check_eq` was
evaluated by the bytecode machine because the native compiler is off here. The proof is a finite-automata
reduction: a generated automaton recognises a set of configurations that holds the start, is closed under the
machine's steps and holds no halting configuration, so the binary word on the right, which looked like an
unexplained cellular automaton, stays inside a regular language.

## How the upstream proof works (studied 3 December 2026)

Recompiled here at busycoq BB6 69c20cb with Coq 8.20.1 (37 s; `Print Assumptions` lists only the PrimInt63/Uint63 and
PArray primitives). The file has about 150 lines, and nearly all of them are a *generator*. The proof itself is busycoq's
generic FAR checker (`verify/CTL.v`, module `FAR`). That checker takes any computable DFA transition function
(`dfa_trans : K -> Sym -> dir -> global_state -> K * global_state`), explores it lazily, and checks that the tape
language it defines contains the start, is closed under the machine's steps and contains no halting configuration.
Soundness does not depend on how the DFA was found: hash collisions or bad sampling can only make the check fail.

**What the generator does** (the theorem is about the mirror image, so "west" below is this machine's left end):

1. *The binary zone is a number.* After a rightward sweep the zone reads as 4-cell tokens. The file's `digits`
   writes digit 0 as `1100` and digit 1 as `1110`, and `parse` reads them back with the least significant digit at the
   east end. The rest of the tape is the end marker `10110`, the block `(110)^n` and a few junk cells (`j`).
2. *Sample round trips.* `example` builds a synthetic tape
   `10110 (110)^32 [junk j] [high digits p] [low digits u] [fixed east tail]` and runs the machine from the east end
   in state D until it returns there (at most 100,000 steps). It then reads the new tape back as a pair `(j', p')`.
   `normalize` keeps only the top 1 to 19 bits of `p'`; how many depends on the junk. The comment says these are
   "enough high bits to distinguish future west-end behaviour".
3. *Explore the abstraction.* `explore` starts from `(1, 901018)` and follows every new `(j, p)` pair, trying 32 low-digit
   words `u` at the start and 4 later ("to exercise the distinct input ports"). Instrumented here: it closes after
   **348 abstract states**, with no new state left to visit.
4. *Learn an NFA from crossing histories.* While these sample runs execute, every cell boundary gets a label: its
   place in the synthetic tape's grammar (`tag`), plus a hash of the states in which the head has crossed it during this
   round trip (`hist`). Each time a cell is left eastward, the edge `label(x) --bit--> label(x+1)` is added. The
   result is a nondeterministic automaton whose paths spell the tapes that one round trip can produce.
5. *Transient and DFA.* `prefixes` records the exact tape prefixes of the first 155,479 steps from blank. The DFA
   state is a pair: the hash of a subset of NFA vertices (subset construction, done lazily and cached inside the
   checker's global state), and the exact prefix while it is still one of the recorded ones. When the prefix leaves
   that set, it falls into a sink.

**What it says about the machine.** The method needs every round trip to be a finite transduction. Measured by
`tools/c/xseq.c`, counting epochs at left-end extensions: across 5,719 epochs in 10^8 steps, no boundary is crossed
more than 36 times in an epoch, and only 117 distinct crossing sequences occur in the second half of the run, none of
them new. The divide-by-3 law below is a guess at why so few bits are needed. The proof does not depend on it.

**The divide-by-3 law (observed here, `py/div3.py`).** Read the zone at a visit to the right end as a binary number
`a` with `L` digits (token `0110` = 0, `0111` = 1, most significant digit at the left). In most cases the zone one
right-end visit later has `L+1` digits, and its number `b` satisfies

    3 b = a + m 2^L,   m in {2, 3, 4}

Exactly one `m` in {2, 3, 4} makes the right side divisible by 3, so the law is deterministic. Up to 8·10^7 steps it
holds for all 81 consecutive pairs that parse with tail `100` (m = 2: 37, m = 3: 28, m = 4: 16). In 13 more pairs the
junk cells changed from `111` to nothing, and the law was not checked. In fractions, `x = a/2^L` goes to
`x' = (x + m)/6`. So one round trip divides the number by 3 starting from its west end, which a finite-state sweep can
do (the remainder is the state). The top bits of the result depend only on `m` and the top bits of `a`. That is why
an abstraction that keeps a few top bits, and branches over the low digits, can close.

**Does it carry over?** We ran the same crossing-sequence screen on all 608 holdouts (10^8 steps, both ends; results
in the project files, `notes/xseq-screen-608-20261203.txt`). Bounded crossings are common: 262 machines have, at one
end, at most 400 distinct sequences and none new in the second half. Most of these are plain bouncers, where the
crossings were never the obstacle. Among the 17 machines labelled Spaghetti, only this one passes. The other 16 have
3,300 to 590,000 distinct crossing sequences per half-run (at their better end), and most of those are new in the second
half. Their round trips are not finite transductions at this scale, so this generator, which learns from crossing
histories, would not close for them without a different idea. The screen is not a test for FAR in general:
`1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` fails it badly (470,000 sequences), yet it now has a FAR proof with a
hand-designed DFA (below). The
general lesson for this repository: busycoq accepts a FAR certificate whose DFA is *computed* (lazily, with a
global cache) rather than listed. The commit before this one (011f8d6) also rewrote the earlier recursive proof of
`1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` as such a FAR certificate, with a hand-written DFA of about 40 classes.
So any invariant that can be read by a finite automaton over each side of the tape, even one with a very large
state count, can be submitted this way.

## The sweeps

A visit to the right end adds 3 cells; a visit to the left end adds 10 to 64 (the head bounces several times near the left end before leaving). The
tape grows by about 36 cells per round trip.

## The tape as words

At the first new cell of a visit to the left end (`py/sweeps.py STEPS L`):

| step | width | `(001)^n` block | rest | block share |
|---|---|---|---|---|
| 19,827,463 | 5,560 | 4,281 | 1,279 | 0.770 |
| 295,055,255 | 21,496 | 16,566 | 4,930 | 0.771 |
| 885,320,577 | 37,248 | 28,698 | 8,550 | 0.770 |
| 1,789,936,717 | 52,972 | 40,812 | 12,160 | 0.770 |

The rest is a binary word: single 1s (24,768 of 24,769 runs of 1s in the samples up to 3·10^8 steps) separated by one or three 0s (16,366 and 8,368
runs; 35 others, near the ends of the zone). After a rightward sweep the same zone reads as blocks `011` and `0111` (runs of two or three 1s, runs of
one or two 0s). The block is crossed by shift rules (`block`, `left_D`, `left_F`, `left_D2`); the zone is rewritten every round trip in a way that looks
like a one-dimensional cellular automaton, and the boundary moves so that the shares stay fixed.

## Halting

C0 is the only halting transition and C is entered only by B0 (write 1, move left). B is entered by A0 (1RB) and E1 (1LB). After A0 the cell C reads is
the 1 that A wrote, so a halt needs the pattern `0 0 E>1`: E on a 1 with two 0s to its left. In the first 10^9 steps C is entered 100,516,612 times and
reads 1 every time.

## Sweep rules (`lean/Rules.lean`)

Generated by `py/rules.py` with `tools/py/bbtools/symtm.py`; every rule holds for all values of `n` and every tape `L`, `R`, with the exact step count. `S>` is the head in state S on the next cell, `(w)^n` is n copies of w, `0^inf` is blank tape.

| rule | from | to | steps |
|---|---|---|---|
| `block` | `0^inf D> (001)^n+2 R` | `0^inf 1 0 (110)^n+1 1 0 D> R` | 5 · n + 10 |
| `right_A` | `L A> (010)^n R` | `L (110)^n A> R` | 5 · n |
| `left_D` | `L (011)^n D> 1 R` | `L D> 1 (001)^n R` | 5 · n |
| `left_F` | `L (101)^n F> 1 R` | `L F> 1 (100)^n R` | 5 · n |
| `left_D2` | `L (110)^n D> 1 R` | `L D> 1 (010)^n R` | 5 · n |
| `ones` | `L A> 1^n R` | `L (0)^n A> R` | n |

## Status

Decided outside (never halts, busycoq BB6 69c20cb, above). What this repository found on its own: Lean, kernel only: the halting configurations, no halt in 10,000 steps (`lean/Blank.lean`), the sweep rules (`lean/Rules.lean`). Lean with `native_decide`: no halt in 10^7 steps. C: no halt in 10^10 steps. Observed: the 77% block and the binary zone.

**For later.** The binary zone is where the question lives: find the rule by which a round trip rewrites the word over {`01`, `0001`}, and an invariant of it that excludes `0 0 E>1`.

## First look

Growth class **sqrt/sqrt** (left: sqrt, exponent 0.5; right: sqrt,
exponent 0.509). After 1,000,000,000 steps: 39,585 cells visited (26,606 left of the
start, 2,388 right), 19,300 ones.

- left, step 970,384,719: `D>0 0 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 `
- left, step 986,021,517: `D>0 0 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 `
- right, step 976,385,973: `1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^`
- right, step 993,257,271: `1 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^`

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 15, history 1 up to width 15, history 2 up to width 13, history 3 up to width 12, LRU history up to width 7 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 12, p = 3 up to width 12, p = 4 up to width 12, p = 6 up to width 12.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..9; n = 10 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: E with 0 two left, 0 left, 1 under the head.

## Pages

- [`pages/holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/explainer.html`](../../pages/holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/explainer.html)
- [`pages/holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/proof-status.html`](../../pages/holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/lean/check.sh
python3 holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/py/rules.py | diff - holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/lean/Rules.lean
```
