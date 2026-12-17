# What busycoq PR 157 teaches (17 December 2026)

busycoq PR 157 (sennemmi, opened 17 December, open, on BB6 `1db1e73`) proves that three holdouts never halt.
They are one table: `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` (1,798 lines) and its two mirrored, state-permuted
siblings `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---` (121 lines) and `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---`
(69 lines). The proof was translated from the author's Lean 4 proof, with the one classical case split replaced by a
constructive decision (`splitB`). It was compiled here by the watch thread: 21, 3 and 1 seconds, closed
`Print Assumptions`, and `coqchk` passed (logs in `upstream-watch/busycoq-prs/157/`).

## How the proof works

**Forms.** A configuration is a left bit-word, a control letter (`cq`, `cd`, `ce`, `cf`, which stand for the head
states Q, D, E, F), and a right bit-word. 22 micro-rules (`law_*`) are proved directly on the machine with
`start_progress`. Each one holds for any left context (`Local`). They are composed into word-level moves on
`us n w = (10)^n w`, `ds n w = (01)^n w`, and the interleaving `wI b = 1 b1 1 b2 ... 1`.

**Invariant.** `Inv x` says `x = fX a b`, which is `Q> (10)^a 11 wI(b)` with `a >= 1` and `Fit b a`. Here `(10)^a` is
our growing block and `b` is the Manchester counter of our decode, one bit per 2-cell pair. `Fit b a` has two
parts. First, `b` ends in a 1. Second, every *block decomposition* of `b` has a budget `h` with
`h < a + 4·2^|b|`. The budget is computed by the inductive `Block`: it starts at `h = 6` for the empty word, and each
run of `r` zeros followed by a 1 maps `h` to `2^(r+1)·(h − r)`, which is allowed only when `r < h`.

**Closure** (`closure`, 15 lines). `splitB` decides whether `b` has a valid block decomposition.
- If it has one and `a <= h`, the counter runs (`evalX`) and comes back to an `outlet`. It then re-enters `Inv`
  (`trgArm`).
- If `h < a` (the head's block overshoots the budget, `overshoot`), or some zero run is too long (`invalid`), the
  configuration is *resolved*: `resolve` shows that it also returns to `Inv`.

`progress_nonhalt_cond` turns this into non-halting. The entry is `x59 = fX 6 [true]`, reached from blank tape.

**Siblings.** Each sibling is `Perm (flip tm)` onto the core table, plus a run of at most 1,500 steps into `Inv`.
This is the same pattern the maintainer used in commit `20f59334`.

## What it settles for us

For `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` our page (decode of 9 December) had the counter: the sweep rules
S0–S3 and `counter_step` in Lean. It left open the *top events*, when a carry runs off the last digit and the block is
rebuilt into a much wider counter. We expected the phases to grow like a tower of 2s, with the next top event after
about 10^893 steps. For the G05 siblings our pages proved the ordinary sweeps but not the start of a *nested run*.
PR 157 does not compute any top event. The budget inequality is strong enough that every outcome of a top event,
valid or not, lands back in the invariant. The three machines' pages are updated by the watch thread
(`upstream-watch-1217.patch`).

## Lessons

1. **Bound the phases; don't compute them.** We tried to find the rule of the top events, a map from phase to phase.
   PR 157 instead attaches one number to the counter word, the `Block` budget, which is a recursive product over the
   zero runs. The invariant only asks that it stay below the head's block `a` plus a slack `4·2^|b|`. Whatever a top event
   does, it is enough to show that it ends in some configuration that meets the inequality. This is the same move as
   Long49's "price" grammar and SOC20's affine certificates (`outside-proofs-dec12b.md`, `outside-proofs-dec13.md`):
   a numerical potential read off the words, with an inequality instead of an exact map.
2. **One case split carries the whole proof.** The closure has three cases: a valid decomposition with enough room,
   too little room, and an invalid run. The last two share one lemma (`resolve`). Our pages split the run into
   phases, top events and rebuilds instead, and each needed its own rule.
3. **Siblings are cheap.** 69 and 121 lines each, by renaming plus a short entry run. When we prove a same-table
   group, we should prove the core once and reach the others this way.

## Follow-ups

1. Try the budget invariant on the other machines whose pages describe a Manchester counter or nested runs:
   `1RB1LC_1LA1RB_1LD0LA_1RE1RD_---1RF_1LB0RF`, `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` and
   `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`. The first step is to read each run as `(10)^a 11 wI(b)`-like forms and
   check whether a `Block`-style recursive budget with a slack bounds every observed top event.
2. When PR 157 merges, the watch thread records it as a decision for the three machines.
