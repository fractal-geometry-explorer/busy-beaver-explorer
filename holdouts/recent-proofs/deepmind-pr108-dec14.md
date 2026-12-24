# What DeepMind's cryptids PR 108 teaches (14 December 2026)

[cryptids PR 108](https://github.com/google-deepmind/cryptids/pull/108) (Tom Zahavy, opened 14 December, open, head
`3dee076`) adds Lean 4 *reductions* for seven open holdouts. A reduction is not a verdict: each file proves that the run
from blank tape enters a family of configurations, described by a few counters or words, and stays in it until it
halts. All seven compiled here on 24 December 2026 at the PR head 5eb4b21 (Lean 4.35.0-rc4; only the axioms `propext`, `Classical.choice`, `Quot.sound`).

| machine | schema | lines | what the reduced system is |
|---|---|---|---|
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` | segmented | 3,081 (6 files) | an exact 18-rule rewriting system on two words, two head states (below) |
| `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` | segmented | 3,168 | the same 18 rules: same table, other start (state renaming, no mirror) |
| `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` | segmented | 3,165 | the same 18 rules: same table, other start, mirrored |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | segmented | 982 | two stacks of run-separated pairs; a right excursion that always returns (`bounce_R`) |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | stack | 1,596 | five modes; an inner token loop proved to end by a lexicographic order (`inner_terminates`) |
| `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | stack | 1,314 | three modes; block shifts `(0,0)^k` to `(10)^k` and back, by induction on the left stack |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | stack | 1,414 | one mode: state A on a 0 between two stacks of blocks `1^(d+1) 0^(1..4)` |

## Summary

1. **The reduction schemas are weak on their own.** `HasStackReduction` and `HasSegmentedReduction` only ask that the
   run enter a family of encoded configurations (no long gaps, at most 8 modes) and stay in it *or halt*. I tried to
   use the one-mode family of `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` as a screen on the other members of its "two-word sweeper" family,
   from random configurations of the family. Every machine passed, including unrelated controls, because random
   configurations often halt and halting counts as staying in the family. So "has a reduction" is not evidence that
   two machines are alike. What is useful is the explicit reduced dynamics inside each proof.
2. **The useful new fact is for the same-table trio.** All three segmented machines above share one table. Our pages
   for them describe a cycle of that table as "observed, not proved". DeepMind's files give an exact 18-rule
   rewriting system for it, and prove two things we had only observed:
   - the 16 rules without the two wall rules `G1` and `G101` always terminate, so every phase of the run ends with a
     wall event;
   - an invariant on the right word (a weighted 6-gram credit that stays nonnegative on every prefix) holds unless the
     machine is about to halt from "C reads `11`". Our pages record "state C never has `11` ahead in 10^9 steps".
3. **One technique to adopt: ranking functions read by small weighted automata, found by an SMT solver.** The
   termination proof uses a potential `phi16`: a 7-state lookahead automaton reads each side, every (state, symbol)
   pair has a weight (`WL`, `WR`), and a head term `h16` depends on the two automaton states at the head. Z3 found the
   weights. Each of the 16 rules is checked to not increase the potential (`checkInt16Rule`, by `decide`), and to
   decrease it when the rule touches the last bit. The invariant in point 2 is built the same way. This is the same
   shape as Long49's price and the Long56 linear balance, but searched for mechanically.

## 1. The 18-rule system of the trio

Configurations are `(q, l, r)` with q ∈ {B, C} and l, r the words left and right of the head, nearest bit first.
Each rule rewrites a short prefix of l or r and moves the head, with an exact raw step count, e.g.

```
(B, 0::0::l, r)      -> (C, 0::l, 0::r)             3 steps   (B1)
(C, l, 0::0::1::r)   -> (C, 1::1::0::l, r)          3 steps   (C3)
(B, [], r)           -> (C, [], 0::0::r)            4 steps   (G1, wall)
(B, [1,0], r)        -> (C, [], 1::0::0::r)         7 steps   (G101, wall)
```

Six rules act at the left wall (l exact), six read l in state B, six read r in state C. The other two starts of the
table reach this system after a few steps, through a state renaming (`sigma155To487`, `sigma155To503`).

**For our work.** Our Lean files for these machines (the refill and conveyor rules) are steps inside one phase. With
the phase-termination theorem, the open question for the trio becomes the sequence of wall events, `G1` and
`G101`: what the words look like at each wall visit, and whether the halting context `C>11` can come up there. That is
a smaller question than the one our pages state now.

## 2. The four single-file reductions

- `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`: both sides are stacks of pairs (run, gap). A visit to the right side
  returns in one of four forms (`Ret0_1`, `Ret1_0`, `Ret1_1`, `Ret2_1`), proved by recursion on the stack
  (`bounce_R`). Same idea as busycoq #156's return calculus, but stated as "every right excursion returns", not
  through a derivation.
- `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`: five modes; one mode runs an inner loop over a token list, and
  `inner_terminates` proves that the loop ends, by a lexicographic order on (mode, tokens, right stack).
- `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`: three modes; block shift lemmas (`(0,0)^k` on the left becomes
  `(10)^k` on the right in 4k steps, and back in 2k steps), and closure by strong induction on the left stack length.
  The file also has a stronger invariant `ValidStack346` (normalized stacks) after a "wave 17" of contractions.
- `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`: one mode, state A on a 0 between two mirror-image stacks of
  `1^(d+1) 0^(1 + b mod 4)`. It belongs to our "two-word sweeper" family. The file proves closure in three
  stages and a stronger invariant `validStack118`.

## Follow-ups

1. For the same-table trio, record the wall events (`G1`, `G101`) of the blank-tape run and look for a map between
   successive wall configurations. With phase termination proved, that map is the whole question.
2. Try the SMT-found weighted-automaton ranking function (point 3 of the summary) on our own stalled "the inner
   sweep always ends" lemmas. Our ARMC and CEGAR tools already search for automata; adding integer weights per
   (state, symbol) and asking the solver for a non-increasing potential is a small step.
   **Done 14 December:** `tools/weighted-ranking/` (LP instead of Z3; rediscovers a potential for INT16 at
   DeepMind's size, k = 2). On the tail excursions of `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` it finds none
   for k up to 5: the LP's certificate is a cycle of local steps with zero total change. See its README.
3. When PR 108 merges, the watch thread records the seven reductions; the trio's pages should then say that phase
   termination and the right-word invariant are proved in Lean.
