# What DeepMind's cryptids PR 109 teaches (14 December 2026)

[cryptids PR 109](https://github.com/google-deepmind/cryptids/pull/109) (Tom Zahavy, opened 14 December 13:14 UTC,
still open, head `3392f63`) adds 19 Lean proofs of `HasOneSidedWordStackReduction`: about 144,000 added lines. Like PR 108
these are *reductions*, not verdicts. Each proof shows that the run from blank tape enters a word-stack system and stays
in it until it halts. Nothing was compiled here. The files were read at `3392f63` and compared with their `main`.

**Nothing new in the schema.** `BusyBeaverChallenge.lean` gains only the 19 goal statements; the trusted definition
is the one from PR 68 (29 machines, merged 5 December, built and screened here:
[`followup/pr68-onesided-screen.md`](followup/pr68-onesided-screen.md)). DeepMind's own count of such reductions goes
from 32 to 51.

**What the reductions are.** Each side of the head is a stack of short tokens with repeat counts (a run-length code of
the tape over 2 to 4 short words), the mode is the head state and its side, and one side may carry a DFA guard. 13 of
the 19 use no DFA at all (the trivial one-state guard). The other six use a guard of 4 to 47 states.

**The 19 files are 10 tables.** 15 of them fall into six same-table groups (state renaming, sometimes a mirror, other
start state). Every one of these relations is already recorded on our machine pages. The 19th machine of the PR,
`1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA`, has no `holdouts/` folder because its work lives in
[`bb6-1RB0LF_1RC0LB/`](../../bb6-1RB0LF_1RC0LB/README.md). It is the table of
`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` started in state C, as that machine's README says. Inside a group
DeepMind's tokens are the same, so each group is one reduced system with several start states. The exception is T5:
the two members get different reductions (a 4-state guard and no guard).

| machine | table | lines | left tokens | right tokens | DFA guard |
|---|---|---|---|---|---|
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | T1 | 8,564 | `1`, `10` | `0`, `1`, `0001` | none (trivial) |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | T1 | 8,215 | `1`, `10` | `0`, `1`, `0001` | none (trivial) |
| `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | T1 | 8,153 | `1`, `10` | `0`, `1`, `0001` | none (trivial) |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | T1 (mirror) | 8,773 | `0`, `1`, `0001` | `1`, `10` | none (trivial) |
| `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` | T2 | 8,803 | `0`, `1`, `01`, `011` | `0`, `1`, `001` | 47-state, right side |
| `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` | T2 (mirror) | 8,570 | `0`, `1`, `01`, `011` | `0`, `1`, `001` | 47-state, right side |
| `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` | T2 (mirror) | 8,165 | `0`, `1`, `01`, `011` | `0`, `1`, `001` | 47-state, right side |
| `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` | T3 | 4,555 | `1`, `10` | `1`, `01`, `0` | none (trivial) |
| `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` | T3 | 4,553 | `1`, `10` | `1`, `01`, `0` | none (trivial) |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | T4 | 9,695 | `1`, `10`, `111110` | `0`, `1`, `100111` | none (trivial) |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA` | T4 (mirror) | 9,302 | `0`, `1`, `100111` | `1`, `10`, `111110` | none (trivial) |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | T5 | 6,653 | `0`, `1`, `010111` | `0`, `1`, `011111` | 4-state, left side |
| `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` | T5 (mirror) | 8,043 | `0`, `1`, `011111` | `1`, `10`, `111010` | none (trivial) |
| `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA` | T6 | 5,597 | `1`, `01`, `011` | `0`, `1`, `01` | none (trivial) |
| `1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF` | T6 | 5,576 | `1`, `01`, `011` | `0`, `1`, `01` | none (trivial) |
| `1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE` | own table | 5,606 | `1`, `01`, `011` | `0`, `1`, `01` | none (trivial) |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | own table | 5,963 | `0`, `1`, `0111` | `0`, `1`, `01` | 16-state, left side |
| `1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD` | own table | 7,173 | `01`, `0`, `1` | `01`, `0`, `1` | 38-state, left side |
| `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | own table | 12,012 | `0`, `1`, `00111` | `0`, `1`, `001` | 11-state, left side |

(Tokens as words read away from the head; for the T2 group DeepMind's files swap the names of the two sides.)

## Lessons

1. **The same verdict as PR 68 applies.** For PR 68 we built all 29 files, ran the reduced systems through Lean's
   own `stepStack`, and found that no closed set can describe only the structured side: every one-sided description
   reachable from the orbit contains a halting state (`tools/osws`). The new files use the same schema. 13 of them
   have no automaton at all, so their reduced systems are run-length codes of the tape with a hand-written step
   function. A reduction of this kind is a faithful accelerated simulator, not a step toward a proof.
2. **Where such a file helps us.** Its `stepStack` is a step function proved sound in Lean. It can be run like a
   macro simulator, as the PR 68 screen did. A Coq or Lean proof on our side that wants an RLE simulator for these
   machines could cite the Lean file instead of writing one.
3. **Same-table groups.** DeepMind proves each member separately (up to 12,012 lines each). On our pages a same-table
   group shares one analysis. Nothing in PR 109 merges two orbits.

## Follow-ups

1. When PR 109 merges, build it at the merge commit. This took 58 minutes for PR 68 (Mathlib from source), so it is a
   longrun job. Then run the `tools/osws` screens (orbit, basin, one-sided) on the 19 files. Expect the PR 68 outcome.
   Until the merge the files may still change.
2. The watch thread records the 19 reductions in `external.json` and on the machine pages, as it did for PR 68.

## Update, 21 December 2026: built here, with halts-iff maps

Follow-up 1 was done without waiting for the merge: all 19 files build at the PR head `3392f63` (Mathlib from
cache.mathlib.org, about 10 minutes), standard axioms only. Follow-up 2 is done too, and each file now also carries
a halts-iff map, `IsHalt target ↔ ∃ j, iterGuardedStack stepStack j s₀ = none`, appended after DeepMind's text and
proved from the soundness proofs inside their goal proof. See
[`tools/deepmind/onesided-pr109`](../../tools/deepmind/onesided-pr109/README.md). The `tools/osws` screens were not
rerun on these 19.
