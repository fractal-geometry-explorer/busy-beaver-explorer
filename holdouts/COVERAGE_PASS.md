# Coverage pass over the ten machines whose visit rules covered 90% or more (23 December 2026)

Item 17 of the 23 December brainstorm. The batch decode pass ([`DECODE_PASS.md`](DECODE_PASS.md)) proved visit rules in Lean for 36 machines; on ten of them the rules covered at least 90% of the pairs of consecutive visits to the same end among the last 20,000 visits of 10^9 steps. This pass goes through what was left, visit by visit, with [`tools/ruledraft/cover.py`](../tools/ruledraft/cover.py), and then through every visit of the run from blank tape. Each machine folder has a `COVERAGE.md` with its rules and what stays open.

**Result.** On 5 of the 10 machines every visit of the first 10^9 steps is now an instance of a rule that Lean proves for all exponent values, or a chain of such rules. On the other 5, 707 visits out of 279,691 stay uncovered: 9 where no single rule was found (most hold an inner loop: a block worked off by a number of round trips that grows with the block, with no visit to an end in between, which needs an iterated rule and not one more visit rule), 19 far-end visits whose chain passes through one of those or has a leg that is not proved, 0 not tried within the time budget of the search, and 679 whose rule was found but left out of the Lean file for size.

**Second step, iterated rules** ([`tools/ruledraft/itersym.py`](../tools/ruledraft/itersym.py)). Where the symbolic run comes back to the same shape with exponents shifted by constants, one round is proved for all exponents and `k` rounds by induction on `k`; visit rules and legs that pass through such a loop are then theorems like the others. These proofs are long (100,000 to 280,000 characters each), so the step is used on the 5 machines where it lowers the uncovered count with a rule file of at most 3 MB (`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`, `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`, `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`, `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`, `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`); the other machines keep the files of the first step, held under 1 MB. On a partly covered machine that is not listed the loops are found as well, but at this file size their proofs push out more one-off rules than they bring in.

**Longer runs.** `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` to 5 * 10^9 steps: the pass was run again on a longer run, and the row below is for that run.

**What this does and does not say.** A rule is a theorem: from every tape of its start shape the machine reaches the tape of its end shape. That the visits of the run are instances of the rules is computed (pattern and step count), not proved, and it is a statement about the first 10^9 steps only: a later phase can bring a visit of a new kind. So full coverage is a complete rule table for the run so far, not a proof that the machine never halts. No rule here reaches a halt.

| machine | batch window: left uncovered before | now | whole run: pairs | one rule | chain of rules | not covered | rules (legs) | Lean |
|---|---|---|---|---|---|---|---|---|
| [`1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---`](1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---/COVERAGE.md) | 5 of 19,998 | 0 | 42,237 | 42,220 | 17 | 0 | 48 (9) | compiles |
| [`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`](1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/COVERAGE.md) | 1,027 of 19,998 | 49 | 93,747 | 93,121 | 238 | 388 | 49 (16) | compiles |
| [`1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`](1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/COVERAGE.md) | 1,894 of 19,998 | 0 | 25,588 | 25,576 | 12 | 0 | 32 (7) | compiles |
| [`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`](1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA/COVERAGE.md) | 453 of 19,998 | 41 | 43,076 | 42,768 | 16 | 292 | 80 (23) | compiles |
| [`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`](1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---/COVERAGE.md) | 17 of 19,998 | 1 | 48,528 | 48,493 | 19 | 16 | 144 (30) | compiles |
| [`1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---`](1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---/COVERAGE.md) | 3 of 19,998 | 0 | 44,504 | 44,486 | 18 | 0 | 62 (17) | compiles |
| [`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`](1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---/COVERAGE.md) | 9 of 19,998 | 0 | 45,806 | 45,780 | 21 | 5 | 117 (32) | compiles |
| [`1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`](1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA/COVERAGE.md) | 3 of 19,998 | 0 | 41,232 | 41,215 | 17 | 0 | 38 (12) | compiles |
| [`1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`](1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/COVERAGE.md) | 697 of 19,994 | 0 | 19,994 | 19,994 | 0 | 0 | 34 (2) | compiles |
| [`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`](1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/COVERAGE.md) | 16 of 19,998 | 1 | 48,534 | 48,504 | 24 | 6 | 138 (34) | compiles |

## What the uncovered visits of the batch window were

- **Phase changes.** A block is used up and the tape is rebuilt: `(011)^n` becomes `1^(3n+2)`, a block of ones becomes words of three cells, and so on. The batch reader only allowed new exponents of the form old plus a constant, and asked for three occurrences; a phase change happens once per phase. These are the *open* rules: the end of the rule is computed by the symbolic run.
- **Rare variants of a common rule**, at a block boundary or with a short block: *window* rules.
- **Far-end visits that span a whole phase.** Between two visits to one end the head makes thousands of visits to the other end. No single visit rule can cover that (the number of visits grows with the tape), but it is a chain: the leg out, the other end's rules, the leg back. The legs are proved as rules; the chain's length is the observed one, not a formula.
- **Regime changes with an inner loop**: still uncovered, see each machine's list.

## Next

- Turn each chain into one theorem: the other end's cycle iterated k times by induction (the form `rleaccel_lean.py` already writes for its `_iter` rules). With that the phase maps of the fully covered machines become Lean theorems instead of measured maps.
- The same iteration covers the inner loops of the regime changes.
- A closed rule table needs the set of tapes at phase starts to be described; the rules here are the transitions, the set is still open.
