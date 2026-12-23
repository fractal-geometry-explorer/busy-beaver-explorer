# vass: visit rules as a counter system, forward runs and backward coverability

Item 13 of the 23 December brainstorm: read a machine's proved visit rules as a vector addition system with
states and ask whether the place where it could halt can be reached. Results for the 36 machines that have
generated Lean visit rules: [`holdouts/VASS_SCREEN.md`](../../holdouts/VASS_SCREEN.md).

```sh
python3 tools/vass/screen.py                     # all machines with a lean/VisitRules.lean (4 at a time, ~15 min)
python3 tools/vass/screen.py MACHINE             # one machine, prints its result as JSON
python3 tools/vass/screen.py --report            # rewrite the table from tools/vass/systems/*.json
python3 tools/tests/test_vass.py                 # tests (a few seconds, no Lean and no compiler)
```

| file | what it does |
|---|---|
| `visitsys.py` | reads the visit rules, re-checks each on the machine, builds the counter system, drafts exit rules |
| `cover.py` | backward coverability with boxes, its independent fixpoint re-check, the accelerated forward run |
| `screen.py` | the batch run; writes `systems/<machine>.json`, `holdouts/vass_screen.json`, `holdouts/VASS_SCREEN.md` |
| `systems/` | one file per machine: modes, edges (guard box, residues, affine update, level) and the screen's numbers |

## The counter system

A visit rule (`tools/ruledraft/autoprove.py`, proved in `holdouts/<machine>/lean/VisitRules.lean`) says: a tape of
the shape `0^inf B> 1 (011)^(v1+2) (1)^(v2+2) 0^inf` becomes, some steps later, `0^inf C> (011)^(v1+3) (1)^v2 0^inf`,
for every value of the exponents. The system has

- one **mode** per rule: "the tape has the shape of this rule's left side"; its **counters** are the exponents;
- for each mode, **edges**: the rule fires, and its right side is matched against every rule's left side. Where it
  matches, the edge goes to that rule's mode with new counters `A·v + b`; the guard is a box (`lo <= v <= hi` per
  counter, `hi` may be infinite). Where it matches none, the edge is an **exit** (`GAP`). Where the answer needs
  cells of a rule's unknown context (`L` or `R` in the rule), it is `PEEK`.

For the simple counter of the tests this gives exactly `B: v2 >= 2 -> C with (v1 + 1, v2 - 2)` and back, with exits
at `v2 <= 1`: a two-counter vector addition system whose exits are zero tests.

**Contexts written out** (`visitsys.specialize`). Many rules know only the tape near the visited end and leave
the rest as an unknown context `L` or `R`. The screen looks at the last 200 visits of the real run (and 200 early
ones): where the cells in place of a rule's context are one fixed word in at least 5% of its matches, the rule with
that word written out is added as a whole-tape rule (an instance of the theorem; up to three words per rule).

**Draft exit rules** (`System.close`). An exit is a family of concrete tapes (up to the context), so the machine can
be run from it. Each exit box is sampled, the machine is run to the first configuration that matches a rule's left
side (or to a halt), and the outcomes are fitted: one affine map for the box, else one per residue class of a
counter (moduli 2, 3, 4, 6, 8), else after peeling up to three small values. A class that fits becomes an edge;
one that does not stays an exit with `why: unfit`.

## What is proved and what is not

| level | meaning |
|---|---|
| the rules | Lean theorems. `check_rule` also replays each on the machine for a dozen exponent values, as a check of this reader, not of Lean |
| `chain` edges | computed on a grid of exponent values up to a threshold above every constant in the rules, and assumed uniform above it. True for every value, but checked only on the grid: a proof would be a re-bracketing lemma per edge |
| `run` edges | an exit with no free counter is one configuration; the machine was run from it. Exact |
| `observed` edges | fitted to at least (free counters + 3) simulated samples per class, every free counter taking at least three values. A draft, to be proved by `autoprove.py` or by hand |
| results of `cover.py` | theorems about the counter system as written, so at the level of its weakest edge |

## Backward coverability (`cover.backward`)

Start from the boxes of the target (a halting door, or every exit), take preimages through every edge, drop a box
that lies inside an earlier one, stop when nothing is new. This is the classical algorithm; on the vector addition
fragment (updates `counter + c` or a copy of one counter, guards that are lower bounds, an upward-closed target) it
is exact and always terminates. The exits of visit rules are *not* upward closed, they are zero tests (`v2 <= 1`),
and a system with zero tests is a Minsky machine, so three more outcomes exist and are reported separately:

- an update mixes counters or has a fractional coefficient, or a guard has a residue: the preimage is a box around
  the true preimage (`exact: false`);
- the boxes keep moving (`[2,3], [4,5], [6,7], ...` behind a `-2` loop): with `widen_after=k` a bound that still
  moves after k preimages through the same mode is dropped;
- the box or time budget runs out: `unknown`.

The computed set always contains everything that can reach the target. So **"the start is outside" is a proof that
the target is unreachable** in the counter system (`check_fixpoint` re-checks the set without the search), while
"the start is inside" means nothing unless the search was exact; the forward run then decides.

The forward run (`cover.forward`) applies edges with exact integers and jumps over cycles of up to six edges whose
composition is a translation (as many periods at once as the guards allow). `cover.unbounded_cycle` reports a
translation cycle that no guard ever stops: a proof that the counter system runs forever from there.

## Reading the screen

For each machine: how many rules and counters; how many exit boxes the proved rules have; how many rule
applications the real run makes from its first matching visit to the first exit; how many draft exit edges were
fitted and how many exits stayed open; a verdict:

- **runs forever (system)**: an unbounded cycle. The machine never halts if the edges on the way hold; the detail
  lists their levels.
- **doors unreachable** / **no door left**: no exit or halt can be reached from the start, same condition.
- **halt door reached**: the forward run ends in a configuration from which the simulated machine halted.
- **exit not closed**: the run reaches an exit that has no draft rule (not affine by residue up to 8, or it needs
  the unknown context, or the time ran out).
- **no start**: no visit in 10^9 steps matches a rule's left side with blank ends.

`replay_late` in the JSON is the check against the machine: the closed system, started at one late visit of the
real run, must pass through the following matching visits.

## Limits

- Rules with a context (`L`/`R`) describe only part of the tape. An edge or an exit run that needs a cell of the
  context is a door (`PEEK`). Writing the context out helps only where the real run shows one fixed word there;
  where the hidden part itself carries a counter, the rule set is too shallow for a system.
- The chain edges come from a grid over all counters of a rule, so a rule with more than about eight counters is
  not analysed (one machine of the 36).
- Residues are not tracked by the backward search, so a halting door guarded by a parity is never excluded by it.
- A draft exit edge jumps to the *first* later configuration that matches a rule, which need not be a visit of the
  ruledraft tables.
- The other rule tables of the repository (`tools/rsys`, the Collatz-like Lean maps) divide by 2 or 3 in their
  updates; they are not vector addition systems and this tool does not read them. `tools/chc` and
  `rsys.py absint` are the screens for those.
