# DeepMind PR 68 one-sided word-stack reductions: build check and screens (5 December 2026)

Item 14 of `leads-50-20261205`. DeepMind's cryptids pull request 68 (Tom Zahavy) proves
`HasOneSidedWordStackReduction` for 29 BB(6) holdouts, 28 of them open here. It was merged into their main branch
as `ab67d84` on 5 December 2026. Per machine results: [`pr68-onesided-screen.tsv`](pr68-onesided-screen.tsv).
Tools: [`tools/osws/`](../../../tools/osws/README.md).

**Result.** No decision. All 29 files build at the merged commit. On the reduced systems, run exactly through
Lean's own `stepStack`, there is no halt in 20,000 reduced steps and no translated cycle. The lead's hope was
that a closed set would only have to describe one stack, because the other side is plain. **That is ruled out for
all 29**: for 18 of them, an orbit state's mode and structured side, with a short word on the plain side, already
halts. For the other 11, the halt comes through a chain of real reduced steps once the structured side is known
only to depth 4. Nine pairs of machines share one reduced system up to renaming (the known same-table pairs,
started in another state); their orbits do not meet in 20,000 steps.

## 1. Build

At the pull request's first head `32b72d0`, 26 of the 29 files built and three did not
(`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`, `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`,
`1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`; see `notes/deepmind-compile/main-2f76c0e-pr68/`). DeepMind's commit
`89cebc9` fixed those three (an explicit tail argument in three `noAdjNonPrim` recursions). The merged main
commit `ab67d84` has the same files as `89cebc9`, and the other 26 files are identical to `32b72d0`.

Built here at `ab67d84` with Lean v4.35.0-rc4 (Mathlib from source, 58 minutes on 4 cores): all 29 build, each
`has_one_sided_word_stack_reduction` rests only on `propext`, `Classical.choice` and `Quot.sound`, and each
file's transition table matches its machine. `external.json` records this (`dm_onesided.main`), and the three
fixed files are now listed as compiled.

## 2. Running the reduced systems without transcribing them

The 29 step functions are hand-written Lean (pattern matches on the top few stack elements, with helpers that
merge runs), between 1,400 and 7,700 lines per file. Transcribing them into the `tools/rsys` format would risk
errors, and that format has no merging push. Instead, `tools/osws/gen.py` writes a small Lean driver per machine.
The driver imports the machine's `Proof` module and calls its own `stepStack`, `evalOneSidedValid guardSpec` and
start state `s₀` through `#eval`. So every reduced step below is the function DeepMind proved sound (a `none`
on a valid state is a halt of the machine, by their `step_none_halts`). The Lean interpreter is slow (about 250
steps per second on long states), which limits orbit depth. Deep runs belong to the accelerated simulators that
the machine pages already have.

## 3. Screens

| screen | what it does | result |
|---|---|---|
| orbit | 20,000 reduced steps from `s₀`; validity rechecked every 500 steps | no halt, every checked state valid; the longer stack reaches 16 to 604 elements |
| cycles (N1) | same mode and token sequence with a constant count difference, repeated for a second period | none |
| basin | every valid state with at most 2 elements per stack and counts at most 2, run 1,000 steps | 63 to 7,906 of 598 to 21,886 valid small states halt; some only after up to 992 reduced steps |
| one-sided, direct | orbit states (mode and structured side kept) with every plain side of at most 3 elements, counts at most 2 | a valid halting state for 18 of 29 |
| one-sided, window | classes "mode + top k structured elements (counts capped at C)", plain side free; real edges found by sampling, closed under iteration | for the other 11, a class reachable from the orbit holds a halting state at k = 4, C = 6 |
| same system | renaming of modes and tokens (and sides) under which two step functions agree on all valid states up to 2 elements, counts up to 3 | 9 pairs; orbits do not meet in 20,000 steps. A third member of one class (`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`) has the same basin counts, but the renaming search was stopped before it finished |

What the one-sided results mean. A closed set that describes only the structured stack (the side with
DeepMind's automaton) has the form {valid s : (mode, structured side) in X} with the plain side free. It must
contain the orbit, so it contains every valid state that has an orbit state's mode and structured side. In the
direct screen such a state halts, so no such set exists. In the window screen, each edge between classes is a
real reduced step from a concrete state of the first class. So any union of classes that contains the orbit
contains a halting state. A finer description could still work, but it must say something about the plain side
or about the structured stack below depth 4. Both screens are certificate-style: every halting state they report
is a concrete valid state on which Lean's `stepStack` returns `none` (or that reaches one).

The same-system pairs are the same-table pairs recorded on the machine pages ("this table started in state D, in a
mirror"). Here the two Lean reductions are the same rule up to renaming, so the pair is one reduced system with
two start states. A proof that the two orbits meet would merge the two questions. They do not meet within 20,000
steps, and both grow, so a merge is unlikely. `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` and
`1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` (already known to run the same tape for 10^7 steps) have stack
sequences that are equal for all 20,000 steps; the second reduction splits one mode in two.

## 4. What is left

- The basins show where halts live in each reduced system: small states that halt, some after hundreds of
  reduced steps. A halting-preimage search backwards from these doors on the real orbit's shapes is the natural
  follow-up for the machines where the direct screen finds a door one step away from an orbit state's structured
  side (for `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` this is the `B(L 1100, R) -> halt` rule of DeepMind's
  README, reached with `L` = 0, 01, 1 on top).
- An invariant has to constrain the plain side. For the 18 direct cases, the example states in the TSV show which
  plain words must be excluded next to which structured words.
