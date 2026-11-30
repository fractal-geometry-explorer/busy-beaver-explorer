# busycoq pull requests 122 to 125 (29 to 30 November 2026): what they teach

All four compiled here on 30 November 2026 with Coq 8.20.1 on busycoq's BB6 branch at b89dd09 (logs in the project
files, `busycoq-prs/122-125/`). Every theorem is `nonhalt : ~ halts tm c0` and `tm` is the named machine.

| PR | machine | status upstream | compile | axioms | new here? |
|---|---|---|---|---|---|
| 122 (visvirial) | 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA--- | merged 30 Nov (b89dd09), unchanged | 32 s | primitive ints and arrays | no (DeepMind Lean, cryptids 37) |
| 123 (Alex Havrilla) | 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE | open | 3 s | none | no (DeepMind Lean, cryptids 42) |
| 124 (Alex Havrilla) | 1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA | open | 49 s | none | **yes** |
| 125 (Alex Havrilla) | 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA | open | 89 s | none | **yes** |

123 to 125 say they are Rocq translations of Lean proofs, so Lean versions of 124 and 125 will probably appear in
google-deepmind/cryptids (its main is still 745c4e2; its only new pull request, #47, is a Goldbach cryptid, not BB(6)).

## Lessons

1. **"Chaotic" can be a very late translated cycler (PR 125).** 1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA looked like
   runs of 11110 with travelling defects. After about 1.565·10^12 steps it enters a cycle of 25,928 steps that writes a
   150-cell word at the left end and never reads the rest of the tape. Our translated-cycler rerun
   (`deciders-rerun/tc.out`) stopped at 2·10^9 steps. The engine that found it keeps the run-length stacks as
   balanced trees, each node labelled with the transition summary of a small automaton (8 and 4 states), so a sweep
   over a long uniform stretch costs a logarithm of its length, and the proof stores no checkpoints: the 666,924
   macro steps are recomputed in the VM.
   **Transfer:** run every open holdout with a tree or run-length macro simulator to 10^13 steps or more and test for
   an edge-anchored repeat (same state, same few cells at the record edge, same fixed word between) at each record
   visit. That is cheap compared with the hand analyses and is the most direct thing these PRs suggest.

2. **"Irregular zones" can be an exact cycle in counter space (PR 124).** 1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA
   is written as a left stack, a wall `1^m 0`, layers of a repeated word counted by k and m, and a short defect list.
   After 346,952 rounds the defect list repeats exactly with (k, m) shifted by (304,544, 14,504), and the rules used
   (a checked trie of 1,600 prefix-free multi-round rules) hold for every k and m.
   **Transfer:** for machines whose tape is long repeated words plus a few defects, log (defect list, counts) at each
   round boundary in our accelerated runs and look for a defect list that recurs with a constant count shift. The
   period here, about 1.8 million rounds, is far beyond what eyeballing a space-time diagram finds.

3. **Large certificates are accepted if generated, not stored (PR 122).** Alk's pushdown-saturation proof (left half of
   the tape kept as a stack, right half read by a DFA from the far end) had been removed because its file was an
   11,253-state table. The resubmission generates a 17,291-state DFA in Gallina from a dictionary of words (every
   word of at most 14 bits plus prefixes of `(10)^a w (100)^b 1000`; a transition goes to the longest suffix in the
   dictionary), and the maintainer merged it unchanged within a day. The soundness theorem holds for any automaton,
   so the generator needs no proof. This matches the maintainer's rewrites of 27 November (certificates computed,
   not stored) and is the format to use for our own DFA- or CTL-style submissions.

4. **PR 123** is the Rocq form of the segmented macro system with a call-return parity law and a 132-checkpoint
   closed set that DeepMind's Lean proof already used; nothing new for transfer beyond what
   `technique-survey-nov26.md` lists.
