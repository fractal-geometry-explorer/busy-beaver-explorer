# Weighted-automaton potentials (DeepMind's technique, found by LP)

DeepMind's cryptids PR 108 proves that a phase of `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` always ends
with a potential on the tape words: a weight per cell that depends on the cell and the cells behind it (a
small automaton read from the far end), plus a term for the head and its neighbours. Z3 found the weights.
The proof is a nested induction: the potential never increases and drops whenever a step touches the
**last cell** of the right word, and runs that do not touch it are runs of a shorter configuration.
(See `holdouts/recent-proofs/deepmind-pr108-dec14.md`.)

This directory makes that search reusable. Untrusted search, exact rational check of every constraint.

- `srsrank.py`: head-centred prefix rewriting systems; k-gram weights (optionally also seeing the distance
  to the end mod P); an LP (HiGHS via scipy) for the weights; two proof shapes: `prove` (relative
  termination, rules removed stage by stage) and `prove_far_staged` (DeepMind's far-end induction, staged
  at the level of local instances).
- `dm_int16.py`: validation. With k = 2 (the size of DeepMind's 7-state automaton) it finds a far-end
  potential for INT16 (k = 1 does not suffice), and a brute-force check on 20,000 random configurations
  (111,486 steps, 6,112 touching the last cell) finds no violation.
- `tm_excursion.py TNF k [--bounded] [--per P] [--dual] [--exhaust N]`: the question "does every excursion
  to the right of a wall end?" for a Turing machine, for every tape content. `--dual` prints the LP's Farkas
  certificate when it fails: a weighted cycle of local steps whose potential change is forced to be 0.

## First target: the tail excursions of `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` (14 December)

The machine's README lists "every round ends, for every tail" as open: the head's excursions into the tail
pass over runs of `0111` and `01` several times, and simple measures do not decrease. Tested here as the
stronger statement "from W u q> v, for every u, q, v, the head comes back onto W or the machine halts".

- **Computed:** true for every configuration of at most 12 cells (blank right end: longest run 297 steps;
  with a second wall on the right: no run longer than 135 steps, no cycle).
- **No potential of this kind found.** With a wall on the right (the length is fixed, DeepMind's exact
  setting) every end-touching step but a few can be made strict: k = 2, 3, 4, 5 leave 5, 2, 5, 4 local
  cases (for k = 3 and 4 all of them `A` reading the last cell `1` with `1` on its left; for k = 2 also `D0`);
  weights that also see the distance to the end mod 2 or 3 leave 4 and 6. With blank tape on the right
  (the real setting) k = 1 to 4 leave 47, 34, 26, 31 cases.
- **Why (k = 2):** the Farkas certificate is a weighted cycle of 32 local steps, one of them `A1/1` at the
  end, whose weight changes cancel exactly. The k-gram view cannot see what the real run
  consumes between two visits to the end, so no k-gram potential can charge for those visits.

So the technique does not transfer to this lemma as it stands. What it would need is a description of the
tail at a coarser level (the blocks `0111` and `01` as letters, the way the round map already treats the
counting blocks), where the visits to the end become single rewriting steps; the LP can then be run on that
system with `srsrank.Prob`.

Run times: each LP under a minute up to k = 4 (k = 5 about 10 minutes).
