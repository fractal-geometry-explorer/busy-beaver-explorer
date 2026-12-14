# R09: one map for the six word-and-counter machines? (14 December 2026)

Brainstorm 14 December, item 22: port the one-map reduction across the R09 table, so that the siblings of
`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` share one map and one halting question.

## Result

**The reduction is already ported, and no further sharing is possible.**

- **Each machine already has its own one-map reduction.** All six machines of `1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?---`
  have a complete macro map (`astep`/`bstep`, `lean/Full.lean` and `lean/XMap.lean` in each folder, added 22 November)
  and a Lean proof that the machine never halts if that map never fails. Five also have the race invariant of
  `lean/Cascade.lean` (`not_halts_of_no_pow`), and `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` has its own
  (`lean/Step3y.lean`). What the family table called "port the one-map reduction to the siblings" is done.
- **One pair shares its map, the others do not.** `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` and
  `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` are one question (`halts_iff_pair`, `tools/deepmind/wordrun/f03/`). The
  other four (`…_0LC---`, and `1RB1RF_…` with F0 = `1RA`, `1RC`, `1RE`) are four separate questions:
  - Run from blank tape, all six machines agree up to the first F event (state A reading a 1, step 69). From the
    second F event on (step 320 to 2266, depending on the machine) the F events come at different times with
    different tapes, through 2·10^9 steps (direct simulation; the F03 pair's F events differ only by a few steps,
    with the same tapes).
  - The macro maps themselves differ. Given the same Q configuration just before a transient, two machines outside
    the F03 pair reach the same next configuration on 36 of 48 anomalies and on only 34 of 102 collisions (inputs
    pooled from the first 25 transients of all six orbits). The F03 pair agrees on all 48 anomalies and on 100 of 102
    collisions; the 2 exceptions are configurations from the other machines' orbits, outside its invariant.
  - The orbits share no configuration: after each of the first 60 transients, no Q configuration of one machine's
    orbit appears in another's, except for the F03 pair, which share all 60.
  So a halts-iff between two of these machines would need a correspondence between two different maps along two
  different orbits, not one shared map. Nothing suggests one exists.

**What is left for R09** is what `ONE_LEMMA_AWAY.md` already lists: for each of the five questions, that the orbit
of the machine's own map avoids its exceptional configuration (the counter exactly 2^(B-1) at a one-block anomaly;
for `…_1RA---`, the configurations Xc and Xc3). These are Collatz-like (class V) and do not merge.

## How to check

    cd holdouts/1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/py
    python3 siblings.py 25      # orbits and maps; a few minutes

The script uses `hyb.py`, whose transients are run cell by cell (`c/trans.c`), so the comparison is with the
machines themselves, not with a model of them.
