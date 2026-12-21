# Section F feasibility test: automatic event streams (26 November 2026)

Question (technique survey, section F): when a machine's regular side is a base-b counter, is the messy end a
finite transducer driven by the counter's event stream? If so, "never reaches a bad state" is decidable by a
product construction. This note records a feasibility test only. Nothing here is a proof.

**Result: the precondition fails on both targets, and on a cheap scan of the whole second family.** The end is
never finite-state. Nothing was built.

## What was measured

For a machine and a cut between two tape cells, the head's crossings of the cut are the event stream, and the
content of one side at the moment the head enters it is that side's state. A side is a finite transducer only if
its contents at entry take finitely many values.

- `cutscan.c`: every absolute cut at once. For each cut and each side: number of entries, number of distinct
  contents at entry (64-bit additive hash, capped at 4,096), the entry at which the last new content appeared,
  entry and exit states.
- `edgescan.c`: the same for windows of 4 to 60 cells anchored at the moving left and right extremes of the tape.
- `stream.c` and `kernel.py`: the crossing sequence at one cut as a word over (entry state, exit state), and the
  number of distinct b-kernel subsequences s(b^i n + j) by depth i, for b = 2, 3, 4, 5. A b-automatic sequence has
  a finite kernel, so the count must level off. Checked on Thue-Morse (2 classes in base 2, unbounded in base 3)
  and the capped ruler sequence (7 classes).

## Target 1: 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- (clock and word), 10^9 steps

- The stream is trivially automatic. At the word boundary all 32,761,128 calls are the same letter. Further in,
  the stream is periodic (period 3) or a few long constant runs whose lengths change only at phase ends.
- The end is not finite-state. At the word boundary the word has 32,761,128 different contents in 32,761,128
  calls (exact count, not capped). At every one of the 190 cuts, on both sides, almost every entry finds a
  content never seen before (`cutscan-1RB0RA_...txt`). Crossing counts halve every few cells along the word: the
  word is itself a chain of counters, not a bounded memory.
- This had to fail: a finite end fed a periodic stream becomes periodic, and the phase lengths (7, 10, 13, 19, 26,
  12, 44, 21, 68 ticks, ...) are not.

## Target 2: 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE (counter beside a chaotic edge), 2·10^9 steps

Chosen because the right-edge windows looked small (46 contents of the last 60 cells). That turned out to be the
freshly laid frontier, not the messy part.

- No cut has a finite side: at every absolute cut, distinct contents equal entries to within 1 percent on both
  sides (3,272 of 3,279 at cut 0; 643 of 647 at cut 1000).
- The streams show no sign of being automatic: at cuts 0, 1000 and 1700 the kernel count is maximal at every
  depth in every base (1, 3, 7, 15, 31, 63, 127 in base 2). The streams are short (500 to 5,000 calls), so this
  is weak evidence, but nothing points the other way.

## The rest of the family (39 machines, 3·10^8 steps each)

`cutscan-F08-summary.txt`, `edgescan-F08.txt`. For 36 of the 39, the most repetitive cut with at least 5,000
entries still has thousands of distinct contents (capped) or one new content per entry. The three exceptions are
the same-table machines 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE, 1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA and
1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF: their left 25 cells take about 300 contents in 40,000 entries, but new
ones were still appearing at the end of the run and the stream entering them has five letters and comes from the
chaotic side, not a counter.

## Why, and what it means for the survey

Section F needs two things at once: a stream with real structure (carry lengths) and an end with bounded memory.
In these families the streams at natural cuts are either a single repeated call (then a finite end would already
make the machine periodic) or come from the chaotic side. And the ends are unbounded: they are counters or lists
themselves. A finite-state *abstraction* of the end could still exist, but finding one is the regular-invariant
search that part 2 of the survey lists as failed, so section F adds nothing there.

Where it could still apply: a machine with a fixed-width end and a multi-letter call stream. The driven-end
survey (`tools/driven-end/survey-table.md`) has two such rows, 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- and
1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---, but their ends grow (83 to 137 cells) and their token-level visit law
is already in Lean. The fixed-width ends in that table (60 to 77 cells) are fed one repeated call, so the
automatic-sequence machinery has nothing to act on.

## Reproduce

    gcc -O2 -o cutscan cutscan.c; gcc -O2 -o edgescan edgescan.c; gcc -O2 -o stream stream.c
    ./cutscan 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- 1000000000
    ./stream 1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE 2000000000 1000 | python3 kernel.py
