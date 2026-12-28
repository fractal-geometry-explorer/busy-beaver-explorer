# 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC

bbchallenge id 125234. One of the six-state holdouts whose halting from blank tape is open (group G11, family **10 and 1110 words, two-ended**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1LC | 1RE |
| C | 1LF | 0RA |
| D | 1LA | 1LD |
| E | 1RC | 0RE |
| F | --- | 1LC |

## Status

Open. Lean (kernel): halting configurations and bounded runs (`lean/Blank.lean`), the halt from `0 C> 0`
(`halt_ctx`) and shift rules (`lean/Rules.lean`), the exact condition for a halt and the sweep rules (`lean/Sweep.lean`), 49 event rules
for all sizes (`lean/Events.lean`), the borrow and carry rules of the two counters (`lean/Counter.lean`),
the three moves of the right half (`lean/TailMoves.lean`). C: no halt
in 2·10^10 steps. Accelerated (`tools/py/bbtools/cjump.py`, trusted computation): no halt in 3.09·10^11 steps; with wider separators (`tools/py/bbtools/cjump_wide.py`, 27 minutes) no halt to about 1.98·10^17 steps (step count from a cost fit with one free coefficient, so approximate: at step 1.5·10^10 the tape equals a direct run's but the count is 2,784,360 too high).

## What it does

An **event** is the head in state E on cell -134 (cells from the start cell; 15,346,830 visits in steps
2.5·10^9-3·10^9; before step ~8.5·10^8 the busiest point was D on cell -108). Two kinds of event dominate:

- short (8 steps): `x 0 0 E> 0 1 1 1` -> `x 1 1 E> 0 1 0 1`;
- long: a run of a+1 ones left of the head becomes `1 1 1 0 0^a` and the `01` words on the right become `0111`
  words (2a+18 steps and up), e.g. `L 1 0 0 1^(a+1) E> 01 0101 1 1^b R` -> `L 1 1 1 0 0^a E> 0111 010 1^b R`.

**Proved**: 49 rules mined from the run (`py/mined.txt`, `py/hand.py` empty), each for every value of its repeat
counts. **Coverage** (3·10^9 steps): 65,868,043 events, 13,872 unmatched (99.98%).

**Where it can halt.** From `0 C> 0` it halts (Lean `halt_ctx`); every halt passes through it (from the table: C0 =
1LF, F0 halts). In 3·10^9 steps it never occurs; `1 C> 0` occurs 25 times (19 before the first event, 6 in uncovered
events, none in a proved rule). It follows (not as a theorem) that a halt would have to come from an uncovered event.

**Every chance to halt is at the right end** (thread "Find the clean reset table for #136"). Every halt passes through
C reading 0 (`0 C> 0` halts). `c/c0.c` logs all such reads: in 2·10^10 steps there are only 26, every one on the first
blank cell past the right end, always with a 1 to its left. From step 6,236 on, the end word cycles with period 3
(`...1110111111`, `...10111011010111`, `...11111101110111`; the end advances 2, 2, 3 cells). A halt needs an overflow to
leave a 0 there instead. Changing one cell of the tape the overflow wave still has to cross (step 695,839,860)
halts the machine in 11 of about 240 cases; inserting two cells never does. So, as for the partner
`1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`, halting looks like a parity question at the right end that the relayout
residues do not enter; the defect accounting that would prove the parity is kept is still open.

## Three moves on the right half (28 December 2026)

Cut the run at the moments when the head stands in D on a cell to the left of everything it has just worked on. On its right there is a word x, and
blank tape behind x. Then only the next one or two cells on the left matter:

- `1`: the word becomes `1 x`;
- `0 1` (the 0 is the further one): the word becomes `0 1 x`;
- `0 0`: the head turns, runs into x from `1 1` and comes back. The word becomes `bounce x`, whatever stands further left.

At step 12 the word is `0 1`. **Proved (Lean, kernel): if `bounce` gives a word for every word that these three moves make from `0 1`, the machine never halts**
(`not_halts_of_tails`, `lean/TailMoves.lean`). This is the guess of the next section without any choice of good words, and it starts at step 12 instead of step 6,236.
The converse is not claimed: a halt on such a word would only show that some left part leads to a halt.

**Tested:** the three moves make 31,518,215 words of at most 34 cells (longer ones dropped), and none leads to a halt (`c/three_moves.cpp`, 24 seconds). The number of words grows by a factor of about
1.7 per cell.

**A warning for proofs.** The word `01011` is not safe on its own: 16 of these moves (with a, b, c for the three, in order: a b a a a b c c a c a b c c c c) lead from it to a halt. Many of the 31.5 million words end in
`01011`, always behind a front that has protected them so far (the shortest is `1010101011`). So a closed set has to keep more than the last cells, and it is not clear how much.

## The last six cells decide (26 December 2026)

**What a halt needs (Lean, `lean/Sweep.lean`).** The machine halts from blank tape exactly when E, at some step, reads a
0 with a 0 on its right and `00` on its left (`halts_iff_doomed`). Going right, the head crosses `0 1^(k+1) 0 1` and
leaves `1 1 0^k 1 0` (`sweep_A`), and `1^k 0 1` and leaves `0^k 1 0` (`sweep_E`), for every k. On `0 1^(k+3) 0 0` it
halts (`halt_sweep`).

**Epochs.** Cut the run at the moments when C reads a 0 on fresh blank tape past the right end (22 of them in 7*10^8
steps). From step 6,236 on, the last six cells at these moments go round `111111`, `010111`, `110111`. The same words
come up from any start: of 240,000 random starts (8 to 30 random cells, `c/late_halts.c`) every halt came before the
third such moment, and none after it, in 200,000 steps each.

**Guess (tested, not proved).** Call the words `111111`, `010111`, `110111`, `101111`, `001111`, `101101` good. If C reads
fresh blank tape behind a good word, then, *whatever stands to the left of that word*, the machine does not halt before
the next such moment, and the word there is good again. **If the guess holds, the machine never halts**, because the run
is behind a good word at step 6,236.

| test | result |
|---|---|
| all left parts, up to 27 cells (26 for `101111`; `c/all_lefts.cpp`) | 19,372,704 tests, no halt, only good words |
| random left parts, up to 60 cells, long epochs copied (`c/epoch_ends.cpp`) | 1,699,393 epochs, 360,577 of them over 30 cells, no halt, only good words |

`101101` starts the same way as `111111`, and `001111` ends inside the word, so four words cover all six. `101111`
is rare (20 of 421,709 epochs after `111111`, 90 of 419,234 after `110111`), and `001111` and `101101` come only after
it. A set with only the first three words is therefore not closed: it fails first at 25 cells.

**Why there is no proof yet.** One half of the tape is arbitrary, so what is needed is a closed set of right parts, as
the head leaves them on the left. Tried, all without success:

- words of up to 14 cells next to the head;
- lists of up to 9 runs with lengths counted mod 2, 4 or 8 (each reaches a false halt, or did not finish in 20 minutes;
  a larger modulus lasts longer);
- small automata learned from the tests (with the first three words only): 34 to 43 states pass all right parts of up to 20 cells and fail at 21 or 22, and
  the number of states grows with the length;
- the last 10 visits at each boundary, for all boundaries at once.

A right part free of `1100` seems to be harmless (no halt found before its end is reached), but `1100` does appear, in
about 1 of 1,000 long epochs. There it is always passed in the harmless way in the tests. A proof has to say why.

**What was learned about the stretches between two `00`** (tests, not proofs). Cut the right part at each `00`.

- If a stretch ends in a single 1 (`...01` before the `00`) and has at least two runs of 1s, no arrival at its far end
  halts: all 232 such stretches of up to 13 cells, both starting states, all left parts of up to 17 cells. Of the
  stretches that end in `11`, about half can halt.
- In the 146,553 different right parts that come up with up to 18 left cells, only 8 contain `1100`. No bound on the
  number of stretches shows: up to five of them occur.
- `1100` arises when a stretch that is a single 1 (`00 1 00`) is merged with what is left of it. What stands behind such
  a stretch gets longer with the depth, 37 different endings at depth 18, so a finite list of endings does not do.

Classes that keep the first a and last b runs of each of the q nearest stretches (run lengths up to 4, longer ones as
"4 or more" or by parity) were searched for a closed set. The coarse ones reach a false halt, also when the last runs
of the tape are kept exactly. The finest one tried (a = b = q = 2, lengths 1, 2, "3 or more", last three runs exact)
was undecided after 52,693,306 cases, with 5.8 million waiting.

**A guided search for a halt (27 December 2026).** With the right side blank and any tape on the left, no halt is known. That is what the guess predicts for the time after the first good word. A similar guess about another machine
had passed millions of tests before a guided search broke it, so we ran one here (`tools/oneside/guided.cpp`). It finds halting tapes on 7 of the 19 sides where complete and random searches had found none. On this machine ten runs
(up to 40,000 tapes at once, up to 400 free cells) found no halt. They looked only for halts, not for a word that is not good. The guess stands, and is still not proved.

In the first 1.5 million right sides (all left parts of up to 22 free cells) no step from one free cell to the next made the right side shorter. The first n cells of these right sides take 114, 323, 916, 2,612 and 7,447 values
(with the state) for n = 8, 10, 12, 14 and 16. The numbers up to 14 no longer grow with depth. They rise by a factor of about 1.7 per cell, so a list of beginnings does not stay small.

**No proof by a small automaton (27 December 2026).** A finite automaton that reads the right side from its far end, with a table of how the head comes back out, would prove that the machine never halts. No automaton with up to 16 states
does (complete, `tools/oneside/automaton.py`; runs of 28 minutes each at 19, 23, 28 and 34 states gave no answer). Nine states are enough to tell 10,000 right sides that occur from 36,000 that lead to a halt, but that automaton is not closed: with only the class of a word known, some returns lead to a halt that
does not happen.

**Stretches: what makes a right side safe (27 December 2026, `c/stretches.cpp`; tests, not proofs).** Let the head stand on a left cell that was never read. It is then in state A or D. Call a right side unsafe if some values of the cells further
left lead to a halt before the head passes the known right cells. Cut the right side at every `00` into stretches.

- Every shortest unsafe beginning of 3 to 16 cells ends in `100`. So a halt needs the head to arrive at the end of a stretch.
- All 609 stretches of 3 to 15 cells that end in `01` are safe. Of the 985 that end in `11`, 585 are.
- All 3,346 right sides of up to 17 cells whose stretches are each safe are safe as a whole. A single `1` is allowed as a stretch too, but not as the first one.
- In 85 million right sides from random runs, all but 0.08% have only stretches that end in `01` (or are a single `1`), with exactly two 0s between them. The exceptions: the last stretch, or more rarely an inner one, ends in `11`, or there is a `000`.

This is not a proof yet, because "every stretch is safe" is not kept from one free cell to the next. With A on a free cell that holds a 0, `1110101001001` becomes `11110111010001` (a `000`), and `101101011` becomes `1101001011`, where the
stretch `1011` is unsafe on its own and only the stretch in front protects it. We looked for a tighter rule and found none:

- the pieces of k cells that can occur (k up to 20);
- the gaps between doubled cells, 2 to 6 gaps in a row, lengths exact up to a limit and then mod 2 or 4;
- 3 or 4 exact gaps in a row, taken from the real runs.

Each of them lets in an unsafe right end such as `...10111` or `...10011`. Such ends do occur, and whether they are safe depends on cells far to the left of them. A proof needs a rule that ties the two together.

**What protects an unsafe end (27 December 2026).** We put every safe front of up to 13 cells before twelve right ends (tests, with at most 24 cells in all).

- Two of the ends, `101011` and `1101011`, are safe behind every front, and `1011` behind all but 1 in 200 of the longest ones.
- `10111`, `10011` and others are safe behind only some fronts, and neither the last 10 nor the first 11 cells of the front decide it in every case.
- Replacing the front by the last K crossings of the head at the cut does not work either: with K = 8 a halt appears after 1.5 million cases, with K = 4 to 7 within 250. Doing this at every spot at once, with K up to 16, also leads to a halt each time
  (`tools/oneside/histories.cpp`; 16 is without the nearest cells and with a learned automaton of 9 states instead). It is always the same one, at a right end `0111`, after a history that looks like a real one.

## A long proved run (27 December 2026)

**No halt in the first 2^6,000 steps** (more than 10^1,806), proved in Lean with `native_decide` (`runs_far`, `lean/LongRun.lean`, 7 minutes,
1 GB). Computed runs had reached 1.67·10^188 steps, and Lean 10^9.

The program is `tools/lean/TM/Stream.lean`. It works for any machine and is proved in the kernel; nothing about this machine is given to it. It
cuts the tape into blocks and looks at the states in which the head crosses each cut.

- A half of the tape gets a list of crossings "in with state q, back with state t", a *stream*, and a block turns its stream into the stream
  for the cells behind it. Streams repeat, so they are kept as shared terms with powers, and 2^k equal crossings cost about k terms.
- Which answers come back is guessed from earlier crossings at the same block. A wrong guess costs time only: the program puts the head where
  the guess first fails and goes on from there.
- When the two halves have answered each other in a cycle, the cycle is repeated as often as both sides allow, at once.

This is a bound. Whether the machine ever halts stays open.

## Files

- `py/rules.py` writes `lean/Counter.lean` (`tools/py/bbtools/hubrules.py`).
- `py/events.py` writes `lean/Events.lean` and `c/rules.txt`; `py/mined.txt`, `py/hand.py`.
- Batch tools in `../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/`: `./evcov M 3000000000 -134 E c/rules.txt 0 0 'C:<00'`.
- `lean/rules.py` writes `lean/Rules.lean`; `lean/Sweep.lean` is written by hand.
- `c/stretches.cpp`: which stretches are safe, and which occur (usage in the file).
- `c/three_moves.cpp`: all words of the three moves up to a given length; `lean/TailMoves.lean`: the theorem about them, written by hand.
- `c/late_halts.c`, `c/all_lefts.cpp`, `c/epoch_ends.cpp`: the tests of the six-word guess (usage in each file).

## Next steps

Prove the six-word guess above: it would settle the machine (it never halts). The missing piece is why `1100` is always
passed in the harmless way.

Older: Fit the four-turn layout after step 1.34·10^11 (a period-4 hub with the counters further from it), then decode the overflow; the 49 event rules of `lean/Events.lean` and the counter rules of `lean/Counter.lean` cover the counting phase.

## Pages

- [`pages/holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/explainer.html`](../../pages/holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/explainer.html)
- [`pages/holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/proof-status.html`](../../pages/holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/lean/check.sh
holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/lean/check_long.sh     # the long run with compiled code (7 minutes, 1 GB)
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC 1e9 C 2 -1
python3 tools/py/bbtools/cjump.py 1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC 1e3000 1800      # accelerated, 30 minutes
python3 holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/py/rules.py                        # writes lean/Counter.lean
g++ -O3 -o all_lefts holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/c/all_lefts.cpp && ./all_lefts 111111 25    # about 10 s, 1 GB
g++ -O3 -o epoch_ends holdouts/1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/c/epoch_ends.cpp && ./epoch_ends 111111 150000 60 11
```

## chain2x run (10 December 2026)

The split-tape engine `tools/py/chain2/chain2x.cpp`, run exactly on its mirror image (`--mirror`) from blank tape, reaches 1.67·10^188 steps without a halt (110-minute run; the longest earlier run reached 1.98·10^17 steps (`cjump_wide.py`)). Its event tapes equal plain C simulation up to about 10^10 steps. See `tools/py/chain2/screen_f08_so/README.md`.
