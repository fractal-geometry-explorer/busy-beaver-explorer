# zonelaw: arithmetic laws in the binary zones of the holdouts

A screen over all 608 holdouts in `BB6_holdouts_608.txt` for one specific kind of emergent behaviour: a stretch of
the tape that reads as a number, and a round trip of the head that changes that number by an affine law with small
coefficients. It was built after busycoq's generated FAR proof of `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD`
(`verify/SpaghettiS16FAR.v`), where the zone, read as binary `a` with `L` digits, becomes `b` with
`3 b = a + m 2^L` at the next visit to the right end. A machine with such a law is a candidate for the same kind
of computed-automaton (FAR) proof, because dividing or multiplying by a constant is something a finite-state sweep
can do, and the top or bottom digits of the result depend on only a few digits of the input.

| file | what |
|---|---|
| `zsnap.c` | runs a machine and prints the tape at the last 200 visits to each end (one per visit, not one per new cell) |
| `zonelaw.py` | finds the zones, reads them as numbers, tests the laws; one machine or a whole list |
| `zrun.py` | the same over a list as a `longrun` job (checkpointed) |
| `test_zonelaw.py` | planted laws on synthetic tapes: fixed-width, variable-length and base-3 tokens, and a counter |
| `report.py` | `results.jsonl` to `RESULTS.md` |
| `results.jsonl` | one line per machine: the token sets tried and every law found (10^8 steps per machine) |
| `RESULTS.md` | the tables |

```sh
gcc -O2 -o /tmp/zsnap tools/zonelaw/zsnap.c
python3 tools/zonelaw/test_zonelaw.py
ZSNAP=/tmp/zsnap python3 tools/zonelaw/zonelaw.py 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD 1e8      # about 6 s
ZSNAP=/tmp/zsnap python3 tools/zonelaw/zonelaw.py --list BB6_holdouts_608.txt 1e8 4 > results.jsonl   # about 5 min on 4 cores
python3 tools/zonelaw/report.py tools/zonelaw/results.jsonl > tools/zonelaw/RESULTS.md
```

## What is tested

The docstring of `zonelaw.py` has the details. In short:

- **Zones.** In each snapshot, the longest stretch that is a word over two tokens of the same width (1 to 6 cells),
  two tokens of different widths (a variable-length code like `10`/`110`), or three tokens of the same width
  (base 3). Candidate tokens come from the most frequent cell patterns of the last snapshots.
- **Sequences.** Consecutive visits to the right end, to the left end, and to either end; one or two visits apart.
- **Laws.** With the most significant digit at either end:
  *F* (top digits), `q x' = p x + m` for `x = a/2^L`, `|p|, q <= 16`, `m` with denominator dividing 12;
  *Z* (bottom digits), `q b = p a + c (mod 2^K)` with `|c| <= 16`.
- **Kinds.** `counter` (p = q), `shift` (p/q a power of the base: the digits only move, as when a zone gains a
  digit per sweep), `scale` (anything else: the number is really multiplied or divided), and `periodic` when the
  digits at the law's end repeat every 2 to 4 visits (a toggle). Pairs whose top (for F) or bottom (for Z) 12 digits
  did not change are skipped, and a sequence where more than 4 laws fit is called degenerate and dropped; without
  these filters any periodic block next to a zone fits dozens of laws.

## Result (3 December 2026)

| best law found | machines |
|---|---|
| scale | 2 (1 strong, 1 weak) |
| counter | 5 |
| shift | 42 |
| periodic | 2 |
| none | 557 |

**Only `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` has a real scale law.** The screen re-finds it without being
told the tokens: `3 b = a (mod 2^K)` on the low digits for all 199 consecutive right-end pairs, and
`6 x' = x + m` on the top digits for 90 of 199 (the others are pairs where junk cells at the top of the zone moved,
so the zone's first digit is not the same digit in both snapshots).

The weak scale hit does not hold up. `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` (base 3, 10 of 29 pairs, two
different constants) gives a different law at 5·10^7, 10^8 and 3·10^8 steps: a coincidence at the edge of the
thresholds. A second weak hit of an earlier pass, `1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB---`, is now classed
as periodic, and finds no scale law at 5·10^7 or 3·10^8 steps.

The counters, checked by hand against each machine's README:

| machine | what the screen sees | what it is |
|---|---|---|
| `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` | a counter in the code `011`/`1011` | the "recursive counter riding a growing wall" family it is already filed under |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | a 24-digit zone in the code `110`/`1110` whose top digits count up by 1/4 | the same family |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | `b = a + c` every two right-end visits, c in {-10, -2, 6} | the block `(101110)^n` whose n grows by one every two trips (its README) |
| `1RB1LA_1LA1RC_1RD0RB_1LE1LD_---1LF_1RA0LF` | weak (10 of 16 pairs) | the slow counter of its README |
| `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` | the low digits of a 10,000-digit zone in the code `10`/`110` go down by 1 at about half of the right-end visits | not a counter: the low end alternates `...0101`, `...0100` with travelling defects. busycoq PR 125 proves the machine never halts: a translated cycler after a transient of about 1.565·10^12 steps |

The 42 shifts are zones that grow by appending fixed digits at one end (bouncer-like, not arithmetic), and the 2
periodic machines have zones whose ends repeat every 2 to 4 visits.

**What this rules out, and what it does not.** Among the holdouts, the divide-by-3 behaviour of the busycoq FAR
example is unique as far as this screen can see: no other machine has a zone in base 2 or 3, with tokens of up to
6 cells, whose number is multiplied by a small fraction per visit to an end. It does not rule out arithmetic laws
in other encodings: zones whose digits are separated by growing blocks, numbers held in unary counters (the
Collatz-like family in `tools/collatz` and `tools/number-theory` is of that kind), laws between visits that are not
visits to an end, or coefficients above 16. Earlier screens point the same way: the crossing-sequence screen
(`notes/xseq-screen-608-20261203.txt` in the project files) found the FAR example to be the only Spaghetti machine
whose round trips are finite transductions.
