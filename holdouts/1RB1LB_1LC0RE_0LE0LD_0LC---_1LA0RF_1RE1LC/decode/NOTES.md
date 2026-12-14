# Frozen segments and a travelling marker (F09 decode, 14 December 2026)

Observed in one simulation from blank tape to 3·10^10 steps (no halt). Nothing here is proved.

With x = `1110`, at the new left records the tape is

    [left run x^a] 10110 [x^S_k] 10110 ... 10110 [x^S_1] 10110 [x^b 00 x^c] 111      (plus a moving marker 00)

so it is a list of **segments** separated by the word `10110`, plus a marker `00` that travels through them.

- **The segments are frozen.** Apart from the leftmost and rightmost ones, each segment keeps its total number of
  words to within ±5, even while the `00` marker passes through it (the marker splits it into x^p 00 x^q, with p + q
  constant). Totals in this run are about 70 (the last segment), 1,939, 4,345 and 25,426.
- **New segments are born at the left.** The left run grows. At times a fresh 1-word run splits off at the left
  end, and the old left run becomes a frozen segment. Births seen: step 65,499 (segments 1 and 66), 46,518,822
  (1,943), 485,827,455 (4,342), and about 1.25·10^10 (about 25,400). The sizes do not follow an obvious formula,
  and the gaps between births are irregular: a factor of 710, then 10.4, then about 26.
- **The marker.** The `00` marker crosses segments without changing their totals. In the last segment, x^b 00 x^c,
  each pass moves words from b to c (about 20 per pass at 3·10^9 steps). When b runs out the last segment restarts
  one word longer: 75, 76, ..., 83 over 0.1·10^9 to 1.6·10^9 steps. So the last segment is a slow counter, and the
  far-right `111` end grows slowly.

Halting needs D to read 1. D is entered only from C reading 1. A decision needs, first, the exact marker passage as
symtm rules (the README's twelve shift rules are its pieces), then the rule for the restart of the last segment and
for a birth at the left.

Reproduce: `gcc -O2 -o leftrec leftrec.c && ./leftrec 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC 3000000000 1000 | python3 runs.py 1110`.
