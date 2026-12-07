# DeepMind step maps as rsys files, and a closed-set screen on them (7 December 2026)

Follow-up to `../stepmap-nearmiss`: 31 of those maps approach a halting arm within one unit all the time and never
hit it. Is that a *local* invariant that a closed set (and then a short Lean proof) could capture? This folder checks.
Result: **no, for every map tried**. Nothing here decides a machine.

## Files

| file | what it is |
|---|---|
| `dm2rsys.py` | translates a DeepMind segmented `stepMacro : SegMode → List X → List Y → Option SegState` (plus helpers on the two lists) into `rsys/0.1` (`tools/rsys/SPEC.md`): one mode per `SegMode` constructor and per helper, stacks L and R top first, token constructors numbered, first-match order kept, `none` arms as `HALT` |
| `rsys/` | the 30 translations that the converter handles (of the 44 near-miss maps; the other 14 use list helpers such as `push0R` in their bodies, helpers with more than two arguments, or sums of two variables) |
| `mktrace.py`, `valall.py` | check a translation: DeepMind's own map compiled with Lean prints its first states, and the rsys runner must give the same sequence (helper modes skipped). **All 30 agree for 3,000 macro steps.** |
| `absint2.py`, `run2.py` | a closed-set screen with a 2-factor list abstraction: each list is its top k values exactly, the set of values that can lie directly below them, and one global set of pairs "y can lie directly under x" per list; values exact below T, else known mod m. Sound; iterated until the pair sets stop growing; exact first-match with every concretisation of the popped prefix (so no spurious gaps) |

## Results

`tools/rsys/rsys.py absint` (top window plus the *set* of values below) with (T, m, k) = (4, 2, 2), (8, 4, 3),
(12, 6, 4): no file closes without a reachable halt door; most settings report thousands of possible gaps as well.

`absint2.py` with (T, m, k) = (6, 2, 2), (8, 2, 3), (8, 4, 4), (12, 2, 4): 105 of the 120 runs close, **all with
a reachable halt door**, none with a gap; 15 runs exceed 200,000 abstract states. So even the stronger abstraction
lets the halting pattern through for every map.

Why, for the marker-counter (F05) machines: the halting arm `.mD, 1 :: 0 :: _` needs the left list to show `1` above
`0` when the head arrives in mode mD. A direct run of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE--- shows such a pair
**does occur in the list** (rarely, deep down: e.g. at depth 430 of 1,062 entries after 2.6·10^6 macro steps) and
is consumed before the head meets it in mode mD. So "never `1 :: 0` in mD" is not a property of short windows; it is
the family's open question (the merges of drifting markers), and no local lemma will prove it. In
1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD--- the halt needs a right-list head ≥ 2 in mode mCL; it is created only by
mode mCR meeting a left-list head 0 while the right head is 1, which needs the left list to show `1 1 0` in mode mD;
that factor never occurred near the top in 3·10^7 macro steps, but the set of 3-factors near the top was still growing
slowly (48 → 53 between 1.3·10^5 and 2·10^6), so a fixed factor language is not in sight either.

| machine | `absint2.py` runs |
|---|---|
| `1RB---_0LC0LB_1RF0LD_1RE0RB_1LB0RC_0RD1RA` | T=12 m=2 k=4: over 200,000 states; T=6 m=2 k=2: closed, 7180 states, halt door reachable; T=8 m=2 k=3: closed, 46404 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---` | T=12 m=2 k=4: closed, 42625 states, halt door reachable; T=6 m=2 k=2: closed, 2321 states, halt door reachable; T=8 m=2 k=3: closed, 9223 states, halt door reachable; T=8 m=4 k=4: closed, 34753 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LC---` | T=12 m=2 k=4: closed, 4387 states, halt door reachable; T=6 m=2 k=2: closed, 459 states, halt door reachable; T=8 m=2 k=3: closed, 1454 states, halt door reachable; T=8 m=4 k=4: closed, 4387 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` | T=12 m=2 k=4: closed, 44961 states, halt door reachable; T=6 m=2 k=2: closed, 5863 states, halt door reachable; T=8 m=2 k=3: closed, 15788 states, halt door reachable; T=8 m=4 k=4: closed, 44961 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RB---` | T=12 m=2 k=4: closed, 30391 states, halt door reachable; T=6 m=2 k=2: closed, 1754 states, halt door reachable; T=8 m=2 k=3: closed, 6529 states, halt door reachable; T=8 m=4 k=4: closed, 23555 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | T=12 m=2 k=4: over 200,000 states; T=6 m=2 k=2: closed, 7119 states, halt door reachable; T=8 m=2 k=3: closed, 46402 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` | T=12 m=2 k=4: closed, 13541 states, halt door reachable; T=6 m=2 k=2: closed, 1661 states, halt door reachable; T=8 m=2 k=3: closed, 3993 states, halt door reachable; T=8 m=4 k=4: closed, 13541 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LB---` | T=12 m=2 k=4: closed, 84646 states, halt door reachable; T=6 m=2 k=2: closed, 13580 states, halt door reachable; T=8 m=2 k=3: closed, 43001 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | T=12 m=2 k=4: closed, 18995 states, halt door reachable; T=6 m=2 k=2: closed, 1926 states, halt door reachable; T=8 m=2 k=3: closed, 5631 states, halt door reachable; T=8 m=4 k=4: closed, 18995 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0RE---` | T=12 m=2 k=4: closed, 13744 states, halt door reachable; T=6 m=2 k=2: closed, 2009 states, halt door reachable; T=8 m=2 k=3: closed, 4238 states, halt door reachable; T=8 m=4 k=4: closed, 13744 states, halt door reachable |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_1LB---` | T=12 m=2 k=4: over 200,000 states; T=6 m=2 k=2: closed, 7176 states, halt door reachable; T=8 m=2 k=3: closed, 46407 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---` | T=12 m=2 k=4: closed, 42620 states, halt door reachable; T=6 m=2 k=2: closed, 2321 states, halt door reachable; T=8 m=2 k=3: closed, 9223 states, halt door reachable; T=8 m=4 k=4: closed, 34748 states, halt door reachable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LE---` | T=12 m=2 k=4: closed, 30383 states, halt door reachable; T=6 m=2 k=2: closed, 1755 states, halt door reachable; T=8 m=2 k=3: closed, 6526 states, halt door reachable; T=8 m=4 k=4: closed, 23547 states, halt door reachable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RA---` | T=12 m=2 k=4: closed, 4384 states, halt door reachable; T=6 m=2 k=2: closed, 459 states, halt door reachable; T=8 m=2 k=3: closed, 1459 states, halt door reachable; T=8 m=4 k=4: closed, 4384 states, halt door reachable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` | T=12 m=2 k=4: closed, 44958 states, halt door reachable; T=6 m=2 k=2: closed, 5863 states, halt door reachable; T=8 m=2 k=3: closed, 15794 states, halt door reachable; T=8 m=4 k=4: closed, 44958 states, halt door reachable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RA---` | T=12 m=2 k=4: closed, 13538 states, halt door reachable; T=6 m=2 k=2: closed, 1663 states, halt door reachable; T=8 m=2 k=3: closed, 3996 states, halt door reachable; T=8 m=4 k=4: closed, 13538 states, halt door reachable |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | T=12 m=2 k=4: over 200,000 states; T=6 m=2 k=2: closed, 7120 states, halt door reachable; T=8 m=2 k=3: closed, 46399 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | T=12 m=2 k=4: closed, 18984 states, halt door reachable; T=6 m=2 k=2: closed, 1927 states, halt door reachable; T=8 m=2 k=3: closed, 5629 states, halt door reachable; T=8 m=4 k=4: closed, 18984 states, halt door reachable |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RE---` | T=12 m=2 k=4: closed, 84643 states, halt door reachable; T=6 m=2 k=2: closed, 13581 states, halt door reachable; T=8 m=2 k=3: closed, 43004 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | T=12 m=2 k=4: over 200,000 states; T=6 m=2 k=2: closed, 7177 states, halt door reachable; T=8 m=2 k=3: closed, 46404 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0LD_0LB1RC_0RD---_1RE0RF_1LF0RA_0LA0LF` | T=12 m=2 k=4: closed, 13973 states, halt door reachable; T=6 m=2 k=2: closed, 1353 states, halt door reachable; T=8 m=2 k=3: closed, 4320 states, halt door reachable; T=8 m=4 k=4: closed, 13973 states, halt door reachable |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---` | T=12 m=2 k=4: closed, 13971 states, halt door reachable; T=6 m=2 k=2: closed, 1350 states, halt door reachable; T=8 m=2 k=3: closed, 4327 states, halt door reachable; T=8 m=4 k=4: closed, 13971 states, halt door reachable |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LC---` | T=12 m=2 k=4: closed, 30374 states, halt door reachable; T=6 m=2 k=2: closed, 1759 states, halt door reachable; T=8 m=2 k=3: closed, 6526 states, halt door reachable; T=8 m=4 k=4: closed, 23538 states, halt door reachable |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` | T=12 m=2 k=4: closed, 44955 states, halt door reachable; T=6 m=2 k=2: closed, 5864 states, halt door reachable; T=8 m=2 k=3: closed, 15791 states, halt door reachable; T=8 m=4 k=4: closed, 44955 states, halt door reachable |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---` | T=12 m=2 k=4: closed, 4383 states, halt door reachable; T=6 m=2 k=2: closed, 459 states, halt door reachable; T=8 m=2 k=3: closed, 1459 states, halt door reachable; T=8 m=4 k=4: closed, 4383 states, halt door reachable |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---` | T=12 m=2 k=4: over 200,000 states; T=6 m=2 k=2: closed, 7123 states, halt door reachable; T=8 m=2 k=3: closed, 46399 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RD---` | T=12 m=2 k=4: closed, 13536 states, halt door reachable; T=6 m=2 k=2: closed, 1659 states, halt door reachable; T=8 m=2 k=3: closed, 4003 states, halt door reachable; T=8 m=4 k=4: closed, 13536 states, halt door reachable |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RC---` | T=12 m=2 k=4: closed, 84641 states, halt door reachable; T=6 m=2 k=2: closed, 13578 states, halt door reachable; T=8 m=2 k=3: closed, 43009 states, halt door reachable; T=8 m=4 k=4: over 200,000 states |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | T=12 m=2 k=4: closed, 18985 states, halt door reachable; T=6 m=2 k=2: closed, 1924 states, halt door reachable; T=8 m=2 k=3: closed, 5630 states, halt door reachable; T=8 m=4 k=4: closed, 18985 states, halt door reachable |
| `1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---` | T=12 m=2 k=4: closed, 42618 states, halt door reachable; T=6 m=2 k=2: closed, 2318 states, halt door reachable; T=8 m=2 k=3: closed, 9230 states, halt door reachable; T=8 m=4 k=4: closed, 34746 states, halt door reachable |

## Reproduce

```sh
python3 dm2rsys.py mNNN.lean MACHINE out.rsys.json      # mNNN.lean from jobs/dm-segmented-stepmaps-deep/src
python3 valall.py mNNN 3000                             # needs Lean 4.35.0-rc4 at /opt/lean (see ../stepmap-nearmiss/build.sh)
python3 ../../rsys/rsys.py absint rsys/MACHINE.rsys.json -T 8 -m 4 -k 3
python3 run2.py rsys/MACHINE.rsys.json 8 2 3 200000
```
