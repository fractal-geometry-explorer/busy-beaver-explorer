# Can an orbit hunt follow residues and skip the big numbers? (23 December 2026)

Brainstorm item 25 of 23 December: "where a halt needs the orbit value in a residue class, follow only the residues
with modular exponentiation and skip the big numbers". The 13 coin machines of `holdouts/HUNT_VALUE.md` are the
target: each probably halts, at a decision that a remainder makes, after a run no computer can do.

**Answer: no map on the board can be followed that way, and the screen below measures why.** A residue walk works
when the branch taken and the next residue are functions of the current residue for one fixed modulus (x -> 5x + 2,
or the towers of busycoq PRs 64, 66 and 75, which divide a bounded number of times per level). Every big-number map
here instead uses up digits at every event:

- 21 maps divide at every event (by 2, 3, 4 or 10). To know the remainders for N more events the walk must carry
  the number modulo 2^(rN), with r from 0.13 to 3.3 bits per event. In every one of them r is 1.3 to 7.4 times the
  number's own growth, so the "residue" is the whole number.
- 6 maps multiply by 3 and compare with thresholds that grow like 2^i. Their low digits are closed, but each
  event reads 0.91 to 0.98 bits of the leading digits, and the leading digits of 3^t x depend on all of x. That is 1.4 to 4.3 times what the number gains.
- 1 map (`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`, the two binary counters) needs fewer digits than it gains:
  a walk on about 36% of the bits would do. Its chance of ever halting is below 10^-31,000,000, so nothing is
  gained by building it.

So the item gives no faster hunt and no new decision. It adds a tool that answers the question for any new map in
seconds, and it agrees with the hand analysis of 4 December (`/mnt/project-files/notes/tower-residues/H2_APPLICABILITY.md`,
features 2 and 3).

## The screen

`residue_screen.py` takes each map module of `tools/sweep/maps` (40 maps, the text Lean proved) and three more maps
transcribed from holdout folders. It runs the orbit until the numbers have 6,000 bits, records the next 3,000
events, and repeats them with one big number x replaced by x + M. What must agree at each event is the branch
label, the bit length of every number, and every number mod 12. M = 144·B^e for B = 2, 3, 6, 10, 210, with B^e
near 2^16, 2^64, 2^256, 2^1024 (low digits) and near x/2^1024, x/2^256, x/2^64 (leading digits). The number of
events L that still agree gives two rates:

- **low digits**: bits of x mod B^e used up per event (0 when a modulus of at most 64 bits keeps all 3,000 events);
- **leading digits**: bits of relative precision used up per event (0 when a change of 2^-57 of x keeps them all).

`--selftest` checks five synthetic maps with known answers: x -> 5x + 2 and a tripling map branched on x mod 4 are
followable; floor(3x/2) uses 1 bit per event, floor(4x/3) uses log2 3 = 1.585, and tripling against thresholds
10·2^i uses log2 3 - 2/3 = 0.92 bits of leading digits per event.

```sh
python3 tools/sweep/residue/residue_screen.py --selftest      # 5 s
python3 tools/sweep/residue/residue_screen.py                 # all maps, 25 s
python3 tools/sweep/residue/residue_screen.py SLUG            # one map, with the table of L per number
```

The rates are measured on one stretch of the real orbit, not proved. For the 3/2 maps they are the known 2-adic
fact that t parities of floor(3x/2) are a bijection of x mod 2^t.

## Results (`screen_20261223.json`)

Growth and both rates are in bits per event (an event is one `accel` call of the module, else one `step`). The last
column is (low + leading) / growth: above 1, the digits a walk must carry outgrow the number itself.

| machine | kind | growth | low digits | leading digits | needed / gained |
|---|---|---|---|---|---|
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | segmented-counter | 15.767 | 5.63 | 0 | 0.4 |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | base-31/10 | 1.632 | 3.33 | 0 | 2.0 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | reset-table | 1.213 | 1.58 | 0 | 1.3 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | power-of-2 | 0.668 | 0 | 0.937 | 1.4 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | power-of-2 | 0.662 | 0 | 0.906 | 1.4 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | parity-3/2 | 0.585 | 1 | 0 | 1.7 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | reset-table | 0.585 | 1 | 0 | 1.7 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | reset-table | 0.585 | 1 | 0 | 1.7 |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | parity-3/2 | 0.585 | 1 | 0 | 1.7 |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | parity-3/2 | 0.585 | 1 | 0 | 1.7 |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | parity-3/2 | 0.585 | 1 | 0 | 1.7 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | parity-3/2 | 0.585 | 1 | 0 | 1.7 |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | parity-3/2 | 0.585 | 1 | 0 | 1.7 |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | power-of-2 | 0.456 | 1 | 0 | 2.2 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | parity-3/2 | 0.415 | 1.58 | 0 | 3.8 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | power-of-2 | 0.400 | 1.98 | 0 | 5.0 |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | reset-table | 0.390 | 1 | 0 | 2.6 |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | subtractive-3x | 0.307 | 0 | 0.965 | 3.1 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | subtractive-3x | 0.306 | 0 | 0.979 | 3.2 |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | subtractive-3x | 0.304 | 0 | 0.984 | 3.2 |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | parity-3/2 | 0.292 | 0.5 | 0 | 1.7 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | parity-3/2 | 0.292 | 0.5 | 0 | 1.7 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | stack | 0.278 | 0.554 | 0 | 2.0 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | subtractive-3x | 0.216 | 0 | 0.928 | 4.3 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | power-of-3 | 0.215 | 1.58 | 0 | 7.4 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | power-of-2 | 0.213 | 1 | 0 | 4.7 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | power-of-2 | 0.197 | 1 | 0 | 5.1 |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | phase | 0.039 | 0.134 | 0 | 3.5 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | subtractive-3x | 0.001 | no modulus helps | 0 | slow growth |
| `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE` | doubling-pay | 0.001 | no modulus helps | 0 | slow growth |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | frame | 0.001 | 0 | 0 | slow growth |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | doubling-pay | 0.001 | 0 | 0 | slow growth |

Four maps grow by under 0.01 bits per event (a few hundred bits after 300,000 events). Their exact runs are cheap
already, and their halting tests are equalities between two numbers (2k = n + 7, c - b = 2), which no remainder
decides. "No modulus helps" there means the number tested is a countdown whose size is what matters.

In 11 more maps the numbers stay under 20 bits, so there is nothing to skip: `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`, `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`, `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC`, `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE`, `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`, `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC`, `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE`, `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`, `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE`, `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`, `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD`. These include the hunts with
the best odds on `HUNT_VALUE.md` that have a module here (`1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`,
`1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`): their cost is the number of events, not the size of the numbers.

## The 13 coin machines

"Needs" is what the next decision reads, from the rate above times the events to that decision.

| machine | events to the next decision | digits used per event | what the decision needs |
|---|---|---|---|
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | about 10^101 | 1 bit (growth 0.585) | a number of 10^101 digits, whole |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | about 2·10^770 | one decimal digit (growth 1.63 bits) | a number of 10^770 digits, whole |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | about 2^1478 | 0.5 bits per stretch (growth 0.29) | 2^1477 bits |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | about 2^399,946 | 0.5 bits per stretch (growth 0.29) | 2^399,945 bits |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | 5.67·10^39,990 | 1 bit (growth 0.585) | 10^39,990 bits |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | about 5·10^2901 | 1.58 bits (growth 1.21) | 10^2902 bits |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | about 10^22 | 1 bit (growth 0.585) | 10^22 bits |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | about 10^1138 | 1 bit (growth 0.585) | 10^1138 bits |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | about 10^24,684,623 | 1 bit (growth 0.585) | that many bits |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | about 3.8·10^11 | 2 bits (growth 0.54), from its README, not rerun here | two numbers of 6·10^10 digits (25 GB each), whole |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | 1.6·10^16 rounds | 1 to 2 bits per blow-up, from its README, not rerun here | a state of about 10^16 bits |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`, `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | 2^(2.5·10^9) and 2^(1.3·10^5) sweeps | not a remainder: the first state out of a product of 8·10^9 (410,984) two-state transducers; the group is not contracting (H2 note) | no known shortcut |

The only decision whose data would fit on any real machine is the next run-out of
`1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`: two 25 GB integers, run by divide and conquer on the low bits. That is
far outside the 4 cores, 15 GB of memory and 254 MB checkpoints available here, and its prize is a 1 in 9 chance of
a halt.

## What the valid form of the idea is, and where it is already used

For a map that divides by q at every event, the next k events depend only on x mod q^k, and their composition is
one affine map of the high part. That does not skip the big number, but it touches it once per k events (a table),
or, applied recursively, runs N events on N-bit numbers in about M(N) log N instead of N^2. The repository already
has it where runs were limited by number size:

- `holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/py/fastwalk.py` (ceil(3y/2) by divide and conquer; the third
  epoch's 140 million macro steps);
- `holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/py/orbitfast.py` (the base 31/10 digit map);
- the tables mod 3^k of `crun` in the halt hunt of `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`.

A generic version for `gmpmap` would speed up the deep runs of the 3/2, 4/3 and 8/3 maps by a constant factor. None
of those runs is short of a decision by a constant factor (the table above), so it was not built.

## Backwards it does work: `backsieve.py` (24 December 2026)

Three of the six tripling maps are one map, as they should be: the three machines are one transition table
started in three states (their "Related machines" sections). With h_k = 5·2^k − k − 6 and h_k < n < h_(k+1) ("level k"),

    n  ->  3n − 10·2^k + 3k + 14,        halt exactly when the orbit lands on some h_t

is the README closed form of `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` (start 4). The map of
`1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` is the same map with the same thresholds (its c_i is h_(i+1); its
orbit of 1 enters at 7), and the map of `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` is its copy under N = 2n + 2
(start 22, so n = 10). The three orbits (7, 18, 34, ...; 4, 9, 24, ...; 10, 27, 61, ...) share no value in their
first 3,000 terms, so these stay three questions about one map. `backsieve.py check` confirms both identifications
on the modules of `tools/sweep/maps` (2,000 orbit steps each).

Forwards, each event reads 0.9 bits of leading digits. Backwards the map contracts: a value has at most one
predecessor, (n + 10·2^k − 3k − 14)/3, which must be an integer inside its level, and that fails one time in three.
Every node of the backward path from h_t is (a·2^t − b·t − c)/(3^d·2^e) with small a, b, c, so the test at step d
needs only 2^t mod 3^(d+1): modular exponentiation on numbers of about a hundred bits, whatever t is. This is the
residue walk the item asked for, run from the halting value instead of from the start.

**Result.** For every t from 400 to 100,000,000 the backward path from h_t dies within 43 steps (deepest at
t = 55,787,535). A halt on h_t needs a path of more than 131 steps back to the start, so **none of the three orbits
lands on a threshold h_t with t < 10^8**; the levels below 400 are covered by the forward runs. A halt of any of the
three machines therefore needs its number to pass 2^(10^8) first. Before this the forward runs had reached numbers
of 5.3 million bits (`1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`), 667,000 bits
(`1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`) and about 66,000 bits (`1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE`).
The scan takes 5 minutes on 4 cores and is linear in the bound (`backsieve_20261224.json`).

This does not decide the machines. The paths die like independent draws: of 99,999,600 thresholds, exactly one
third die at once and two thirds of the rest at each further step, which is the statement that the base-3 digits
of numbers built from 2^t look random. Showing that no path ever lives 1.5·t steps is a question of the Erdős type
about the ternary digits of powers of two. What the sieve adds is that the bound no longer costs big-number
arithmetic, and that it holds for every start below level t − 130, not only for the three real ones.

**Proved in Lean since (27 December 2026).** The closed forms are now proved for all three machines
(`lean/Closed.lean` in their folders), and `tools/lean/TM/PowSieve.lean` proves the backward walk and runs it with
compiled code for every t from 600 to 10^10 (`tools/lean/PowSieve/`). So none of the three halts in its first
2^(10^10) steps. The rest of this section describes the Python scan of 24 December.

What it rested on: the closed forms of the maps. For `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` the module is the
Lean map with its doubling loop summed; for `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` the closed form is checked
against the Lean map for n < 200,000 and 10,000 orbit states, not proved; for
`1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` it is checked for n ≤ 200,000, not proved. The residue walk equals exact
integer arithmetic for every t from 400 to 2,000 (`backsieve.py check`).

```sh
python3 tools/sweep/residue/backsieve.py check              # 20 s
python3 tools/sweep/residue/backsieve.py scanall 1e8        # 15 minutes on 4 cores
```

The other three tripling maps (`1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA`,
`1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD`, `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE`) and
`1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` act on two or three numbers and halt on an equality between them; a
backward walk for them is the natural next step and has not been tried.
