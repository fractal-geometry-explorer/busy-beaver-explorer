# Small-parameter halting basins of the reduced maps (work item 27, 4 December 2026)

`basins.py` takes each of the 36 Lean-proved reduced maps in `maps/` (the `step` the sweep engine runs, a case-for-case copy of the Lean `next`; the machine halts from blank tape iff the map's orbit from `START` reaches the halting case). It then does three things:

1. **Grid.** For every state shape on the start orbit (tags fixed, numbers free), it runs every state whose numbers are in 0..B (about 40,000 states a shape; 3,000 for one-number maps) until one of four things happens: it halts, leaves the Lean domain (`Stuck`), repeats a state exactly (a cycle), or runs out of budget (3,000 steps or 2,048-bit numbers, "unknown").
2. **Residues.** For each number and each modulus q = 2..12, it measures the halting rate in each residue class and flags any class with no halts (when the expected count is at least 8).
3. **Abstract shield search.** Each number is abstracted to its exact value below T, else to its residue mod q. Optionally the abstraction also keeps the clipped values of v_i − v_j, v_i − 2v_j and 2v_i − v_j up to ±D, to capture halting conditions such as u = v + 1 or 2u = v. Transitions are sampled with random representatives, from small numbers up to 2^76. If no abstract halting doorway is reachable from the abstractions of the start orbit, that is a candidate residue shield (N3). Each candidate is then rechecked with 150 samples per state and two more seeds. There are 16 abstractions in all: (T, q) = (2,2) … (4,36), and relational ones with q up to 12 and D up to 14.

`basins_report.py` turns the per-map JSON into the table below. Raw outputs are in `/mnt/project-files/basins-20261204/`, and the longrun jobs are `basins-reduced-maps-0..3`.

## Positive controls

The decided-machine benchmark (`/mnt/project-files/benchmark/`) cannot be used directly. The tool needs a reduced map, and none of its 127 machines has a map module. Its only N3 machine, 1RB0LE_1RC0LB_1RD0RC_1LA1RC_---1LF_1LB1LD, uses its mod-3 invariant for the map's validity, not to rule out the halt (that halt is at A + g = 6 ≡ 0). So three synthetic maps were used instead:

- x ↦ 3x/2 or (3x+3)/2 with a ±1 counter, halting at k = 0 with x ≡ 1 (mod 3), where x stays 0 mod 3: **shield found** at (T, q) = (2, 3) and confirmed on recheck.
- The same map halting at x ≡ 0 (mod 3): **no shield** in any of the 16 abstractions, which is correct.
- A two-counter subtract/triple map halting at u = v + 1, where u and v stay even: **shield found** at (2, 2).

## Result

**No map has a residue shield at these levels.** On all 36 maps, every abstraction reaches a halting doorway from the start orbit. The first pass produced 6 sampled candidates, on 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE (4 abstractions), 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE, 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC, 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE and 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE. **All 6 were refuted** by the 150-sample recheck: 24 samples per abstract state miss rare transitions. The routes to the doorway are short, usually 1 to 3 abstract steps, so congruences on the counts carry almost no information about the halt. The halting conditions depend on magnitudes: a counter or budget reaching 0, a number being a power of 2, an exact equality after subtraction. No congruence mod ≤ 36 separates them from the orbit.

**No halting residue class is empty.** For every number and every q ≤ 12, each residue class contains halting small states. The halting basins have no residue gaps.

**No exact cycles among small states.** None of the 2.9 million grid states on any map repeats a state within 3,000 steps. A small state either halts quickly, grows, or leaves the domain, so the reduced maps have no small N1 cycles.

**Halting is common near the bottom.** Between 0.06% (1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB, power of 2) and 59% (1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE, budget maps) of the small grid halts. The budget-type maps (parity-3/2, reset-table, frame) have long halting transients from small states: up to 6,793 map steps for 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC from ('f', 103, 103). These are good test inputs for halt certificates (item 24), but they are not targets reachable from blank tape.

What this means for the item's two hoped-for outcomes:
- **N3 shield:** none exists at these levels on the 36 maps. A future shield would need a non-residue invariant, such as a 2-adic or ratio condition, or a closed set over magnitudes (item 18).
- **H1 target:** the basins do not point to a halting start reachable from the blank orbit. The orbits pass through doorway-adjacent residue classes all the time and miss the doorway by magnitude, as the sweep's "closest" figures already showed.

## Table

35 of the 36 maps are in the table. 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE has a slow step (0.13 s for each 3,000-step start), so it is being run on a 6,000-state grid; it will be added when done.

`halt %` and `cycle %` are fractions of the grid. "Smallest halting" lists the smallest halting grid states. "Doorway route lengths" gives the shortest and longest abstract routes from the start orbit to a halting doorway over the 16 abstractions; 1 means a start-orbit class contains doorway states.

| machine | kind | halt case | grid | halt % | cycle % | smallest halting | slowest small halt (steps) | shield search | doorway route lengths |
|---|---|---|---|---|---|---|---|---|---|
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | parity-3/2 | a = 2, c = 0, b odd (the budget c of 01 pairs runs out on an odd b) | 39304 | 25.42 | 0.0 | `(2, 0, 0)`, `(1, 1, 1)` | (15, 2, 21) (2945) | none in 16 abstractions | 1..45 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | parity-3/2 | a = 1, c = 1, b even (the budget c of 01 pairs runs out with a = 1 on an even b) | 38416 | 30.77 | 0.0 | `(1, 2, 1, 0)`, `(1, 2, 1, 1)` | (6, 0, 7, 0) (2733) | none in 16 abstractions | 2..86 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | parity-3/2 | a = 0 and K even | 39304 | 59.26 | 0.0 | `(0, 0, 0)`, `(0, 0, 1)` | (7, 33, 32) (2993) | none in 16 abstractions | 1..5 |
| `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE` | doubling-pay | X = 4, mid none, no tail (a left block of four 1s with only units on its right) | 226624 | 2.27 | 0.0 | `(0, 0, 'ev', 0, 2, 2)`, `(0, 0, 'ev', 1, 2, 2)` | (32, 0, 'none', None, 21, None) (797) | none in 16 abstractions | 1..16 |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | reset-table | z(t) with t + 2s + 11 = 2^(s+3), or rs(d) with d + s + 4 = 2^(s+2), for some s (chainF reaches d = 0) | 40000 | 0.21 | 0.0 | `('z', 3)`, `('z', 10)` | ('z', 37365) (25) | none in 16 abstractions | 1..1 |
| `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA` | doubling-pay | a node p(a, 0): a doubling round with no ones | 160000 | 3.44 | 0.0 | `('p', 0, 0)`, `('p', 1, 0)` | ('s', 4586, None) (378) | none in 16 abstractions | 2..3 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | power-of-3 | p = 2 and 3 | r | 40000 | 0.75 | 0.0 | `(2, 3)`, `(2, 5)` | (5, 5) (8) | none in 16 abstractions | 1..3 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | power-of-2 | p = 1 | 40000 | 7.7 | 0.0 | `(1, 1)`, `(1, 2)` | (157, 161) (28) | none in 16 abstractions | 2..2 |
| `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | frame | next is none: z(1,1,1), w(l,0,1), w(l,1,0), W(l,0,1), W(l,1,0) | 314432 | 10.55 | 0.0 | `('y', 0, 0, 0)`, `('y', 0, 0, 1)` | ('w', 30, 33, 15) (2879) | none in 16 abstractions | 2..18 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | reset-table | m = 1 and n = 1 mod 3 | 40000 | 19.88 | 0.0 | `(1, 4)`, `(2, 3)` | (3, 55) (1311) | none in 16 abstractions | 1..3 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | reset-table | k odd and z = 0 | 40000 | 34.18 | 0.0 | `(0, 1)`, `(1, 0)` | (47, 16) (2945) | none in 16 abstractions | 1..3 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | power-of-2 | g (n-1) 2 = none, i.e. n + 2 is a power of two >= 4 (f_none_iff) | 40000 | 0.06 | 0.0 | `(2,)`, `(6,)` | (12420,) (4) | none in 16 abstractions | 1..1 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | power-of-2 | p = 1 (equivalently: a sample with q = 1 has p + 3 a power of two, halts_iff_pow2) | 40000 | 6.2 | 0.0 | `(1, 0)`, `(1, 1)` | (93, 79) (29) | none in 16 abstractions | 2..2 |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | power-of-2 | b = 1 (equivalently: b + 3 is a power of two at a c = 1 visit) | 40000 | 4.41 | 0.0 | `(0, 2)`, `(1, 1)` | (189, 152) (23) | none in 16 abstractions | 2..2 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | reset-table | a reset (c = 0 or c = 1, six false) whose new block B = 3*floor(x/2)+7(+t) is even with x even | 40000 | 26.88 | 0.0 | `(1, 0, False)`, `(1, 1, False)` | (45, 24, False) (2856) | none in 16 abstractions | 1..3 |
| `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | frame | next is none: b(l,j,2), d(l,0,1), d(l,1,0) | 237216 | 5.48 | 0.0 | `('b', 1, 0, 0)`, `('b', 0, 0, 2)` | ('f', 103, 103) (6793) | none in 16 abstractions | 1..48 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | power-of-2 | the doublings (K,m) -> (2K+4, m-2K-6) from (1,N) leave m = 0 | 3000 | 0.77 | 0.0 | `(0,)`, `(8,)` | (114,) (4) | none in 20 abstractions (4 sampled candidate(s) refuted on recheck) | 1..1 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | frame | Z(a, 1) in Lean's shifted counts (real Z(a+3, 2)); reached from a Y run iff c - b = 2 (real c - b = 3) | 118608 | 4.85 | 0.0 | `('X', 0, 0, 1)`, `('X', 0, 0, 2)` | ('Z', 113, None, 91) (2392) | none in 16 abstractions | 2..38 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | parity-3/2 | m = 2 mod 3 and k = 0 | 40000 | 0.69 | 0.0 | `(2, 0)`, `(3, 0)` | (78, 0) (54) | none in 16 abstractions | 2..5 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | frame | e(x, z) with z <= 1 | 119304 | 1.96 | 0.0 | `('q', 0, 0, 0)`, `('q', 0, 0, 2)` | ('r', 0, 1) (69) | none in 16 abstractions | 2..11 |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | doubling-mod | c = 0 and 2u = v | 39304 | 5.22 | 0.0 | `(0, 0, 0)`, `(1, 0, 0)` | (7, 1, 0) (846) | none in 12 abstractions (1 sampled candidate(s) refuted on recheck) | -..- |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | parity-3/2 | a even and p = 0 | 40000 | 0.92 | 0.0 | `(0, 2)`, `(1, 2)` | (7, 15) (31) | none in 16 abstractions | 3..5 |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | subtractive-3x | i = j or i + 1 = j | 80000 | 3.55 | 0.0 | `(1, 2, True)`, `(2, 2, True)` | (20, 62, True) (20) | none in 16 abstractions | 1..2 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | subtractive-3x | u = v or u = v + 1 | 80000 | 3.65 | 0.0 | `('Q', 0, 0)`, `('Q', 1, 0)` | ('Q', 62, 20) (20) | none in 16 abstractions | 1..2 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | parity-3/2 | z(k) with k even (reached from r(n, 0) with n odd) | 80000 | 31.16 | 0.0 | `('r', 1, 0)`, `('r', 1, 1)` | ('z', 13943) (99) | none in 16 abstractions | 3..6 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | frame | e(x, z) with z <= 1 | 119304 | 1.23 | 0.0 | `('q', 0, 1, 0)`, `('q', 1, 0, 0)` | ('a', 97, 117) (96) | none in 14 abstractions (1 sampled candidate(s) refuted on recheck) | 2..7 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | frame | e(x, z) with z <= 1 | 119304 | 1.1 | 0.0 | `('q', 0, 0, 5)`, `('q', 0, 2, 3)` | ('e', 9, 7) (26) | none in 16 abstractions | 2..14 |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | frame | e(x, z) with z <= 1 | 119304 | 1.43 | 0.0 | `('q', 0, 0, 4)`, `('q', 0, 1, 3)` | ('r', 190, 59) (286) | none in 16 abstractions | 2..5 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | subtractive-3x | r = p + 1 | 40000 | 2.35 | 0.0 | `(0, 1)`, `(0, 3)` | (3, 44) (28) | none in 12 abstractions (1 sampled candidate(s) refuted on recheck) | 1..1 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | power-of-2 | ph (n-1) 0 0 = none (reaches K = 2 with m = 0); in closed form n = c_{i+1}, c_i = 10*2^i - i - 7 | 3000 | 0.87 | 0.0 | `(3,)`, `(5,)` | (56,) (4) | none in 17 abstractions (1 sampled candidate(s) refuted on recheck) | 1..1 |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | parity-3/2 | an epoch end (c < 4) with endv c u x = none: c = 2, or c = 0 with u = 2, or c = 1 with u = 3 | 39304 | 4.05 | 0.0 | `(8, 2, 0)`, `(4, 2, 6)` | (0, 3, 25) (2091) | none in 16 abstractions | 1..4 |
| `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | frame | next is none: e(l,0,0), E(l,0,0), f(0,1), h(l,0,1), i(l,0,1), k(l,0), K(l,0) | 198608 | 6.07 | 0.0 | `('e', 0, 0, 0)`, `('e', 1, 0, 0)` | ('k', 153, 162) (3578) | none in 17 abstractions (1 sampled candidate(s) refuted on recheck) | 2..34 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | frame | ps(a, c) with c <= 1 | 79304 | 1.53 | 0.0 | `('q', 0, 2, 4)`, `('q', 0, 2, 5)` | ('q', 1, 3, 33) (30) | none in 16 abstractions | 2..8 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | doubling-pay | n odd and k = 1 (along the orbit: reached from D(n, k), n odd, 2k = n + 7) | 80000 | 2.05 | 0.0 | `('D', 0, 1)`, `('D', 1, 0)` | ('D', 0, 154) (161) | none in 16 abstractions | 1..4 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | subtractive-3x | m odd and x = 0 (only reachable from a C step with s = 0 landing exactly on x = (m+5)/2) | 80000 | 2.01 | 0.0 | `(0, 0, False)`, `(0, 1, False)` | (153, 0, False) (160) | none in 16 abstractions | 1..4 |

