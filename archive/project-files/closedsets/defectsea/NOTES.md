# Defect-sea pair: round-trip rule on defect strings (4 December 2026, 02:00 UTC)

Machines: `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` (main) and its sibling `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`
(roles of the sweeps exchanged; its clean strings are at left turns).

## Data
- `turns.c`: tape at every turn (2,649 turns up to 3e7 steps). For the main machine the tape at a right turn is pairs
  `10` (sea) and `00` (defect), aligned from the left end (1,323 of 1,325 right turns, all but two early ones).
- No fixed-window rule maps one right-turn defect string to the next (right-aligned windows up to 13 pairs, shifts
  -3..3: best 13% wrong). So the rule has memory: a transducer.

## Leftward sweep = 4-state transducer (from `carry.c`, `carry2.c`, 3e6 steps, 409 trips)
Read right to left over the right-turn pairs (0 = sea `10`, 1 = defect `00`); state at arrival on each pair; output =
the pair at the next left turn (0 = `10`, 1 = `11`, which the rightward sweep then complements into a defect):

| state | reads 0 | reads 1 |
|---|---|---|
| F (sea) | out 0, F | out 1, B |
| B | out 0, E | out 0, E |
| E | out 0, D | **turns back** (see below) |
| D | out 1, B | out 0, F |

Holds on every pair of the 376 trips without a turn-back (268,000 pairs). Starts in F at the right end.

## The turn-back
When E arrives on a defect, the leftward front does not go on to the left end: the head turns right, sweeps back,
and a new leftward pass starts, so the trip's output is overwritten by a second pass (33 of 409 trips; it happened
4 pairs from the left end in most of them, deeper in a few). Next: decode exactly what the turn-back writes and where
the next pass starts, and the left-end and right-end growth rules; then the full macro map is
(defect string) -> (defect string), and the closed-set search runs on it.

## Halting
D1 halts. In the transducer D only ever reads the right cell of a pair, which is 0 in both pair kinds, so a halt can
come only from the irregular places: the turn-back, the left end, the right end. That is what makes a closed set
plausible here: it has to exclude a local pattern at those places only.

## Macro check, first attempt (`rturns.c`, `macro.py`, 3e7 steps)
- Right-end turns include many no-op turns (the head zigzags at the right end; 1,259 consecutive clean strings are
  identical up to a shift). They must be merged before comparing.
- Running the 4-state table from the right end in state F over a whole right-turn string, the stop (E on a defect)
  is usually *deep* in the string (1,375 trips), not only near the left end; this contradicts the 33/409 count from
  the sweep records, so the starting state at the right end (or the phase of the F/B/E/D cycle there) is not always F.
  To fix next: read the state and phase at the first pair of each leftward sweep from `carry2.c`, not assume F.
- The whole content shifts by 3 to 5 pairs per round trip relative to the left end (left growth), so compare strings
  by best shift, as `macro.py` does.

## 4 December, 02:40 UTC: the invariant of the inner tape
- Defects in real right-turn strings: gaps between consecutive defects are multiples of 3 pairs (934,714 of 934,782);
  every exception is within ~25 pairs of the left end or at the right-end counter.
- Random tapes (`rnd.c`): random defects at density 5-50% halt in 237-295 of 300 trials, often mid-tape.
  Defects on one lattice of period 3 (`rnd3.c`, any phase, density 30-60%): 0 halts in 600 trials of 3e6 steps.
- Why, from the transducer table: after a defect is read in F the states run B, E, D, B, E, D, ... one per pair, so
  E sits 2 (mod 3) pairs after the last defect and D 0 (mod 3). On a lattice string, E never meets a defect (so no
  turn-back) and the output defects are again on the lattice (D writes them at 0 mod 3; D on a defect returns to F).
  So "all defects on one lattice mod 3" is closed under the leftward sweep in the bulk.
- Since the sweep reads right to left, the left-end zone never influences the bulk. The zone (off-lattice defects at
  pair positions 3..~25 from the left end, and the turn-backs seen 4 pairs from the left end) is a finite boundary
  system driven by what the sweep brings in. Remaining work: prove the zone stays bounded and halt-free.
- `ectl.py`: CTL search with windows plus distance (mod 6) to the nearest pair of equal cells. Closes for K = 4..24,
  but always admits halts near the left end (the zone is not remembered). With the far-left cells remembered exactly
  (ZL), the Python search does not finish in 1,000 s even for ZL = 12: needs a C version or a macro-level proof.

## 4 December, 03:20 UTC: CTL attempts in C++ (`ectl.cpp`)
- `ectl MACHINE K MOD ZL ZR [P]`: windows of K cells + distance (mod MOD) to the nearest pair of equal cells, plus a
  check of the region beyond the window (phase of runs of equal cells must agree mod MOD, else a "dirty" bit), plus
  optionally the ZL far-left cells and the length mod P. `TRACE=1` prints the abstract path to a halt.
- All variants close but admit halts (K 6-16, ZL 0-8). With ZL = 8, K = 12: 3,983 left states, 193,082
  configurations, 2,444 halting ones. The TRACE path shows the cause: inside the windows, off-lattice patterns such as
  `011011101011` appear (they come from popping cells out of the abstract beyond region), and the leftward sweep run
  over them reaches a halt near the left end. The window itself is not checked for lattice consistency.
- Conclusion so far: a window-plus-feature CTL needs the lattice check inside the window too (the carried word
  `110110` of the sweep legitimately breaks it near the head, so the check must exempt the carried word). The cleaner
  route is a macro proof: (1) the bulk lemma above (lattice strings are mapped to lattice strings by the sweep table),
  proved on the sweep rules already in `lean/Rules.lean`; (2) a finite check of the left-end zone driven by the 4
  possible sweep states on arrival.

## 4 December, 04:10 UTC: exact round-trip map, and why the strict CTL fails
- Round trip (`macro2.py`): take the right-turn defect string (pairs, 1 = `00`). Real trips are those whose last pair
  is a defect (strings ending `...0000`/`...0100` are intermediate right-end zigzags and do not change the string).
  Run the 4-state table from the last pair **starting in state B** (B absorbs that defect), right to left; the new
  string is the output shifted by 2-4 pairs (left growth). Exact on every trip except the turn-backs (E on a defect);
  the turn-backs happen at pair 3 (72 trips), 6, 10, 16, 23 (21 trips): all in the left-end zone.
- Consequence: the lattice phase is reset from the right end every trip (the right-end defect starts the B,E,D cycle),
  and an old-lattice defect at offset 1 (met in B) is erased, at offset 2 (met in E) causes a turn-back. In the bulk
  the old and new lattices agree, which is why the bulk stays on one lattice.
- Strict CTL (`ectl.cpp` with STRICT=1: any needed off-lattice state = failure; left far zone exempt up to 70 cells):
  fails for K up to 24, always when the head reaches the right end and the right-end counter's fresh defect (off the
  old lattice by construction) passes into the left side's checked region. So the lattice check must be relative to
  the *right end*, i.e. the right-end defect's phase must be part of the left automaton's state, read from the far
  right... which a left automaton (read from the far left) cannot see. A CTL that works needs the right-end phase on
  the left side carried as a "guess" in the abstract configuration (left state x right state pairs consistent on it).
- Census of the left-end zone (`zone.py`): with the first 20 or 30 pairs as the zone, new zones still appear late in
  the run (the bulk part inside the zone varies). The zone has to be described by its off-lattice part only.

### Plan from here
1. Left automaton state gets a guessed phase g (mod 6 cells) of the global lattice relative to the far-left end;
   right automaton gets the same phase relative to the far-right end; the abstract configuration keeps only pairs with
   consistent g (length parity mod 6 makes them comparable). The bulk check is then "defect runs at g", exempting the
   near-head window and both end zones.
2. Re-run the strict search; if it closes without halts, emit Lean with `satctl_lean.py`'s format (TM.CTL.not_halts).
- Follow-up: with the far-left 80 cells exempt (they hold the left zone, up to 46 cells), the strict search fails on
  the right side instead (K 24, 28): when the head is at the left end, the left zone lies on the right side of the
  head and is longer than the window. Exempting it needs a region marker ("cells up to here belong to the left zone")
  carried by both automata, not a window. That is the next design step.

## 4 December, 04:50 UTC: zone marker done; the next blocker is cross-side phase
- `ectl.cpp` now has the zone marker (env ZC = zone cells; the right automaton counts how many of its nearest cells
  were pushed while the head was inside the zone, and exempts them). With ZC=50, ZL=60, ZR=16, K=12/20, STRICT=1 the
  search still fails, now for a third reason: the TRACE path (K=20) shows the rightward complement sweep meeting a
  defect run on the right side whose phase is unrelated to the left side's lattice. Each side only checks its own
  lattice; nothing ties the two phases together, so the abstraction pairs a left lattice with a right lattice of
  another phase, and the merge creates an off-lattice run.
- Tried: a cross-side check using the beyond-region distances (env XCHK=1, condition (2K + dL + dR + 3) mod 6 = 0).
  It never fires on this path because the right run is still inside the window (dR undefined there). Using the
  window distance f instead is polluted by the carried word `110110` near the head mid-sweep.
- What would work: a phase tag in both automata that is *inherited* rather than measured near the head: e.g. each
  side records the phase (mod 6, relative to the head) of its nearest run beyond the window, and pushes and pops update
  it by +-1; configurations are kept only when the two tags agree. This is a reworking of the state design, not a
  parameter change.

## 4 December, ~07:00 UTC: two lattices, and a head-outward automaton search (`octl/`)
- At every right turn, all bulk defects start at cells = hi + 1 (mod 6), hi = right end of the tape: the bulk lattice is
  anchored at the right end (checked on the last 30 turns, 600-700 defects each). The lattice moves by one cell (mod 6)
  per round trip in absolute terms, which is why a lattice check relative to the left end failed.
- Off-lattice defects ("X") occur only near the left end (up to pair 41 seen). Gaps between consecutive defects that
  are not multiples of 3 pairs are always >= 7 pairs (never 1, 2, 4, 5, 8). 35 distinct X-signatures in 1,383 D-turns,
  new ones appear in rare bursts.
- Random tests (`rnd4.c`..`rnd7.c`, D-turn shaped tapes, state D at hi-1): left zone on its own lattice + right-anchored
  bulk: 0 halts / 2,400 (any L-phase, zone up to 400 pairs). Up to 3 segments with free phases: 0 / 600; 5 segments:
  2 / 300. Arbitrary phase after long gaps (>= G pairs): 5-8 / 300, so phases across gaps do matter.
- `octl2.cpp` / `octl3.cpp`: closure search with automata read outward from the head (the Lean TM.CTL direction):
  state = exact prefix (K cells) + region; region = lattice segment D(phase, last cell, switches left, events?, tail)
  or an exact far-end tail (ETAIL cells) or blank. Pushes absorb the far prefix cell into the region (look-ahead picks
  the phase); dead states (no path to blank) are pruned; extra edges keep the Lean `okR/okL` condition exact.
  `octl3` adds ZC: the segment next to the tail allows events only within ZC cells of the tail (a bounded left zone).
- Result so far: all variants (K 12-24, ETAIL 16-64, ZC 60-100, SMAX 2) still reach a halt. The traces show the
  leftward sweep meeting abstract left-zone content next to the far-end tail (the turn-back machinery is sensitive to
  the zone's exact content and its phase relative to the sweep), so the zone needs a sharper description.

## 4 December, ~09:30 UTC: the left zone keeps growing; compact closed languages fail, brute force does not close
- `zonemax.c` (deepest off-lattice defect at each D-turn): 41 pairs by turn 32 and still 41 at 2e9 steps (12,166
  turns); 44 and 45 first reached near turn 33,158 (1.5e10 steps); 3e10 steps: 47,133 turns, max 45. Depth histogram
  roughly geometric (3: 11,461; 6: 6,119; 10: 2,940; 12: 1,579; 16: 757; 19: 377; 23: 186; ... 41: 2, 44: 1, 45: 1).
  So the zone depth very likely grows without bound, slowly.
- `zonesig.c` / `zoneseq.c`: zone patterns repeat exactly (e.g. "......X.....X.....X.....X" -> "...1......X....
  ........X" -> "...X..X.........X..X" -> "...X.........X..X........X..X" at turns 644, 2949, 3236, 7772, 9426), and
  deep zones are followed by a long sea gap before the bulk. Most of the time the zone is just an X at pair 3: the
  lo-boundary layer of the right-anchored bulk.
- `rnd8.c`: zone = defects of any phase with gaps >= 7 pairs (or multiples of 3) within ZP pairs of lo, bulk lattice
  right-anchored: 0 halts / 1,600 for ZP 20-45; ZP 100: 2/400, 200: 9/400, 400: 15/400. A zone language with free
  content therefore has to stay bounded, but the real zone is not bounded.
- `octl5.cpp` adds the gap rule (switch between lattice segments only after >= G cells without events), `octl6.cpp`
  per-side G. Compact settings (K <= 28, ETAIL <= 64) still halt or overflow. Brute force K = 60, ETAIL = 100:
  57 million configurations and no halt, but 44 million left states and still growing (exact far-left tails keep
  appearing), so it does not close in 15 GB, and a set of that size could not be checked in Lean anyway.
- Conclusion: a closed tape language for this machine needs a regular description of the zone's own dynamics (it acts
  like a slowly growing secondary counter at the left end), which I have not found. Parked here.

## 4 December, ~13:00 UTC: digging into the zone (user chose to continue)
- Left-end rule (from `zdump.c` data, every trip without a turn-back, 1,267 trips): run the 4-state table from the
  right (start B on the last pair) down to pair 0; the final state decides the new left end: B -> new string is
  "000" + output, F -> "0001" + output, E -> "00" + output (shift 3, 4, 2 pairs). D never arrives at pair 0.
- Turn-backs (E meets a defect) in ~7% of trips, only at pairs 3, 6, 10, 12, 16, 19, 23, 24. A turn-back leaves a
  one-cell shift ("11" junction, e.g. 1010100010 11 0101000101...) that the next trip removes; at right turns these
  junctions sit only at cells 4, 10, 18, 30, 44 from the left end (198 occurrences).
- Phase changes along the D-turn string (`segmax.c`): never more than 4 (including the fresh right-end defect) in
  3e10 steps; histogram 0:3, 1:20,340, 2:19,308, 3:4,113, 4:194.
- Random tapes with up to 3 extra phase changes AND the observed gap rule at each change (gap = 1 mod 3 >= 7 pairs, or
  2 mod 3 >= 11 pairs; `rnd11.c`): 0 halts / 1,600 runs of 3e6 steps; up to 6 changes: 1/800. Both halting examples
  found without the gap rule break it (gaps 5 and 8). From random starts the gap rule is not exactly inductive (gap 4
  at pairs 3-7 appears), so it is a property of the real orbit near the left end.
- Distinct left-end words over 3e8 steps (`tails.c`): 15 of 16 cells, 29 of 24 cells, 83 of 40 cells.
- `octl8.cpp` .. `octl10.cpp`: segments with defects as whole pairs (runs of three), exact switch counts (total <= 4),
  gap counters (switch only after >= TG cells without events), one optional one-cell-shift junction (`FMAX`, `NOFL`
  forbids it on the left side). Spurious halts remain: the leftward sweep walks into abstract zone content next to the
  exact left end. ETAIL 32 K 24: 1.2M configurations then a halt; ETAIL 48 K 24: running.

## 4 December, later: octl10 ETAIL 48 and a slot view of the zone
- `octl10` (copied to `octl/`), `SD=10 TG=2 NOFL=1 STOT=4 ETAIL=48 K=24`: 10.2M configurations in 28 min, no halt,
  not closed (L 214,616 / R 49,592 states; L growth slowing: +47k, +49k, +23k per 2M iterations). ETAIL 64 / TG 6
  stopped on a left-side absorb failure (`101000101000...|D(4,...)`), not a halt.
- Continued as longrun job `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD-octl10-e48` (one-shot, up to 80M configs, one
  110-minute chunk; a second chunk would restart from scratch, so do not relaunch it).
- Slot view (`/tmp/z/seq.c`, pairs as `.`=10, `D`=00, `J`=11, `o`=01): at the left end the tape is a period-3 slot
  string `...D..D.....D..` (each slot empty or a defect) anchored at pair 3, i.e. the high-order digits of a counter;
  turn-back trips show the shifted form `..JooDooDoo...`. Distinct 40-cell left words: 83 (last new at 1.3e8 steps);
  60-cell: 264 (last new at 2.9e8). The words are lattice words with a few phase changes, so the left zone is a
  counter's top digits plus phase defects, not a finite boundary system.
- Long run result (08:36-09:45 UTC): 12.2M configurations, L 235,436 / R 52,217 states, no halt, not closed; L still
  grows by ~21k states per 2M iterations, and throughput fell to under 2M iterations per 17 min. Stopped the job.
  The region abstraction with an exact 48-cell left tail does not converge, and even a closure of this size would be far
  beyond a Lean `decide` check. Parked: a certificate needs a counter-style description of the left zone (top digits
  of the slot counter plus phase defects), not a bigger exact tail.

## 4 December, ~10:30 UTC: zone as a second counter (thread "Decode the defect-sea left zone"; files in `zone-counter/`)
- **Bulk in closed form.** Index pairs from the right end (index 0 = the right-end defect). Bulk slots are the pairs at
  index 3k+2 (labels: on-lattice `D`; off-lattice `a` = index 0 mod 3, read in E; `b` = 1 mod 3, read in B). With slot
  digits s_k and V(z) = z^-1 + sum s_k z^k over GF(2), one leftward sweep is exactly V -> V/(1+z) (the 4-state table
  gives y_k = 1 + s_0 + ... + s_k). So the bulk is a Pascal triangle mod 2: V_t = V_0 (1+z)^-t, plus top digits
  injected by the left end. Right-index coordinates never move (growth is only on the left: prefix 000 / 0001 / 00 for
  final state B / F / E, and the last output bit is set back to 1). Checked on every non-turn-back trip to 3e8 steps.
- **The zone is a stack of phase domains.** A domain is born at the left end when the sweep arrives in copy mode (F)
  and the length is off by 1 or 2 mod 3, so the `0001` prefix puts a defect off-lattice. While the sweep keeps reaching
  it in F mode the domain evolves as its own Pascal counter anchored at its first defect (that defect plays the z^-1
  role). A sweep arriving in cycle mode of another phase wipes it: `b` defects are erased, and at `a` defects the head
  makes a 2-cell wiggle and goes on (the "turn-back" in the 4-state table is not a reversal there). Real reversals
  (odd-length D-turns, the `1oo` junction) happen only near the left end. The bulk reaches the zone only through one
  bit per trip: copy mode or cycle mode on arrival, which is the parity of the bulk's slot digits, i.e. the next top
  digit of V.
- **Exact-zone explorer** (`zx2.py`: exact cells from the left end to the last irregular cell + 6, the bulk replaced by a
  generated lattice that delivers either bit). It reproduces all 1,204 real steps to 2e7. With the bit free, BFS over
  60,000 states finds **one** halt; the shortest path is 328 trips and needs the copy bit on ~320 trips in a row
  (a foreign domain kept alive until the zone is 1,800 cells long), then two junctions, then a cycle-mode wipe
  (`halting_path.txt`). Real runs keep domains alive only ~15 trips (zone depth <= 45 pairs at 3e10 steps).
- **Window + phase-stack abstraction** (`zx5.py`: fixed exact window of L cells, deeper domains kept only as their
  phases, the bit at every wall free). Faithful on all 1,175 real steps, but reaches halts within ~25 trips for
  L = 40, 60, 90: the window holds two junctions (`101011010100...0101101010...`) and a cycle of the bulk phase wipes
  a `b` domain behind it. Checked concretely (`real5.py` logic): that window plus any `b` defect plus a cycle-mode
  bulk halts at cell 4. The real run reached exactly this double-junction window once (2.95e8 steps) but with no `b`
  domain behind it. So freeing the wall bits is too coarse: a domain's exit bit is fixed by its own Pascal content.
- **Perturbation test** (`pert.c`): the real tape at 3e8 steps with one bulk slot flipped (201 positions, index 2..602),
  1e9 steps each (about 3,000 trips each): 0 halts.
- **What this means for a proof.** A closed set that treats the bulk bit as free cannot exist (it reaches a halt).
  A proof has to use which bit sequences the bulk can deliver: parities of partial row sums of Pascal mod 2 (by Lucas,
  2-automatic in the trip number and length), perturbed by the injected top digits. The halt needs ~320 copy bits in a
  row; long runs of one bit are what Sierpinski holes produce, so the question is whether holes that long arise once
  the injected digits are included. Halt-hunt angle: the danger state is a double junction followed by a cycle wipe of
  a foreign domain.

## 4 December, ~19:40 UTC: the halt needs 303 copy bits in a row (zone-counter/zxr.py, realize.py)
- `zxr.py R`: the exact-zone explorer (`zx2.py`) with the bulk's input bit free except that at most R copy bits (sweep
  arrives in F mode) may come in a row. Start: the real configuration at D-turn 200. Results: R = 5, 10, 20, 40, 80,
  160, 300, 301, 302: the reachable set is finite and halt-free (302: 115,252 states, zone up to 3,482 cells).
  R = 303, 305, 306, 307: a halt is reachable. So from D-turn 200 on, **the machine halts only if the bulk delivers
  303 or more copy bits in a row**, and for R <= 302 the reachable zone set is an explicit finite invariant. (Proof
  obligations still open: the bulk lemma, V -> V/(1+z) with the arrival bit as the only coupling, which the explorer
  assumes and which matched every real step checked.)
- `realize.py`: solves the GF(2) system (328 parity constraints, rank 328) for a bulk that delivers the free-bit halting
  sequence (runs 2, 14, 307) and writes `witness.txt`: the real D-turn-200 zone followed by a clean lattice bulk of
  3,603 pairs. Running the real machine on it (`pert` with no flip) halts after 327 D-turns, 16,660,229 steps. So the
  free-bit halt is real, and no argument that treats the bulk as an arbitrary lattice can prove non-halting.
- Real run to 3e10 steps (`anc.c`, `life.py`): 27,089 off-phase domains; P(lifetime >= a) falls by about 2.1x per
  trip (>= 8: 6.8e-3, >= 12: 3.3e-4); the longest lived 17 trips (born at D-turn 33,142). Long lives are not clustered
  at powers of 2 (top births: 33142, 19, 9417, 37870, 39798, ...).
- Heuristic: if copy bits behave like coin flips (which the lifetime tail matches), a run of 303 has probability about
  2^-303 per chance, so the expected halt is near 2^300 D-turns, about 10^90 D-turns or 10^200 steps (steps ~ 13.5 *
  turns^2 measured). Under that model the machine halts with probability 1, but far beyond any simulation. Deciding it
  needs a statement about runs in the parity sequence of the Pascal bulk with the zone's injected digits, which looks
  Collatz-like. Note: the run condition is on a fixed slot (a surviving domain's wall stays at a fixed right-index),
  so it asks for 303 consecutive zeros in one column of the Pascal-mod-2 evolution started from the current bulk.

## 4 December, 19:00-19:40 UTC: the round trip as a counter (`macro/`), parity, adversarial-bulk tests
- `macro/rt.c` records the tape each time the head turns left at the right end in state D ("D-records"). `mac.py`:
  for even-length records the next record is exactly PRE[final] + T(s) with the last output pair forced to `00`
  (1,285 of 1,382 trips; T = the 4-state table run from the right starting in B, PRE = B:`101010`, F:`10101000`,
  E:`1010`). The other 97 are turn-backs (E meets `00` at pairs 3, 6, 10, 16, 23); they pass through odd-length
  records with a one-cell junction (`odd3.py`: arriving at the junction in B = continue in B with the previous output
  pair flipped, 47 cases; in F at pair 1 = continue in F with an extra `1010`, 37 cases; deeper junctions resolve with
  no left growth and do not fit a one-line rule).
- On a phase-2 lattice the table is, slot by slot from the right: D-mode outputs NOT b and switches to F-mode on a 1,
  F-mode copies b and switches back on a 1. So y_i = NOT(XOR of x_j for j <= i): an inverse Gray code from the low end.
  The mode reaching the left end is the parity of the defect count: in every trip parity 0 ends in F or E, parity 1
  in B or E. Right ends of D-records take only 8 patterns in their last 15 pairs (the low digits of the counter).
- `octl11.cpp` = octl10 plus a parity bit per lattice region (parity of defect pairs still to be read; must be 0 at a
  segment end). ETAIL 48: 8.1M configurations, L 204,229 / R 44,162 states, no halt, not closed: no better than octl10.
- `macro/zb3.c`: closure over abstract D-records = exact first E pairs + n mod 3 + up to KS phase segments (phase,
  gap before), with random segment contents, random bulk and one of the 8 real right-end patterns; each sample is run
  on the real machine for one trip. Result: real halts are reachable in this abstraction for every E in 12..30 and
  KS 2..4 (e.g. E 20, KS 3: 8,472 abstract states, 718 halting samples), plus many overflows. Without the right-end
  patterns, junction-free even records drift into ever more segments. So "zone + independent bulk" is not a safe
  invariant: halt-freeness depends on how the bulk's counter value and the zone are correlated, which is exactly what
  a finite-state description cannot carry unless the correlation itself is regular.

## 4 December, ~20:10 UTC: the sibling has the same threshold
- `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`, mirrored (L <-> R) to `1LB1LD_1RC0RC_0LD0RB_1LF0RE_0LD---_0LA1LC`, has its
  anchored end on the right like the main machine (sea `10`, defect `00`; D-turns counted only when the last pair is
  `00`, since each round has two D-state turns). The pair-level map is exactly the main machine's: 4-state table from
  the right starting in B, prefixes 000 / 0001 / 00 for B / F / E (4,407 strings to 3e8 steps; the only misses are the
  turn-back trips, as for the main machine).
- `zx2s.py` / `zxrs.py` (machine and raw file from env `TM`, `RAW`): the explorer matches all 1,208 real steps to 2e7.
  Threshold runs from its D-turn 200: R = 20: 574 states, R = 160: 34,869, R = 302: 115,252, all closed and halt-free;
  R = 303: halt reachable. Identical counts to the main machine at every R tried (the tapes themselves differ), so the
  same conclusion holds: it halts only if the bulk gives 303 copy bits in a row.

## 5 December 2026: lead 22, is the end zone affine over GF(2)? No (`linearity/`)
- Superposition test on the real machines (`linearity.py superpose`): flip two on-lattice bulk slots d1, d2 of a real
  D-turn record, run x, x+d1, x+d2, x+d1+d2, XOR the pair vectors. Main: 36 trials, bulk XOR 0 in all, zone XOR
  nonzero in all 36 (median trip 2), 35 visible in clean lattice slots. Sibling (mirror, only00): 15 trials, 14 nonzero.
- Higher differences after 30 trips: order 2..5 nonzero in 18/18, 18/18, 13/18, 13/18: not low degree either.
- Smallest example (D-turn 200, flips 44, 71): final states trip 0 B,F,F,B (affine), trip 1 B,B,E,F (not). Cause: the
  top's phase (length mod 3, set by the previous growth 3/4/2 pairs) combines with the received bit.
- So the copy-bit stream is not a linear recurrence; polynomial powering is out. Written up in both machine READMEs.
