# F11 decode queue: first decodes (14 December 2026)

One machine (or table) from each of groups A, C and E of `GROUPS.md`. Everything here is read off runs. It is
observation, not proof, unless it says Lean.

## Group A: the `01`-sea defect gases (three machines)

Tool: `tools/defectgas/` from the G10 work, unchanged (`ptable.py`, `allhalt.py`, `census.py` with `clhit`). Censuses
to 10^9 steps are in `census/`.

**`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`.** The rightward head travels through the `10` background with the
4-step rhythm A0 B1 F0 C1. Every wall it reaches is `11…` or `00…`. A wall starting with `11` (`11`, `1100`,
`110100`, `1101000`, `110100100`, `1100100`) halts if the head arrives in phase F (F0 1RC, C1 0RA, then A reads 1),
and reflects harmlessly in phase A. In 10^9 steps the run meets these walls from the left **173,968 times, always in
phase A, never in F**. So the halting question is a single phase question: is the rightward head ever one phase off
at an `11` wall? A position-mod-4 lock is **not** the reason: over 10^8 steps A0 and F0 occur equally at both even
residues mod 4 (`tools/phase.c`), so the phase is set locally, by the reflection that starts each rightward run.
Next step: tabulate, for each reflection that starts a rightward run, the distance to the next `11` wall mod 4.

**`1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`.** The only halting walls (`allhalt.py`, length ≤ 6) are met from the
left: in phase F by `111…`, `1100 00`, `1100 11`, `1110…`, and in phase B by `0011…`, `00111`, `0000 11`.
The run's rightward walls in 10^9 steps are only `00`, `0000`, `000`, `00000`, `0000000`, `0000100`, `00100`
(phase B) and `11`, `0000`, `00`, `1100`, `11010000` (phase F). None of these halts in its phase, and the run never
makes a `111` or a `0011` wall. Closest call: `R F 1100` (95 times) passes, while `110000` or `110011` in phase F
would halt. The gas is very dilute: 3 kinds of collision make 99% of all meetings.

**`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`** (one transition from G10's `…_0RD1LB`). The only halting walls up to
length 6 are leftward ones in phase C: `1100`, `11100`, `001100`, `111100`. The run's leftward walls in phase C are
`1110100` (97,011), `00` (37,762), `000100100` (3,605) and `00100` (3,522), and none of them halts. This is a much
richer gas than the other two: 493 kinds of collision in 10^9 steps.

**What group A needs.** A closed list of the walls each machine can make, the defect-gas program of the G10 thread
("Write the defect-gas merging-pair table"). The census says the list is short for the second machine. That one is
the best candidate for a closed-set proof.

## Group C: the T27 table (`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` and its two relatives)

Tools: `tools/rounds.c` (one line per return of the head to the left end: step, steps in the round, left end,
furthest cell reached, right end), `tools/snapat.c` + `tools/comp.py` (the tape at given steps, written as runs of
periodic words).

**The head does not sweep the whole tape.** In 10^9 steps it returns to the left end 10,308 times but reaches the right
end only 370 times. A *round* is a trip from the left end to a turning wall and back.

**The tape is a list of domains.** At a left turn the background is the 8-cell word `11010011` and its rotations
(`11110100`, `10100111`, `01001111`, `11101001`). Long domains of it are separated by short walls (10 to 30 cells),
and among them sit **absorbers**: blocks `1^k` with k in the hundreds or thousands. Example (step 300,085,859, left end
at cell -16,329, right end at 850):

    110100 (11010011)^864 1111…111 (11110100)^103 …walls… (11110100)^784 111111010010100 1^2520 0101001 (11110100)^50 … (11110100)^18 …

**The round law, in a steady phase.** One round later (step 300,191,346): the left domain has **one more word**
(864 → 865), the domain left of the absorber has **one word fewer** (784 → 783), the absorber is **3 cells longer**
(2520 → 2523), and the tape is 3 cells longer on the left. The rest is unchanged. Every round costs the same number of
steps (105,487 here). The head bounces between the left end and the absorber, so the absorber eats its left
neighbour at one word per round. The left domain grows by exactly one word per round across the whole phase
(864 at 3.0009e8, 1,338 at 3.5009e8, 1,650 at 3.8300e8: 474 and 312 rounds).

**Phases.** A steady phase lasts as long as the eaten domain does. Here it started at 2.117e8 and ran 1,622 rounds,
until the `(11110100)^m` domain ran out at 3.83e8. Then the turning wall moves to a new place and a new phase starts.
In 10^9 steps there are 30 phases of at least 20 equal rounds; the longest is 1,923 rounds of 119,971 steps. The
other two starts of the table behave the same way (counting rounds at the growing end, which is the right end for
the mirror start): 10,150 and 9,956 rounds in 10^9 steps, with the longest equal phases 1,514 and 1,864 rounds. Between
phases the head goes to the right end, and only then does the right end grow (by a few cells). At the transitions the
walls near the turning point are rewritten. New absorbers and short `(10)^k` stretches appear, for example
`1^12 0100 1^304 01001` and `1^14 (01)^151 00` at 4.12e8 to 4.18e8.

**What this means.** The domain lengths are registers. A phase moves one register into two others (left domain +1,
absorber +3 cells, eaten domain −1 per round). So the machine is a register machine whose instructions are the wall
rewrites at phase transitions. A halt (`1 A>1`, entered only as D with `1 1 [0]`) cannot happen inside a domain
(README), so it can only happen at a transition. **Next step:** log every transition (the walls within about 40
cells of the turning point, before and after, with the register values) and look for a finite list of transition
kinds. If the list is finite, the run becomes a map on register vectors, and the machine moves to route `map`.

## Group E: the T54 table (`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` and relatives)

The bulk is already decoded and proved (README, 5 December 2026: the nested-carry sweep map `W`, `lean/Sweep.lean`
in three folders). What was open is the **left end**. New this round (`e/base.py`, `e/bsim.py`, on
`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`, the T115 member, which shares the map):

**The left end is always one block `1^(3e)` with e odd.** In 10^7 steps the recursion reaches the left end 7,596
times. Every time, the leftmost block is `1^(3e)` for e in {1, 3, 5, 7, 9, 11}. At most one list element lies between
it and the failing call. So a **base call** is a triple (e, m, j): leftmost block e, at most one element m, tail j.

**Base calls with m = 0 are the bulk rule.** (e, [0], j) returns `1^(3e+6) (1^2 0)^j` aligned (3 cells), i.e. the bulk rule
`W(Q + [x, 0], j) = Q + [x+2] + [0]^j` with the leftmost block as x (e → e+2). All e and j checked to 11 and 9.

**(1, [], j) is a clean base rule.** It returns e' = 1 and the list `[0]^(j+2)`, aligned. The tape grows by 3 cells on
the left. That is 2,117 + 115 + 102 + 46 of the events in the first 10^7 steps.

**The other base calls shift the alignment, by an amount that depends only on (e, m), never on j.** A round trip
normally ends 3 cells right of where it started. In the base calls it ends 3 + δ cells right, and δ is:

| m \ e | 1 | 3 | 5 | 7 | 9 | 11 |
|---|---|---|---|---|---|---|
| none | 0 | 1 | 2 | 2 | 2 | 2 |
| 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 2 | 0 | 1 | 1 | 0 | 1 |
| 2 | 1 | 1 | 1 | 1 | 1 | 1 |
| 3 | 1 | 2 | 1 | 1 | 1 | 1 |
| 4 | 0 | 1 | 2 | 1 | 1 | 1 |
| 5 | 2 | 1 | 1 | 1 | 1 | 1 |
| 6 | 2 | 1 | 1 | 1 | 1 | 1 |

(synthetic round trips from `1^(3e) 0 [1^(3m+2) 0] 1^(3j+1) 000…`, j = 0..9: the same δ for every j). In the real run's
first 10^7 steps: 4,784 base calls with δ = 0, 2,548 with δ = 1, 264 with δ = 2.

**Why that is the whole remaining problem.** When δ ≠ 0, the pending frame on the right has its gap `0^(3m+2)`
shortened by δ. Its refills then start from tails of length ≢ 1 (mod 3), and blocks of length ≢ 2 (mod 3) appear
in the list (a snapshot at 10^9 steps has 1,784 blocks ≡ 1 mod 3 among 9,838). The bulk map does not cover those, and
the run must re-align them before they reach the bulk again. **Next step:** extend `W` to a tail of any length and
blocks of any residue. A synthetic test (`e/gsim.py`) shows such round trips also end 3, 4 or 5 cells further
right, so the extension is a map on (list, alignment). Then the whole run is one exact map, and the left-end rules
can be proved in Lean like `lean/Sweep.lean`.

## Files

- `GROUPS.md`: the six groups.
- `sigs.txt`, `feats.txt`: detector output for the 30 machines.
- `census/`: defect-gas censuses (10^9 steps) for the three group-A machines.
- `tools/`: `sim.c`, `turns.c` (turn snapshots: side, step, state, head offset, left-end cell, tape), `sea.py`,
  `strip.py`, `seasig.py`, `feat.py` (the sea detector), `rounds.c`, `snapat.c`, `comp.py`, `phase.c`, `clus.py`,
  `e/` (the group-E base-call scripts, which need `sweepmap.py` from
  `holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/py/`).

## Follow-up, same day

**Group A, `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`.** Halting reduces to one event, which never happens in 10^10 steps.
The closed-set searches fail. Details are in the machine README (patch `10753-bump-1214`) and scripts in `a2-stack/`.

**Group C, the T27 phase transitions (no finite list yet).** `tools/rdump.c` dumps the tape at every return to the left
end (6,280 returns in 4·10^8 steps). `tools/ttok.py` tokenizes it into domains `D_n` (rotations of `11010011`),
absorbers `1^k` (k ≥ 9), `(10)^k` stretches and literal walls. Between consecutive returns the token *shape* (domain
counts and absorber lengths ignored) is unchanged 4,802 times and changes 1,477 times. `tools/tdiff.py` finds 926
distinct local changes. Most are multi-round rewrites near the right end and at the turning wall that pass through
intermediate shapes, so at this granularity there is no small list of transition kinds. The next attempt should
describe each wall by its effect over a whole phase (from one steady phase to the next), not round by round.

**Group E, the left end (no small catalog yet).** In the exact sweep-map run of `…_0RB0LD_---0LC` the plain
(non-jumped) stretches are short: 15,485 stretches in 3·10^7 steps, 1.17·10^6 plain steps, the longest 3,807 steps,
almost all under 512 (`tools/e/plain.py`). But they are varied. In 10^7 steps there are 1,198 distinct changed cores
(the cells a stretch changes, as run lengths). With run lengths ≥ 9 reduced mod 3 there are still 1,032, and 430 are
needed to cover 90% (`tools/e/segcat.py`). So the left end is not a handful of base rules. It needs the recursion itself
extended (W on a list whose leftmost block is `1^(3e)` and on misaligned frames), not a table of segments.
