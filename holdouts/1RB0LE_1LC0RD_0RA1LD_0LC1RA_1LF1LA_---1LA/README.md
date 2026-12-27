# 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA

bbchallenge id 30875. Group G01. **4/3 counter with a tail list of runs** (same family as 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---): the complete round map is known, exact and proved in Lean; it does not halt in the first 2^(10^8,384,490) steps, and a
round can only halt if its tail is about as long as its main run. Open; probviously non-halting, no halting round known.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1LC | 0RD |
| C | 0RA | 1LD |
| D | 0LC | 1RA |
| E | 1LF | 1LA |
| F | --- | 1LA |

## What it does

Sample the run when the head is in state E at the **left** end reading 1. The tape is then

    EL(m, T) = 0^inf E> 1 00 1^m T 0^inf          T = 0 1^(a1) 0 1^(a2) … (a list of runs; [] = empty)

From blank tape: EL(11, [2]) at step 213, EL(21, [2]), EL(25, [7, 2]), EL(43, [2]), EL(62, []), …  One round
sweeps the run, rewrites it as about 4m/3 ones, rewrites the list, and comes back. Once m is large compared with
the list, a round depends on m only through r = m mod 3:

    m′ = (4m + c(r, T)) / 3,      T′ = τ(r, T),      steps = a quadratic polynomial in (m − r)/3

| T | r = 0 | r = 1 | r = 2 |
|---|---|---|---|
| [] | [2] | [] | [2] |
| [2] | [7, 2] | [] | [2] |
| [7, 2] | [2] | [2] | [17, 2] |
| [17, 2] | [17, 7, 2] | [2] | [7, 2] |
| [39, 2] | [54] | [2] | [] |

The first run a of the list is a second counter: while r ≠ 1 it grows by about 4/3 (with a short `2` or `7, 2`
behind it), and for r = 1 it is swallowed by m (m′ = (4m + 3a + 8)/3, T′ = the rest). In 100,000 rounds from blank
tape only 44 (r, T) pairs occur, the list is back to [2] in 47,685 rounds, and it is never longer than 249 cells.

The earlier "D-events `0 (101)^n W D>`" of the first analysis are moments inside these rounds.

**Halting.** A halt (F reading 1) can only happen while a list is rewritten. No such round is known: all rounds of
the run, every list reachable within 400 cells with any residues (20 lists), and 4,485 synthetic rounds (first run
a < 300 followed by [], [2], [7, 2], [17, 2] or [17, 7, 2], all residues) return to the EL form.

**Heuristic.** m grows by 4/3 per round forever and the list resets every few rounds; probviously non-halting, and no
way to halt is known.

## What is proved

| level | result | where |
|---|---|---|
| kernel | halting configurations; no halt in 10⁴ steps (10⁷ by native_decide) | `lean/Blank.lean` |
| trusted | no halt in 10⁹ steps | `holdouts/triage.json` |
| kernel | the round map, for every m and every tail, and the exact halting condition | `lean/RoundMap.lean` |
| kernel | a round halts only after its whole main run is used up, whatever the tail | `lean/BlocksLast.lean` |
| kernel | a round halts only if m < \|T\| + 68; the quotient m / (\|T\| + 68) drops by at most 1 per round | `lean/TailBound.lean` |
| kernel | no halt in 2^(10^30) steps | `lean/TailBound.lean` |
| native | no halt in 2^(10^8,384,490) steps (2^26 rounds of the proved map, then the bound) | `lean/RoundLong.lean` |
| trusted | the round map = every EL event of the direct run up to 5·10⁹ steps (30 events) | `py/roundmap.py check 5e9` |
| trusted | a round depends on m only mod 3 (five representatives, m large compared with T) | `py/roundmap.py` |
| trusted | 100,000 rounds without a halt (last past 10^24990 steps) | `py/roundmap.py iterate 100000` (25 s) |
| heuristic | no halting round among all lists reachable within 400 cells and 4,485 synthetic rounds | `py/roundmap.py bfs 3000 400` |
| open | halting | |

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/lean/check.sh
cd holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/py
python3 roundmap.py check 5e9      # 20 s
python3 roundmap.py iterate 100000 # 25 s
python3 roundmap.py show 40        # the events with their lists
```

The engine (`RoundMap`, its C helper `c/evrun.c`) lives in `../1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/rounds.py`.

## Further work

- Write τ and c in closed form for lists [a] + suffix (a in residue classes mod 3 or 9) and prove that no round halts;
  that would decide the machine. The round rules with symbolic m are in Lean now (last section).

## Third pass: the halting condition, and why no regular invariant exists

**The first run of the list drains the main run.** With T = [a, …] (`py/drain.py`, direct simulation):

- r = m mod 3 = 1: a is swallowed, m′ = (4m + 3a + 8)/3, and the list loses its first run. No halt, for any a.
- r = 0 or 2: for a in three residues of twelve a is swallowed as well; otherwise a survives with a′ = 4a/3 + O(1)
  and **m′ = (4m − a)/3 + O(1)**: the main run pays for the growth of a. With x = a/m this is 1/x′ = 1/x − 1/4.
- **EL(m, [a, …]) halts** (before the next EL event) when m ≢ 1 (mod 3) and a ≥ 4m + 14 (m ≡ 0) or a ≥ 4m
  (m ≡ 2), up to 12 less when more runs follow; beyond the threshold all a but about 5% (some just above it) halt.
  Checked for every m < 30, a < 200 and the suffixes [], [2], [7, 2] (`py/drain.py halt 30 200`).

So the machine halts exactly if a first run survives long enough to reach four times the main run. A first run is
born small (2, 7, 17, … in the run) and survives a round with probability about 1/2 (r ≠ 1, and a outside the
three swallowed residues); to reach 4m it must survive about 4m/a₀ rounds in a row. At round 40 of the run m is
2.3·10⁶ and grows by 4/3 per round, so the chance of that streak is below 2^(−100,000) and falls doubly
exponentially: **probviously non-halting**. In 100,000 rounds the longest list is 249 cells.

**No closed regular language can prove it.** The first run is unbounded along the run (heuristically: streaks of
every length occur). A regular set containing `E> 1 00 1^m 0 1^a …` for unboundedly many a contains, by pumping,
`1^m 0 1^(a + kp)` for all k with m fixed, hence configurations with a ≥ 4m + 14 in every residue class, and those
halt. So any regular invariant of the whole run that excludes a halt would have to prove that the first run stays
bounded, which is false if the residues m mod 3 behave randomly. This is why the search for a tail language fails,
and it is checked by experiment: `py/pdsx.py` (the pushdown reduction with any DFA, with an export to `TM.CTL`)
reaches a halt with every DFA tried — all DFAs with at most 6 states on either side (`bb6-1RB0LF_1RC0LB/c/pds.c`),
windows of up to 4 cells with counters modulo 3, and DFAs learned from the left words of the run (up to 16,638
states). The community tracker calls the machine a "lottery" ("a 4/3 Bell where a second counter drains the main
one"), which is this mechanism. A proof would need a number-theoretic bound on the streaks of m mod 3 ≠ 1 under
m → (4m + c)/3, a Collatz-like statement.

The sibling 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA--- is not touched here (a busycoq PR was open on it).

The macro simulator `c/msim.c` (a copy of the one in holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, in
`../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/c/`; blocks of 6 cells; checked against the direct simulator at 10⁹ steps by `check_msim.py check`) runs
10¹⁸ steps from blank tape without a halt: `python3 ../1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA/py/check_msim.py run 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA 1e18` (2 to 5 minutes).

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state D reading 1 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m mod 3) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (31 events) the class map predicts the next event in all 22 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA L D 1 check 3e9`
- **376,892 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 7,961 of the run (A = `110`, U = `1`, m = 117, B = `011`): 376,892 rounds without meeting a halting class; m then has 156,432 bits (about 10^94,180 steps of the machine). 23 distinct contexts occur, the longest of 790 cells. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA L D 1 orbit 376892`

## Pages

- [`pages/holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/explainer.html`](../../pages/holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/explainer.html)
- [`pages/holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/proof-status.html`](../../pages/holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/proof-status.html)

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).

## A halt needs the regular stretch to run out (25 December 2026)

`lean/Shield.lean` and `lean/ShieldProof.lean` (`native_decide`), found by the screen in [WALL_SCREEN.md](../WALL_SCREEN.md): `halts_needs_short_end`. If the
machine halts from blank tape, then at some step from 20,000 on

- the head is at most 25 cells from the blank tape on the left;
- none of the listed regular stretches of 24 cells (period 3) lies between;
- the situation is none of 588 listed turns. In each of these, 19 cells of period 3 lie on the right of the head, at most 20 cells away.

The proof is a closed set of 4,996 situations, 281 of them exits. It is written by

    python3 tools/py/shield_exit.py 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA L 3 4 4 24 16 40 2e4 2e5 holdouts/1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/lean

A separate direct count (`c/shield_count.cpp` in the folder of `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`) finds 4,709,544 situations near that end without
a block from step 2·10^4 to 1.5·10^10, all of them listed turns. So the run has not come to an exit. The machine stays open.
The round map above says more about this machine than the theorem does, but the map is not proved in Lean and the theorem is.

## The round map in Lean, and what a halt costs (27 December 2026)

`lean/RoundMap.lean` (kernel). The way out of a round turns the main run `1^m` into k = ⌊m/3⌋ blocks `011`, with `0101` and the
m mod 3 leftover ones in front of the tail. From there the round is a run of the machine on two finite words over a stack of k
blocks (`run`):

- E or F entering the blocks runs through all of them, turns at the left end and comes back as `0 D>` (`bounce`);
- any other state only takes the nearest block off the stack;
- once `A> 1 0` has only blocks on its left, each of them becomes four ones (`drain`), and the next round starts.

This gives a map (m, T) → (m', T') that is a program with no measured table in it. Proved: it is what the machine does, for **every** m and
every finite tail T (`round_spec`; if the blocks run out, the round is finished step by step on the finite tape); the machine halts from
blank tape if and only if the orbit of (11, `011`) halts (`halts_iff`); s rounds see only m mod 3^s as long as the blocks last
(`cores_shift`), so 2^t rounds can be done by halving on the low base-3 digits (`fast_sound`).

`lean/RoundLong.lean` (`native_decide`, `lean/check_long.sh`): 2^26 = 67,108,864 rounds, so **no halt in the first
10^16,768,000 steps** (`no_halt_long`). The best bound before was 1.13·10^113,280 steps, by a program that is not proved.

**No halt in the first 2^(10^253) steps by Lean's kernel alone (27 December 2026).** The kernel runs 2,048 rounds of the map, by halving (`fast`), and then uses the bound of `TailBound.lean`. About 30 seconds, 6 GB. (`long_run`, `lean/LongKernel.lean`)

`lean/BlocksLast.lean` (kernel): **no halt while the blocks last, whatever stands on the right.** The cells between the blocks and the
head fall into 12 classes, and F reading 0 is possible in none of them (`run_ne_halt`). So a round can halt only after all ⌊m/3⌋ blocks have
been taken (`round_halt_short`), and if the machine halts from blank tape, the run comes to such a round (`halts_needs_short`). That is the
"drain" above as a theorem: the earlier search for halting rounds with m large against the tail could not have found one.

How many blocks a tail takes: at most 3 for every tail of up to 14 cells, about a/12 when the tail is one run of a ones, and at most
12 in the first 30,000 rounds, while m then has 12,456 bits (`py/blocks.py`, measured). The next section proves a bound.

## A halt needs a tail as long as the main run (27 December 2026)

`lean/Drain.lean` and `lean/TailBound.lean` (kernel, standard axioms only). Write |T| for the number of cells of the tail.

- **One round** (`round_bound`). If m ≥ |T| + 68, the round does not halt, and 3m′ ≥ 4(m − |T| − 68), 3(|T′| + 68) ≤ 4(|T| + 68).
  So the tail grows by a factor of at most 4/3 in a round, which is the factor of the main run.
- **Where it can halt** (`halts_needs_long_tail`). If the machine halts from blank tape, some round of the run has m < |T| + 68.
- **Many rounds** (`rounds_bound`). The quotient m / (|T| + 68) drops by at most 1 in a round. If it is N + 1, the next N rounds do not
  halt, whatever the residues of m mod 3 are, and m grows by about (4/3)^N in them.

The last point is what makes a single good moment worth so much. After 256 rounds from blank tape m is about 10^33 and the tail is `011`,
so there is **no halt in the first 2^(10^30) steps, checked by Lean's kernel alone** (`no_halt_kernel`). After 2^26 rounds the quotient is above
10^8,384,490, so there is **no halt in the first 2^(10^8,384,490) steps** (`no_halt_double`, `native_decide`, `lean/check_long.sh`: 5 minutes,
1.4 GB). To halt at all, the machine has to keep a tail alive for about as many rounds as the quotient says.

How the proof goes. The middle of a round has two parts. In the *sweep* the head goes once over the tail, takes at most one block,
and stops when A first reads `1 0` (`sweep`; four situations at a new cell). In the *drain* the head goes from one such moment to the next,
and the word L between the blocks and the head changes by a closed form (`event_go`: `ev L = ex (img false L)`). The measure |L| + 2·[L ends
in 11] + (a table entry ≤ 18 for the 7 cells next to the blocks) drops by at least 9 for every block taken and 3 for every bounce (`pays`). The
table comes from `py/drain_measure.py`; the kernel checks it on words of up to 11 cells, and longer words follow by induction. The
rate is the right one: a run of a ones takes about a/12 blocks and makes about a/12 bounces, which is where its growth by 4/3 comes from.

What is still open: to rule out a halt one has to exclude a tail that survives for about m/|T| rounds in a row. A first run dies when m ≡ 1
(mod 3), so this is the statement about streaks of residues under m → (4m + c)/3 from the third pass above.
